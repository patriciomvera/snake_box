import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37916 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105567) (lf 7748461248061741924360) (lf 90117)) (node (lf 121508719730829) (lf 119857706909736) (lf 7453376421863937851452) (lf 121508719730829)) (node (lf 33539064504349) (lf 1080949679992602652) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 1062972116733624328) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3359007) (lf 7231925394598193938444) (lf 84122371432581)) (node (lf 10847144912192706764806) (lf 113262784528448) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035945575865442498) (lf 1117012562409111592) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 860290894061338662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1187983) (lf 3162451) (lf 8560172037099036901396) (lf 1187983)) (node (lf 1966224) (lf 1116971880478670864) (lf 1966224) (lf 1966224)) (node (lf 1974417) (lf 837768491032854580) (lf 1974417) (lf 1974417)) (node (lf 16577896691) (lf 1044957721445335096) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 89619861700624) (lf 8707908131370195288106) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 9150422813661565763608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 1062964973599031378) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1597575) (lf 8658067521) (lf 8560172030501967134728) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 119857706909740) (lf 8117459212916736180292) (lf 86441664369572614215221262)) (node (lf 95509714830349899516968988) (lf 9298167905236374257692) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16443580645) (lf 1004410478438940684) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3457325) (lf 8560136003903971360780) (lf 11476787339)) (node (lf 7046766601) (lf 1080977171206242382) (lf 7046766601) (lf 7046766601)) (node (lf 58829979639883) (lf 1080962874132037676) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 1062954526560845862) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 3408225) (lf 9002812839971183280166) (lf 5570256915)) (node (lf 8929061900174174208146) (lf 6641530511643681980440) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787653) (lf 9298122882434240004148) (lf 14832787653) (lf 14832787653)) (node (lf 13724936101522781798452) (lf 891820484734795844) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 101715094446217) (lf 89620398571544) (lf 7748515314347014651954) (lf 101715094446217)) (node (lf 35737953542169) (lf 9150548914451132366872) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890977949) (lf 9298239994716249522262) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 1099005867393450088) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 565253) (lf 3219847) (lf 9003001974662858768392) (lf 565253)) (node (lf 4362346525) (lf 1116988376039227438) (lf 9002956974950468698186) (lf 4362346525)) (node (lf 1564859) (lf 837768490630152232) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 1062926485121916940) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246859) (lf 3277113) (lf 6789149498030877360148) (lf 10537246859)) (node (lf 1053944578863022218) (lf 1135030264486920288) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906463941) (lf 131948912050220) (lf 15906463941) (lf 15906463941)) (node (lf 62129856946281) (lf 1044940128319766570) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182836931263069331474) (lf 3375473) (lf 8560172046994641551398) (lf 10182836931263069331474)) (node (lf 93091568025198314593337364) (lf 981868287690604568) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9150566945342316298294) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 909835982755938374) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 1080953530968047640) (lf 7453331383668640809016) (lf 14698127515)) (node (lf 1116994424628740248) (lf 963856087935942684) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16980353181) (lf 860268901815189512) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245789) (lf 6567707497755597504520) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 6789149493632830849036) (lf 11208302727)) (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 1135009369000722472) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 1004413777510744084) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11745239183) (lf 3178821) (lf 7231952420594004721684) (lf 11745239183)) (node (lf 11142328850567594852366) (lf 79169132494864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1695823) (lf 1135030259721961516) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 1044940128856637490) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537312389) (lf 3219847) (lf 7231970447087142141994) (lf 10537312389)) (node (lf 1499191) (lf 810731500105793560) (lf 1499191) (lf 1499191)) (node (lf 991329) (lf 9298276008120105762874) (lf 991329) (lf 991329)) (node (lf 70926621122617) (lf 990902981514461258) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663781805736280084) (lf 981874339434151964) (lf 8707755016679445807160) (lf 85837127663781805736280084)) (node (lf 138001394393243) (lf 6862999529118679597084) (lf 138001394393243) (lf 138001394393243)) (node (lf 942181) (lf 1004410478170505224) (lf 942181) (lf 942181)) (node (lf 9445872513900345000124) (lf 7231889363602151653384) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 155655) (lf 2056415) (lf 9002839845076273135624) (lf 155655)) (node (lf 8117414157133615939724) (lf 136350381572136) (lf 8707755018878469062716) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 8265069172313467502620) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 666609717040283660) (lf 1876069) (lf 1876069))) (node (node (lf 83572078723204) (lf 3178789) (lf 6936804511016068513804) (lf 83572078723204)) (node (lf 819750800901554310) (lf 123156241842240) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486466157489704943750) (lf 1135030259721961512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144620) (lf 1004410480183771174) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10805715085) (lf 3293529) (lf 9002920916466635718676) (lf 10805715085)) (node (lf 32439284424723) (lf 8265105194513416765456) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026216531) (lf 927840484519837748) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 882808887433527356) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910037) (lf 107212047908880) (lf 7748461271151486107698) (lf 1677910037)) (node (lf 1515577) (lf 1008889885857677336) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 9150566958536455831630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1044956072647655516) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 8657969249) (lf 8117459179931387346952) (lf 1335443)) (node (lf 1564833) (lf 136350381572140) (lf 8560199085085080240196) (lf 1564833)) (node (lf 139100905971869) (lf 100059182366760) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443547845) (lf 909832137485139980) (lf 16443547845) (lf 16443547845))) (node (node (lf 7453250302387237781643) (lf 3506479) (lf 8560172032700990390284) (lf 7453250302387237781643)) (node (lf 32438613270539) (lf 1008923977362178134) (lf 32438613270539) (lf 32438613270539)) (node (lf 12175328513094792527882) (lf 1008906378532012076) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449731119) (lf 1098969576328912934) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013707411) (lf 3539297) (lf 7748461264554416341030) (lf 12013707411)) (node (lf 31339638579221) (lf 7895909108658213191704) (lf 31339638579221) (lf 31339638579221)) (node (lf 14161584277) (lf 9150593965840568942644) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 945863680263340100) (lf 16980549875) (lf 16980549875))) (node (node (lf 828750302635278484) (lf 878300893584719896) (lf 7748524321546269409330) (lf 828750302635278484)) (node (lf 66524279119897) (lf 9150566928849641881624) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 9298167939321234718810) (lf 16980353243) (lf 16980353243)) (node (lf 70926889492573) (lf 6124949611188743929864) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10000375941) (lf 3293443) (lf 6124985642184786214924) (lf 10000375941)) (node (lf 6509830169) (lf 98966985769012) (lf 8707908158857985982556) (lf 6509830169)) (node (lf 11806492703664705601592) (lf 1080962874132037672) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 1004393986301149204) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3473723) (lf 9002758786880050085908) (lf 702640716170477700)) (node (lf 7315234859) (lf 684626310882066448) (lf 7315234859) (lf 7315234859)) (node (lf 15906463885) (lf 1008919572671741996) (lf 15906463885) (lf 15906463885)) (node (lf 1657386792662171752) (lf 1099000916034355242) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 86321931657363) (lf 3506545) (lf 9003056034351061729318) (lf 86321931657363)) (node (lf 103915996995733) (lf 1134990677302902808) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164807) (lf 1008908577555349562) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130803) (lf 990900782491205702) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 1135014318682636312) (lf 8707709980683172020280) (lf 14698111115)) (node (lf 1531963) (lf 1134992876326158364) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 747672311309844488) (lf 778327) (lf 778327)) (node (lf 139105067049149) (lf 8559955857719852957704) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 11208417415) (lf 3227925) (lf 8707610877302113878028) (lf 11208417415)) (node (lf 1315079681447624708) (lf 1135014320695902262) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1613957) (lf 131948912050216) (lf 1613957) (lf 1613957)) (node (lf 7315742763) (lf 1044940126843371540) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3342661) (lf 8560117993903508357140) (lf 13892968591)) (node (lf 16040452267) (lf 810727101253910544) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 6715425586424339398702) (lf 13893198023) (lf 13893198023)) (node (lf 17248952553) (lf 1098983324385181746) (lf 17248952553) (lf 17248952553))) (node (node (lf 1237015) (lf 3441021) (lf 8707709972986590625834) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 8264952076524132401176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549304248956272664) (lf 981902372551442496) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8121032761) (lf 1044946171204460618) (lf 8121032761) (lf 8121032761))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 9002920936257845018680) (lf 86322065875085)) (node (lf 138001260044443) (lf 8264952078723155656732) (lf 138001260044443) (lf 138001260044443)) (node (lf 13060808272824844976194) (lf 909832137216704520) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 1056891) (lf 8707628889501600137224) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 7748479262460251439112) (lf 1106053)) (node (lf 270359) (lf 100066497314860) (lf 8560199080687033729084) (lf 270359)) (node (lf 35738221912093) (lf 8855401011470265925660) (lf 35738221912093) (lf 35738221912093)) (node (lf 860261) (lf 765688908842614796) (lf 860261) (lf 860261))) (node (node (lf 1006739467) (lf 3309861) (lf 7748461250260765179916) (lf 1006739467)) (node (lf 8486322024707295297670) (lf 131954482479168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 860231) (lf 95661806960684) (lf 860231) (lf 860231)) (node (lf 139104396091627) (lf 909832139229970470) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187977) (lf 3490139) (lf 9003056024455457079316) (lf 1187977)) (node (lf 102816619602099) (lf 9150566924451595370512) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512451469747699730) (lf 1116991671687970868) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 1004418178241675324) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214797321) (lf 1008895936393117712) (lf 7231970451485188653106) (lf 2214797321)) (node (lf 66524279136309) (lf 7896134288639582126104) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 8265123247394833252438) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 1062972122370768988) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 872488965) (lf 17249050865) (lf 8117477194329896861704) (lf 872488965)) (node (lf 1564827) (lf 837765199141748782) (lf 9003056050843736145988) (lf 1564827)) (node (lf 138551150198940) (lf 119852807585832) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047274535) (lf 1004418175020449804) (lf 7047274535) (lf 7047274535))) (node (node (lf 80999653353768227677749252) (lf 3375413) (lf 8707754992490189996044) (lf 80999653353768227677749252)) (node (lf 10994736881380184383498) (lf 1008926174237950042) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 15772377291) (lf 927843783054671916) (lf 15772377291) (lf 15772377291)) (node (lf 16175194287) (lf 882798991828877354) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 3211625) (lf 9002839861568947552294) (lf 12013756563)) (node (lf 7852171315) (lf 9150287705672744402968) (lf 7852171315) (lf 7852171315)) (node (lf 16443482261) (lf 837769590544482358) (lf 16443482261) (lf 16443482261)) (node (lf 139104933028021) (lf 1044942878508122180) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 89620398735384) (lf 8560235103986494619698) (lf 1269787)) (node (lf 66524279021593) (lf 9298167903037351002136) (lf 66524279021593) (lf 66524279021593)) (node (lf 16980386013) (lf 9298240000213807661152) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 6936606350433440595976) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1105927) (lf 3178765) (lf 6936642381429482881036) (lf 1105927)) (node (lf 10805813401) (lf 1080962877555081268) (lf 10805813401) (lf 10805813401)) (node (lf 1597507) (lf 1008906378532012072) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 1004406080929234964) (lf 8121032745) (lf 8121032745))) (node (node (lf 3154239499) (lf 3350935) (lf 6789203541226405904404) (lf 3154239499)) (node (lf 7315365933) (lf 8264825971336519286800) (lf 7315365933) (lf 7315365933)) (node (lf 1941725) (lf 1117010363385823276) (lf 1941725) (lf 1941725)) (node (lf 132507192107241) (lf 1004410480989077554) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537312403) (lf 3277173) (lf 7231952432688632627242) (lf 10537312403)) (node (lf 134702859493557) (lf 963853888912719896) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 7896134307331279798330) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 1044957722384859206) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944730714125) (lf 878300893853155356) (lf 7748515317645549535288) (lf 15944730714125)) (node (lf 94905178124558541550665770) (lf 85766202294300) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 860285394489851912) (lf 1827031) (lf 1827031)) (node (lf 141304224653501) (lf 6789149491433807593480) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1122313) (lf 3424537) (lf 7231889365801174908940) (lf 1122313)) (node (lf 1315106070263595012) (lf 981886984287633466) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 5839052807) (lf 1117005965339246632) (lf 5839052807) (lf 5839052807)) (node (lf 16846266603) (lf 1062972117538930708) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035172900632860393480) (lf 3195211) (lf 7305757411287486660628) (lf 10035172900632860393480)) (node (lf 131403384971407) (lf 810727102059282448) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843407) (lf 1135002771931004974) (lf 1843407) (lf 1843407)) (node (lf 7986913395) (lf 882806688410271800) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838921751) (lf 3359103) (lf 8707746001783609655338) (lf 5838921751)) (node (lf 101717107957911) (lf 819738699360550936) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 1117012562409111616) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775456441) (lf 1062972121162809418) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230797) (lf 10939105320) (lf 8707854095871248138296) (lf 121506572230797)) (node (lf 9224227824150619963546) (lf 7600896313666168111132) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 7305712368694143107080) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 9002857859474782650376) (lf 1597573)) (node (lf 221199) (lf 13086752812) (lf 8707854098070271393852) (lf 221199)) (node (lf 68723570810925) (lf 8855419025868775440412) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 1004403881369075724) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 3162411) (lf 9002839847275296391180) (lf 9597722763)) (node (lf 31338833174537) (lf 138546787147840) (lf 31338833174537) (lf 31338833174537)) (node (lf 565257) (lf 98960341893164) (lf 565257) (lf 565257)) (node (lf 16175177957) (lf 990896932522786854) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 3293533) (lf 8707628905994274553894) (lf 1812111379)) (node (lf 133603213631667) (lf 9298167898639304491024) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 9150512901047276126260) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867061) (lf 1044957721713770556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 101715094462613) (lf 1116982327450206224) (lf 8560136024794692288562) (lf 101715094462613)) (node (lf 31339772715033) (lf 9298086838244058185752) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441861148) (lf 8855446079352376918102) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846315707) (lf 1062977062656868447) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 106501) (lf 17248952545) (lf 8560235080896750436360) (lf 106501)) (node (lf 1826967) (lf 981880387217866798) (lf 9003002008747719229510) (lf 1826967)) (node (lf 532543) (lf 138546786959400) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1044940126306500620) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3408183) (lf 8560280119092047478796) (lf 9887652997285959254020)) (node (lf 129205167022219) (lf 1080987066810892384) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810635) (lf 1135009369000722476) (lf 1810635) (lf 1810635)) (node (lf 16040911023) (lf 1004413778987139114) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 3260781) (lf 8560136018197622521894) (lf 1220629)) (node (lf 7852204085) (lf 819738698689347608) (lf 7852204085) (lf 7852204085)) (node (lf 134155184259220) (lf 1135007169977516086) (lf 134155184259220) (lf 134155184259220)) (node (lf 139104664461493) (lf 1062972120760156228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107389979) (lf 963877532842246168) (lf 8707908135768241799218) (lf 6107389979)) (node (lf 136901614297241) (lf 85764860084252) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218653) (lf 127558314950719) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 8117197971152999383048) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2617434119) (lf 3326221) (lf 8707529812508821061644) (lf 2617434119)) (node (lf 15100813465) (lf 107214598045750) (lf 15100813465) (lf 15100813465)) (node (lf 680003) (lf 981886979388424232) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 891794096455729172) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3473729) (lf 7748434233061047418900) (lf 5301985295)) (node (lf 1433647) (lf 8043483056850111528976) (lf 1433647) (lf 1433647)) (node (lf 14832672909) (lf 1117012562409111596) (lf 14832672909) (lf 14832672909)) (node (lf 16175194345) (lf 1004418177570586674) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516071190661) (lf 3375481) (lf 8117396148228301717546) (lf 99516071190661)) (node (lf 1098981675520925874) (lf 1116976278525018136) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6510272537) (lf 8855419042361449857082) (lf 6510272537) (lf 6510272537)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 89620667170844) (lf 9002893914660080746552) (lf 51131384569877)) (node (lf 103916399648923) (lf 1008892084880769052) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304993) (lf 1004403881100640264) (lf 15101304993) (lf 15101304993)) (node (lf 139104664395965) (lf 8560036922513145774088) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2751602697) (lf 3440925) (lf 8707628891700623392780) (lf 2751602697)) (node (lf 56628540153895) (lf 1116994973108994106) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 1117010363385823272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 860285396503117862) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224996691971768328) (lf 3342667) (lf 8560136008302017871892) (lf 1224996691971768328)) (node (lf 1966254) (lf 8264979093723850162192) (lf 1966254) (lf 1966254)) (node (lf 15101190289) (lf 819754092523339828) (lf 15101190289) (lf 15101190289)) (node (lf 7986896979) (lf 1004413779926663224) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429659287) (lf 3506559) (lf 9002902914162754109482) (lf 14429659287)) (node (lf 100617327796375) (lf 9297978751853001097240) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 1135043453861691456) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956185273) (lf 990907373118521426) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 13086752808) (lf 9003074058645175894072) (lf 103914654638221)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892547) (lf 1044909887320743944) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 6936804508817045258248) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 155653) (lf 2105535) (lf 8117396129536604045320) (lf 155653)) (node (lf 6936696433977169445004) (lf 123156241842216) (lf 7748524327043827548220) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 1116978477548437532) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 1098983321566609416) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 3408159) (lf 7305712370893166362636) (lf 684626317392527492)) (node (lf 100617059360903) (lf 117660831105088) (lf 100617059360903) (lf 100617059360903)) (node (lf 963883583311200390) (lf 1135026961187029032) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 1004406082137194534) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3227987) (lf 9002893894868871446548) (lf 88520417976457)) (node (lf 1466419) (lf 1134986279256588304) (lf 1466419) (lf 1466419)) (node (lf 16175079569) (lf 8264979113515059462196) (lf 16175079569) (lf 16175079569)) (node (lf 16846332147) (lf 1062950674377728056) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905047) (lf 783715955024183312) (lf 6936804531906789441586) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 9297996766251510611992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191345281055680184474) (lf 9298122896727891165262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 1062964968028889170) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1204363) (lf 8658034801) (lf 8707745983091911983112) (lf 1204363)) (node (lf 1319067) (lf 123156241842220) (lf 8560181070686570725444) (lf 1319067)) (node (lf 103916399665309) (lf 9298239962830412316700) (lf 103916399665309) (lf 103916399665309)) (node (lf 15638241477) (lf 891817738975625228) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 3359023) (lf 8707709956493916209164) (lf 11476885643)) (node (lf 10920940896786378440712) (lf 1117005970372755534) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 50033081278475) (lf 1116991671687872556) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 1062940778773078054) (lf 7584211023) (lf 7584211023))) (node (node (lf 5570453523) (lf 3473761) (lf 6936804525309719674918) (lf 5570453523)) (node (lf 8929061901273685835922) (lf 6862891440528599253016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443482323) (lf 8265123228703135580212) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250566708) (lf 1004411581708681284) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 101715631349897) (lf 107212584615960) (lf 8560172053591711318066) (lf 101715631349897)) (node (lf 66524816023605) (lf 9298122867041077215256) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810651) (lf 9298276023513268551766) (lf 1810651) (lf 1810651)) (node (lf 2072701) (lf 1099008059235991647) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3227907) (lf 8707908112678497615880) (lf 9463472261)) (node (lf 6509830173) (lf 1116999921649516590) (lf 8560280153176907939914) (lf 6509830173)) (node (lf 1564855) (lf 98960341893160) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720901) (lf 3359035) (lf 6936723450620822208532) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 1135039058432458864) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13624713357) (lf 136347495432236) (lf 13624713357) (lf 13624713357)) (node (lf 70926084186217) (lf 1044957720505810986) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10182836929063844724740) (lf 3408241) (lf 8560280133385698639910) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 1008889885857480728) (lf 103916265447603) (lf 103916265447603)) (node (lf 5839151175) (lf 8855446061760190873654) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 1004413780866187334) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1116982327987077144) (lf 7748479288848530505784) (lf 12550627475)) (node (lf 1116994424628740248) (lf 981870486713860124) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 139105067245757) (lf 6789068426640514777096) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355786375) (lf 3490065) (lf 6936723446222775697420) (lf 13355786375)) (node (lf 3557138473) (lf 1008913531129298998) (lf 3557138473) (lf 3557138473)) (node (lf 1613893) (lf 113254932676648) (lf 1613893) (lf 1613893)) (node (lf 136355549880548) (lf 1004418175557320724) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11745222795) (lf 3227973) (lf 7305739396888977145876) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 963849490866176016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 43435743043599) (lf 1117024657037197356) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248952557) (lf 1044957721042681906) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147990677) (lf 3375485) (lf 7305757423382114566186) (lf 12147990677)) (node (lf 31339772796967) (lf 7600869289869380583448) (lf 31339772796967) (lf 31339772796967)) (node (lf 794649) (lf 963883575726948416) (lf 794649) (lf 794649)) (node (lf 8121131113) (lf 990902975072010314) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736280076) (lf 981891931620196380) (lf 8117477220718175928376) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 810733699129049116) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 891817738707189768) (lf 876647) (lf 876647)) (node (lf 9445872513899808129212) (lf 7305676339897124077576) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 155659) (lf 2056383) (lf 7231970428395444469768) (lf 155659)) (node (lf 8117414155484147122316) (lf 138549404860456) (lf 9002902924058358759484) (lf 8117414155484147122316)) (node (lf 35738221977645) (lf 9150512887853136592924) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437))) (node (node (lf 83572548509830) (lf 3195173) (lf 7231952416195958210572) (lf 83572548509830)) (node (lf 1035927981531652258) (lf 123151745310784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 581701) (lf 1117024657037197352) (lf 581701) (lf 581701)) (node (lf 13429788193594314407980) (lf 891817740720455718) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10805715085) (lf 3342681) (lf 8560280123490093989908) (lf 10805715085)) (node (lf 63225878470707) (lf 8855401004873196158992) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 963869282075672628) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 1004410481660166204) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 8560118010396182773810) (lf 31337759285257)) (node (lf 35737953558581) (lf 1080947480969347096) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810525) (lf 8855446074954330406990) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1044957723861254236) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 8657969217) (lf 8560181037701221892104) (lf 1597587)) (node (lf 1826977) (lf 138549404860460) (lf 9002956971651933814852) (lf 1826977)) (node (lf 103916332548252) (lf 102258474057768) (lf 103916332548252) (lf 103916332548252)) (node (lf 1099008067021611204) (lf 909804096918732812) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1155085) (lf 3522863) (lf 8707745985290935238668) (lf 1155085)) (node (lf 58827831877675) (lf 1117010368419266646) (lf 58827831877675) (lf 58827831877675)) (node (lf 12175328519691862294538) (lf 1080963973643681836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194347) (lf 1099000915765919782) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 3162467) (lf 8117396146029278461990) (lf 14161191059)) (node (lf 64325255864371) (lf 8043483061248158040088) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400341) (lf 9298167918430513791028) (lf 16443400341) (lf 16443400341)) (node (lf 16443662517) (lf 1004418178778546244) (lf 16443662517) (lf 16443662517))) (node (node (lf 828746454143238280) (lf 819744752580083736) (lf 8560181060790966075442) (lf 828746454143238280)) (node (lf 35737953443865) (lf 9298140881439586730008) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 9298239996915272777818) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492541) (lf 6272523563778688778248) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 6272559594774731063308) (lf 13221601413)) (node (lf 4362346513) (lf 107214463828020) (lf 9003056064037875679324) (lf 4362346513)) (node (lf 96718788228421268288241696) (lf 1116991671687872552) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121098345) (lf 1004396185324437524) (lf 8121098345) (lf 8121098345))) (node (node (lf 1171471) (lf 3506491) (lf 6789167512429386874900) (lf 1171471)) (node (lf 33538124898317) (lf 684626311150501904) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810629) (lf 1117005965339246636) (lf 1810629) (lf 1810629)) (node (lf 1657395039200723052) (lf 1004403883919212594) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190675) (lf 3539313) (lf 6789203553321033809962) (lf 99516071190675)) (node (lf 134702859460787) (lf 810731499300421656) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951430) (lf 1080966172667019322) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 1004423676470984774) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 89620666974236) (lf 9002857885863061717048) (lf 14698373275)) (node (lf 33539064487979) (lf 810733698323677212) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 8707529810309797806088) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 9002758782482003574796) (lf 13355901063)) (node (lf 1315106070263595048) (lf 102265520652346) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 15369543813) (lf 136347495432232) (lf 15369543813) (lf 15369543813)) (node (lf 7449960523) (lf 1044916484390510612) (lf 7449960523) (lf 7449960523))) (node (node (lf 7600842263877932630150) (lf 3211591) (lf 8707691946493453205524) (lf 7600842263877932630150)) (node (lf 11745419407) (lf 1008885487811002384) (lf 11745419407) (lf 11745419407)) (node (lf 16040714443) (lf 8264952088618760306734) (lf 16040714443) (lf 16040714443)) (node (lf 1974505) (lf 1099000916571226162) (lf 1974505) (lf 1974505))) (node (node (lf 3691192343) (lf 3473789) (lf 7305793452179133595690) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 8855247886883911794712) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1008923970718318656) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 1044957722653294666) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 1116999920441557020) (lf 8117513249515194957880) (lf 103914386186389)) (node (lf 7010609527555859234970) (lf 9150395794262824747036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892581) (lf 909801897895477256) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 6789203534629336137736) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1138821) (lf 1958111) (lf 8117414143935113560072) (lf 1138821)) (node (lf 270351) (lf 102265520603180) (lf 9002920938456868274236) (lf 270351)) (node (lf 68723839311917) (lf 9150548916650155622428) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 860285394758287372) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3326245) (lf 8117396131735627300876) (lf 2885787659)) (node (lf 3825541159) (lf 136350381572160) (lf 3825541159) (lf 3825541159)) (node (lf 581641) (lf 1008901980485435436) (lf 581641) (lf 581641)) (node (lf 16175177963) (lf 1004413778718703654) (lf 16175177963) (lf 16175177963))) (node (node (lf 1319057) (lf 3178845) (lf 9003074038853966594068) (lf 1319057)) (node (lf 100617462112403) (lf 9298140877041540218896) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668770955282) (lf 1135006070465888308) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 990895278490615868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3825410057) (lf 1008885487811190800) (lf 7305757427780161077298) (lf 3825410057)) (node (lf 35737953558569) (lf 8043708241229526974488) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057693) (lf 8855419057754612645974) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 1098999263142862940) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409359877) (lf 17249050849) (lf 8560199052099731406856) (lf 1409359877)) (node (lf 1826971) (lf 95668450885678) (lf 9003074065242245660740) (lf 1826971)) (node (lf 1135011022429913244) (lf 123151745122344) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6912794663) (lf 990896930777956364) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3391797) (lf 9002902897670079692812) (lf 9887580933094851559428)) (node (lf 102816082649227) (lf 1008926176385433690) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698504331) (lf 1008908577555300396) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 1004410480452206634) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 3260777) (lf 7231970444888118886438) (lf 14161240211)) (node (lf 64324987412501) (lf 9297861658262689251352) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 8264979114614571089974) (lf 16443285653) (lf 16443285653)) (node (lf 16712114405) (lf 1044942872669577284) (lf 16712114405) (lf 16712114405))) (node (node (lf 3959660571) (lf 107212584779800) (lf 9002956961756329164850) (lf 3959660571)) (node (lf 94300641405253634983526424) (lf 9150666008041444212760) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 15101304989) (lf 9298276029010826690656) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 7231754255613330292744) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 2617319431) (lf 3244301) (lf 7231790286609372577804) (lf 2617319431)) (node (lf 10805813393) (lf 1135014320561684532) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 1080963973643681832) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 882786897200971796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301723147) (lf 3375425) (lf 6936777493816350752788) (lf 5301723147)) (node (lf 7315234829) (lf 9150269686876188377104) (lf 7315234829) (lf 7315234829)) (node (lf 1810573) (lf 1135024762163740716) (lf 1810573) (lf 1810573)) (node (lf 16175194349) (lf 1004411580500721714) (lf 16175194349) (lf 16175194349))) (node (node (lf 12147925139) (lf 3309941) (lf 7305739408983605051434) (lf 12147925139)) (node (lf 134702591025301) (lf 981868287690637336) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 8265069188806141919290) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1062958376529264710) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143888187405) (lf 819744752848519196) (lf 8117450199120411656248) (lf 18143888187405)) (node (lf 94905178124558541550665754) (lf 927827290380140572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1004400582565707784) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 6936723444023752441864) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1140924423) (lf 3490073) (lf 7305676342096147333132) (lf 1140924423)) (node (lf 1368103) (lf 1008908582051905594) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 981902372551442472) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1099000914557960212) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224988445433233416) (lf 3244363) (lf 7453331363877431509012) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 9150395787665754980368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1974479) (lf 8265105211006091182126) (lf 1974479) (lf 1974479)) (node (lf 8255348851) (lf 1004410481391730744) (lf 8255348851) (lf 8255348851))) (node (node (lf 10268893331) (lf 3383707) (lf 7453376411968333201450) (lf 10268893331)) (node (lf 135802102669491) (lf 8043600154838469885976) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1080987063388209216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283625) (lf 1098989372571549770) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521223348365) (lf 95668450738216) (lf 9003002001051137835064) (lf 88521223348365)) (node (lf 9224227823600260169882) (lf 8264979100320919928860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876131) (lf 990896930509520904) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 8560090965708674318344) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1138823) (lf 8658067577) (lf 7305793433487435923464) (lf 1138823)) (node (lf 778267) (lf 113260637044780) (lf 9003002003250161090620) (lf 778267)) (node (lf 68723570810909) (lf 9150566931048665137180) (lf 68723570810909) (lf 68723570810909)) (node (lf 958565) (lf 846753702135431180) (lf 958565) (lf 958565))) (node (node (lf 10403029131) (lf 3309867) (lf 7305757406889440149516) (lf 10403029131)) (node (lf 57727112241161) (lf 138551552344128) (lf 57727112241161) (lf 57727112241161)) (node (lf 7046995977) (lf 927840484519739436) (lf 7046995977) (lf 7046995977)) (node (lf 16980517101) (lf 1004423674323501094) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422724115) (lf 3342685) (lf 6789203551122010554406) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 9298275985030361579536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 9298086853637220974644) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250681444) (lf 1062972120223285308) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 101715094462601) (lf 1134996725959720976) (lf 8707709977384637136946) (lf 101715094462601)) (node (lf 66524279136297) (lf 8043744270026546003992) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846489067548) (lf 9150593984532266614870) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630618117) (lf 1157563659344281824) (lf 8707809033486695284744) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 1008901984982138926) (lf 8707908146763358076998) (lf 8191210140627507527822)) (node (lf 516155) (lf 95661806960680) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 1044912086343999500) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605188) (lf 3424567) (lf 8707854071681992327180) (lf 9887652997286160605188)) (node (lf 837765199679471754) (lf 1080987068958376032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1941707) (lf 113254932676652) (lf 1941707) (lf 1941707)) (node (lf 16040714415) (lf 1004418177033715754) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004497941) (lf 3309933) (lf 8707709970787567370278) (lf 29139004497941)) (node (lf 4094074901) (lf 83567179005976) (lf 4094074901) (lf 4094074901)) (node (lf 134154513055892) (lf 8043708257722201391158) (lf 134154513055892) (lf 134154513055892)) (node (lf 16980549813) (lf 1098986069003329604) (lf 16980549813) (lf 16980549813))) (node (node (lf 10537361555) (lf 981891931351760920) (lf 9003056040948131495986) (lf 10537361555)) (node (lf 136901614280857) (lf 810733698323644444) (lf 136901614280857) (lf 136901614280857)) (node (lf 2072797) (lf 860264503768612872) (lf 2072797) (lf 2072797)) (node (lf 114852565098911132447113276) (lf 8559919828922833928200) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4765048839) (lf 3260687) (lf 9002677717688710758412) (lf 4765048839)) (node (lf 15100813457) (lf 963877534855512118) (lf 15100813457) (lf 15100813457)) (node (lf 1614019) (lf 1008908577555300392) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 1004411578487455764) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 81605370723237347941498886) (lf 3506497) (lf 8560090972305744085012) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 1135026961187029036) (lf 15906414733) (lf 15906414733)) (node (lf 1974511) (lf 990896933328093234) (lf 1974511) (lf 1974511))) (node (node (lf 10268876933) (lf 3424633) (lf 8560118005998136262698) (lf 10268876933)) (node (lf 1098979476296319124) (lf 1134990677302935576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 991319) (lf 9150566947541339553850) (lf 991319) (lf 991319)) (node (lf 9150697582724241866934) (lf 1099000917913403462) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 107212853215260) (lf 7453376419664914595896) (lf 51131384569869)) (node (lf 138001394393267) (lf 1080949679992438812) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 1004406080123928584) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139104127525053) (lf 8707610875103090622472) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 2751668233) (lf 3473693) (lf 9002776796880513089548) (lf 2751668233)) (node (lf 10846928735012546469894) (lf 1116999922454822970) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 127008023109831) (lf 1135024762163740712) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 1004400584578973734) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956877) (lf 3359055) (lf 8707709960891962720276) (lf 9731956877)) (node (lf 16107552912) (lf 9297996761853464100880) (lf 16107552912) (lf 16107552912)) (node (lf 16174932113) (lf 7896026217641687826484) (lf 16174932113) (lf 16174932113)) (node (lf 7986896947) (lf 1004418177973239864) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159251) (lf 3539327) (lf 8560199070791429079082) (lf 12282159251)) (node (lf 135801968418983) (lf 837753097870065688) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 8043744299713359953998) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284712) (lf 1004423677276291154) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914386137229) (lf 113260637044776) (lf 7305793462074738245692) (lf 103914386137229)) (node (lf 35738222026781) (lf 927827290380304412) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1044957718224109576) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 7231952413996934955016) (lf 2105595) (lf 2105595)))))) (node (node (node (node (node (lf 548869) (lf 2056439) (lf 8560117987306438590472) (lf 548869)) (node (lf 8117288054694580748428) (lf 123158389325864) (lf 8117459208518689669180) (lf 8117288054694580748428)) (node (lf 33539064438813) (lf 1134992876326354972) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990819) (lf 1098953083654496264) (lf 1990819) (lf 1990819))) (node (node (lf 684626317392527492) (lf 3473695) (lf 8560090967907697573900) (lf 684626317392527492)) (node (lf 127005875364007) (lf 119857706909760) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035941177349128326) (lf 1080987063388209192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930605) (lf 882810541465698342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940489) (lf 3277139) (lf 8560181044298291658772) (lf 9731940489)) (node (lf 32439284441139) (lf 8043708236831480463376) (lf 32439284441139) (lf 32439284441139)) (node (lf 131956429406352) (lf 9150422829054728552500) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662547) (lf 1062972119954849848) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026202252887867526) (lf 837759150552727568) (lf 7231952437086679138354) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 963853888912883736) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410180968632) (lf 1062972121699680338) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 1335435) (lf 8658034785) (lf 9002893888271801679880) (lf 1335435)) (node (lf 1319063) (lf 123158389325868) (lf 8707755023276515573828) (lf 1319063)) (node (lf 139100906021045) (lf 9298275991627431346204) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443613413) (lf 891789698409218060) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624369291) (lf 3408175) (lf 9002857861673805905932) (lf 13624369291)) (node (lf 1400875) (lf 981902372551442499) (lf 1400875) (lf 1400875)) (node (lf 12175328519692063694914) (lf 1135006070465789996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584210991) (lf 1062972118746890278) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 3490145) (lf 7231952430489609371686) (lf 10134659219)) (node (lf 1482805) (lf 702645109048705048) (lf 1482805) (lf 1482805)) (node (lf 14832787605) (lf 9150566944242804670516) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028083) (lf 909834883244310596) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6789122479188201341064) (lf 783715955561054232) (lf 8707746006181656166450) (lf 6789122479188201341064)) (node (lf 31339638497305) (lf 8265123213309972791320) (lf 31339638497305) (lf 31339638497305)) (node (lf 16980353243) (lf 8855446081551400173658) (lf 16980353243) (lf 16980353243)) (node (lf 68727732019261) (lf 1099008066416705644) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000343173) (lf 3260675) (lf 9003056017858387312648) (lf 10000343173)) (node (lf 2214797329) (lf 1135002774548742190) (lf 8707908148962381332554) (lf 2214797329)) (node (lf 1564847) (lf 963869282075574312) (lf 1564847) (lf 1564847)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537279629) (lf 3391803) (lf 8560036929110215540756) (lf 10537279629)) (node (lf 4094009387) (lf 1135043458626453624) (lf 4094009387) (lf 4094009387)) (node (lf 15906611403) (lf 138546787123244) (lf 15906611403) (lf 15906611403)) (node (lf 13577380161132323242088) (lf 1062954526829281322) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931262867980292) (lf 3457393) (lf 8707854085975643488294) (lf 10182836931262867980292)) (node (lf 101716973740181) (lf 1080947480969150488) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151127) (lf 9150593966940080570422) (lf 5839151127) (lf 5839151127)) (node (lf 8121147447) (lf 945864779774967878) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1116999920173121560) (lf 8117414170323392626744) (lf 14698111123)) (node (lf 136351858475160) (lf 1008892084880736284) (lf 136351858475160) (lf 136351858475160)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 139105067180253) (lf 6936642379230459625480) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208351879) (lf 3522833) (lf 7748380185467472363532) (lf 11208351879)) (node (lf 3020234757) (lf 1116999922186387510) (lf 3020234757) (lf 3020234757)) (node (lf 1459221259480481796) (lf 117653516058664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 990873288258060308) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3260741) (lf 7453313349478921994260) (lf 11745222791)) (node (lf 11745452199) (lf 1008885487810969616) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339945998) (lf 1135039055815114796) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974509) (lf 1062954527366152242) (lf 1974509) (lf 1974509))) (node (node (lf 12147925125) (lf 3391869) (lf 8117414162626811232298) (lf 12147925125)) (node (lf 65424767508531) (lf 7896017195049270280216) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120967193) (lf 981897974504865856) (lf 8120967193) (lf 8120967193)) (node (lf 66528306077753) (lf 1004423676739420234) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663780156267462668) (lf 1008895937198424092) (lf 8560199078488010473528) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 7896017197248293535772) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 891787499385962504) (lf 942183) (lf 942183)) (node (lf 9335178535360133824700) (lf 7453250292487068925960) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 548883) (lf 2023663) (lf 7305757404690416893960) (lf 548883)) (node (lf 8117414157133615890572) (lf 95668450738220) (lf 7748542341442337062972) (lf 8117414157133615890572)) (node (lf 35738221977629) (lf 8043744272225569259548) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 1004393985764278284) (lf 7852597349) (lf 7852597349))) (node (node (lf 83572548509828) (lf 3227941) (lf 7305739392490930634764) (lf 83572548509828)) (node (lf 1035923583015338118) (lf 123158389325888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047012421) (lf 1135039055815114792) (lf 7047012421) (lf 7047012421)) (node (lf 13429788191944845590572) (lf 891803992060379174) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187981) (lf 3359067) (lf 9003001981259928535060) (lf 1187981)) (node (lf 11289920813158069854226) (lf 9150548910053085855760) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512453668972421186) (lf 1008905279020466228) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 1004411581171810364) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677893641) (lf 963859940119330832) (lf 8707691962986127622194) (lf 1677893641)) (node (lf 31339772813353) (lf 1116976278525181976) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 9150593980134220103758) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1062970471157170268) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 7158066364012550996100) (lf 8657838145) (lf 8707754990291166740488) (lf 7158066364012550996100)) (node (lf 1269911) (lf 810743601377476654) (lf 8560280149878373056580) (lf 1269911)) (node (lf 138551150198964) (lf 4295327784) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892455) (lf 945860934504169484) (lf 1892455) (lf 1892455))) (node (node (lf 24740152582155) (lf 3162419) (lf 8117459182130410602508) (lf 24740152582155)) (node (lf 10994520702001000833034) (lf 1135024762163740739) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 99740291233317385788735498) (lf 1116992771199516716) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194343) (lf 1004400584847409194) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 3309923) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 4094074931) (lf 8264843990133075312664) (lf 4094074931) (lf 4094074931)) (node (lf 16443482309) (lf 9150666023434607001652) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028069) (lf 990899676537126980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 828750302635278472) (lf 878301993096364056) (lf 9002902918560800620594) (lf 828750302635278472)) (node (lf 66524816023593) (lf 8855446045267516456984) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 9298276025712291807322) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 6567671468958578475016) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 3326211) (lf 6567707499954620760076) (lf 13221666949)) (node (lf 6509830161) (lf 963877534721294388) (lf 9003074085033454960744) (lf 6509830161)) (node (lf 11806492703664705601568) (lf 1135006070465789992) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642281) (lf 1004400583371014164) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154255887) (lf 3522875) (lf 8707628896098669903892) (lf 3154255887)) (node (lf 59926403964941) (lf 6641512492847125954576) (lf 59926403964941) (lf 59926403964941)) (node (lf 1941701) (lf 1008923970718318636) (lf 1941701) (lf 1941701)) (node (lf 1657395039200723048) (lf 1004406082942500914) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876947) (lf 3178869) (lf 9002812842170206535722) (lf 10268876947)) (node (lf 134702322573461) (lf 819738698689380376) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 1116994970222854202) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 1044943978019749958) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 89620667007004) (lf 7305793459875714990136) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 819740897712635932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843423) (lf 765686709819359240) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 9002677715489687502856) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13356032135) (lf 3293461) (lf 6789167508031340363788) (lf 13356032135)) (node (lf 1315106069726691332) (lf 927843788759089210) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1630279) (lf 138546787123240) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1044957719029415956) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3342663) (lf 9002839851673342902292) (lf 1187857)) (node (lf 16040452263) (lf 1080943082922672144) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 837765192497971246) (lf 16040714439) (lf 16040714439)) (node (lf 2105585) (lf 1004406083345154104) (lf 2105585) (lf 2105585))) (node (node (lf 5838675991) (lf 3506557) (lf 7453367404769078444074) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 9150395792063801491480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1117010363385823296) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554793) (lf 1062960575552520266) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230805) (lf 1134996726765027356) (lf 8707809059874974351416) (lf 121506572230805)) (node (lf 9224227824150620029098) (lf 9297969746852769595420) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925349) (lf 1004413776705437704) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 6936777487219280986120) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1204357) (lf 1958079) (lf 8560136001704948105224) (lf 1204357)) (node (lf 778273) (lf 10939269164) (lf 8560235109484052758588) (lf 778273)) (node (lf 68723839311901) (lf 9298122869240100470812) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 801717705861644300) (lf 7315693637) (lf 7315693637))) (node (node (lf 5033271307) (lf 3162407) (lf 8560117989505461846028) (lf 5033271307)) (node (lf 2751782921) (lf 136352529055808) (lf 2751782921) (lf 2751782921)) (node (lf 7047012361) (lf 819754091852234796) (lf 7047012361) (lf 7047012361)) (node (lf 16980484331) (lf 945860936248999974) (lf 16980484331) (lf 16980484331))) (node (node (lf 1204243) (lf 3244381) (lf 6936741474914936373286) (lf 1204243)) (node (lf 133602945179827) (lf 8855446040869469945872) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698602707) (lf 7896134304032744914996) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 1004423675799896124) (lf 2007157) (lf 2007157))) (node (node (lf 84626873552489231146975240) (lf 1008913528579162128) (lf 7453331380370105925682) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 8265069170114444247064) (lf 35737953558553) (lf 35737953558553)) (node (lf 1567320846489067610) (lf 9150566962934502342742) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 1099000919389798492) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 73733) (lf 17249018097) (lf 8707773004689676255240) (lf 73733)) (node (lf 1237135) (lf 927837191689322542) (lf 9002920943954426413126) (lf 1237135)) (node (lf 138551150149788) (lf 131948911886376) (lf 138551150149788) (lf 138551150149788)) (node (lf 16040927463) (lf 990868890211549196) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3424565) (lf 8560235083095773691916) (lf 9887652990688889487364)) (node (lf 129205167055019) (lf 1117012567442522202) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1080966172666970156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1004411579963850794) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161436819) (lf 3178861) (lf 7305757421183091310630) (lf 14161436819)) (node (lf 4094107701) (lf 83565836828696) (lf 4094107701) (lf 4094107701)) (node (lf 134155184259268) (lf 1008906378532094006) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114357) (lf 1044957722250641476) (lf 16712114357) (lf 16712114357))) (node (node (lf 6107144219) (lf 927848735823216664) (lf 8560280139982768406578) (lf 6107144219)) (node (lf 101717107974297) (lf 9298239960631389061144) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 105014501302310) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 7305541231908302716936) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764803079) (lf 3260685) (lf 7305577262904345001996) (lf 4764803079)) (node (lf 15100813469) (lf 878304194132918326) (lf 15100813469) (lf 15100813469)) (node (lf 581699) (lf 1116992771199516712) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 1004410478975811604) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3154239495) (lf 3408193) (lf 7231925398996240449556) (lf 3154239495)) (node (lf 59927477723149) (lf 9297843639466133225488) (lf 59927477723149) (lf 59927477723149)) (node (lf 1941645) (lf 1008926169741606956) (lf 1941645) (lf 1941645)) (node (lf 16175194349) (lf 909832140035276850) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 3342709) (lf 7453313361573549899818) (lf 99516339658901)) (node (lf 134702859460757) (lf 1008889885857513496) (lf 134702859460757) (lf 134702859460757)) (node (lf 794711) (lf 8265105217603160948794) (lf 794711) (lf 794711)) (node (lf 16577781975) (lf 1062958370959122502) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 878301993364799516) (lf 8560172056890246201400) (lf 33537050976269)) (node (lf 94905178124558541550600218) (lf 963856087935975452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 860288693024784392) (lf 1843297) (lf 1843297)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 22541666230281) (lf 3375389) (lf 8117333081340843999244) (lf 22541666230281)) (node (lf 30239724216359) (lf 1008913531397734458) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834057990151) (lf 1008923970718318632) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 860280998456541222) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784716) (lf 3260747) (lf 7748479269057321205780) (lf 1224996691971784716)) (node (lf 16174669969) (lf 8264961079325340647440) (lf 16174669969) (lf 16174669969)) (node (lf 1695889) (lf 8265123225404600696878) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 891813887665029176) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268893319) (lf 3408255) (lf 8560181056392919564330) (lf 10268893319)) (node (lf 101717107859607) (lf 8264961083723387158552) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1117015860944044096) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141303956283577) (lf 1098989367538212938) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 103914654638229) (lf 102265520603176) (lf 8707908139066776682552) (lf 103914654638229)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 1007679) (lf 8707664918298619166728) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 1204359) (lf 8658067569) (lf 7453367386077380771848) (lf 1204359)) (node (lf 188431) (lf 117658683621420) (lf 8707908141265799938108) (lf 188431)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 827461) (lf 1004406080392364044) (lf 827461) (lf 827461))) (node (node (lf 11476770955) (lf 3326251) (lf 7748479264659274694668) (lf 11476770955)) (node (lf 3825541129) (lf 1008919577168183374) (lf 3825541129) (lf 3825541129)) (node (lf 860169) (lf 963869282075574316) (lf 860169) (lf 860169)) (node (lf 16980484325) (lf 1044940128051331110) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 3318163) (lf 6936777503711955402790) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 702645107438092312) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 133605361377491) (lf 8043744285419708792884) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681396) (lf 1099000917242314812) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 88520954912905) (lf 702645109250031640) (lf 9002857882564526833714) (lf 88520954912905)) (node (lf 66524279136281) (lf 8265105198911463276568) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 9298167937122211463254) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 1099005865245966440) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 172037) (lf 3162371) (lf 8560280116893024223240) (lf 172037)) (node (lf 2214830105) (lf 1008913530592428078) (lf 9003056051943247773766) (lf 2214830105)) (node (lf 516151) (lf 1008901980485435432) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1044957718492545036) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 3506487) (lf 8707908114877520871436) (lf 86321394720907)) (node (lf 1053944579064422562) (lf 1117015865977405536) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1663117) (lf 117653516058668) (lf 1663117) (lf 1663117)) (node (lf 8855513644349823500462) (lf 990885382885965866) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83417800140907063963435012) (lf 3342701) (lf 9002857875967457067046) (lf 83417800140907063963435012)) (node (lf 7852236853) (lf 927825091356852248) (lf 7852236853) (lf 7852236853)) (node (lf 1098999269451923604) (lf 8265069186607118663734) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16443547829) (lf 1099000917779185732) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361547) (lf 1008895936929988632) (lf 9003074055346641010738) (lf 10537361547)) (node (lf 101717040857240) (lf 837755296490520604) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810589) (lf 630578720997998600) (lf 1810589) (lf 1810589)) (node (lf 114852675792886373586534460) (lf 8707493781512778776584) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 9597689991) (lf 3375377) (lf 6272640659568023879692) (lf 9597689991)) (node (lf 1368227) (lf 981884785264377910) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1080966172666970152) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 909832138022010900) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731956875) (lf 3522881) (lf 9002812830075578630164) (lf 9731956875)) (node (lf 61026049810471) (lf 9297861653864642740240) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906611341) (lf 1080987063388209196) (lf 15906611341) (lf 15906611341)) (node (lf 16175177961) (lf 990889780932476978) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147957909) (lf 3449251) (lf 8707691958588081111082) (lf 12147957909)) (node (lf 1098981675319574676) (lf 6715425574329711493144) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 712729) (lf 8855446063959214129210) (lf 712729) (lf 712729)) (node (lf 2039929) (lf 945866978798223434) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 927831143905607708) (lf 8117459206319666413624) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 1116978477548273692) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 882810539452432392) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 6789167505832317108232) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 79790579942186610048679940) (lf 3490077) (lf 6789203536828359393292) (lf 79790579942186610048679940)) (node (lf 10847144912193109426215) (lf 1135009371618508858) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 118211393151111) (lf 1008926169741606952) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 860288695038050342) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956877) (lf 3490127) (lf 9002857866071852417044) (lf 9731956877)) (node (lf 16107552912) (lf 963849490866372624) (lf 16107552912) (lf 16107552912)) (node (lf 1974497) (lf 8264961099116549947444) (lf 1974497) (lf 1974497)) (node (lf 8255332435) (lf 990893079265796152) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642899) (lf 734172510832263184) (lf 9002956957358282653738) (lf 14429642899)) (node (lf 135801968418967) (lf 8043618169236979400728) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 8265105228598277226574) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 1044950575089516626) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 121506572181645) (lf 117658683621416) (lf 8560172059089269456956) (lf 121506572181645)) (node (lf 68723839311931) (lf 963856087936139292) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1062954524547579912) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 7305739390291907379208) (lf 2105591) (lf 2105591)))))) (node (node (node (node (node (lf 90119) (lf 2056431) (lf 8707691939896383438856) (lf 90119)) (node (lf 8117414157133615939732) (lf 131952334995496) (lf 8560181066288524214332) (lf 8117414157133615939732)) (node (lf 68723570860077) (lf 7896134290838605381660) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 1099000913752653832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79174032212100) (lf 3490079) (lf 9002812825677532119052) (lf 79174032212100)) (node (lf 127005338427527) (lf 119859854393408) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 1117015860944044072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 882796792805621798) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940489) (lf 3342675) (lf 9002902902068126203924) (lf 9731940489)) (node (lf 63225878454323) (lf 8265069165716397735952) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728595) (lf 9297996781644673400884) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1099000916973879352) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 89619861864464) (lf 7305739413381651562546) (lf 1253401)) (node (lf 9076653868811560468630) (lf 981868287690801176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029609626) (lf 8855419053356566134862) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 1099000918718709842) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 8658034753) (lf 7453376393276635529224) (lf 1597579)) (node (lf 1319055) (lf 131952334995500) (lf 9002902928456405270596) (lf 1319055)) (node (lf 139100906021021) (lf 98959536521256) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 1004411577950584844) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3457327) (lf 7305793435686459179020) (lf 13624500363)) (node (lf 32438747504683) (lf 981902379597906006) (lf 32438747504683) (lf 32438747504683)) (node (lf 12175256455500754599946) (lf 100059853537324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927727) (lf 1098983323579875366) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094675) (lf 3514795) (lf 7453313359374526644262) (lf 10403094675)) (node (lf 3825639475) (lf 7600761203478323494936) (lf 3825639475) (lf 3825639475)) (node (lf 16443400389) (lf 8855446060660679245876) (lf 16443400389) (lf 16443400389)) (node (lf 16712114419) (lf 1004413780731969604) (lf 16712114419) (lf 16712114419))) (node (node (lf 720660063086346376) (lf 878297595049787416) (lf 9002893911361545863218) (lf 720660063086346376)) (node (lf 66524279119913) (lf 8855419023669752184856) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853149) (lf 9150593986731289870426) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558125) (lf 5460866824533992112136) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221568645) (lf 3285391) (lf 9003074032256896827400) (lf 13221568645)) (node (lf 4362346521) (lf 837768497676632116) (lf 9003056054142271029322) (lf 4362346521)) (node (lf 11806208975238779568160) (lf 1008905279020367912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 860278798225293332) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246853) (lf 3440955) (lf 8707610881700160389140) (lf 10537246853)) (node (lf 3020251149) (lf 5756068777307456864272) (lf 3020251149) (lf 3020251149)) (node (lf 14832722061) (lf 963883575726948396) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323242088) (lf 1062972119015325738) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182836931263069331460) (lf 3482023) (lf 8707908129171172032550) (lf 10182836931263069331460)) (node (lf 134702591025331) (lf 1116976278524985368) (lf 134702591025331) (lf 134702591025331)) (node (lf 5839052823) (lf 927843783054721082) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 1004418178912763974) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 1134990677303123992) (lf 8560136028093227171896) (lf 12550627467)) (node (lf 136351858458776) (lf 1116978477548240924) (lf 136351858458776) (lf 136351858458776)) (node (lf 778331) (lf 860278797419986952) (lf 778331) (lf 778331)) (node (lf 139105067180221) (lf 8117233999950018412552) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355835527) (lf 3178773) (lf 8560036924712169029644) (lf 13355835527)) (node (lf 6778363945) (lf 1135007172595253302) (lf 6778363945) (lf 6778363945)) (node (lf 1876165) (lf 123151745286184) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 1004423673115541524) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3293509) (lf 8117396136133673811988) (lf 13892706439)) (node (lf 11745452175) (lf 1116971880478474256) (lf 11745452175) (lf 11745452175)) (node (lf 12322920488879339913230) (lf 1135043453861691436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952553) (lf 1062972119552196658) (lf 17248952553) (lf 17248952553))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 8560136020396645777450) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 8043591147639215128600) (lf 30239992635415) (lf 30239992635415)) (node (lf 991257) (lf 1008919572671742016) (lf 991257) (lf 991257)) (node (lf 8121131065) (lf 1044946177043005514) (lf 8121131065) (lf 8121131065))) (node (node (lf 85837127663781805736230924) (lf 1008913529384468508) (lf 8707773031077955321912) (lf 85837127663781805736230924)) (node (lf 138001260109979) (lf 8043591149838238384156) (lf 138001260109979) (lf 138001260109979)) (node (lf 942187) (lf 1004411577682149384) (lf 942187) (lf 942187)) (node (lf 9445872510601273245884) (lf 8560054936911655288840) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 9518817189505810874372) (lf 2023647) (lf 7453331357280361742344) (lf 9518817189505810874372)) (node (lf 270363) (lf 98966985670700) (lf 8117477222917199183932) (lf 270363)) (node (lf 68723839311925) (lf 8265105201110486532124) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 860280996711710732) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3260709) (lf 7453313345080875483148) (lf 1138699)) (node (lf 1035927981061849222) (lf 131952334995520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4765294601) (lf 1135043453861691432) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 1004411579695415334) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10805715081) (lf 3391835) (lf 8707908119275567382548) (lf 10805715081)) (node (lf 11289920815357093109778) (lf 8265123208911926280208) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470404365078690807826) (lf 1080962874132135988) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 1004413780195098684) (lf 16846315699) (lf 16846315699))) (node (node (lf 3825410069) (lf 981874338628845584) (lf 9002839868166017318962) (lf 3825410069)) (node (lf 31339772813337) (lf 1134990677303099416) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1062970465587028060) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1089541) (lf 17249050873) (lf 9002902895471056437256) (lf 1089541)) (node (lf 1269903) (lf 819750800632234030) (lf 8707908145663846449220) (lf 1269903)) (node (lf 1135011022429913244) (lf 117653515894824) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274567) (lf 945832893937762316) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957921293) (lf 3309875) (lf 8560181039900245147660) (lf 24740957921293)) (node (lf 10994736874783114616842) (lf 1135024766928781398) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14698537163) (lf 102258876825644) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 1004403883382341674) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 3342691) (lf 8707691956389057855526) (lf 14161207443)) (node (lf 3557187605) (lf 8855139800492854706200) (lf 3557187605) (lf 3557187605)) (node (lf 14832672917) (lf 9298276004821570879540) (lf 14832672917) (lf 14832672917)) (node (lf 16980582645) (lf 1004423676336767044) (lf 16980582645) (lf 16980582645))) (node (node (lf 828750302635262088) (lf 837759151089598488) (lf 9002920932959310135346) (lf 828750302635262088)) (node (lf 66524816023577) (lf 9150593950447406153752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843421) (lf 9150666047623862812768) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 6789032397843495747592) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 882786900221427845) (lf 3211529) (lf 6789068428839538032652) (lf 882786900221427845)) (node (lf 6510092321) (lf 1008913530995081268) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705568800) (lf 100059853537320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7584161833) (lf 1004403881905946644) (lf 7584161833) (lf 7584161833))) (node (node (lf 5301739535) (lf 3277117) (lf 9002776801278559600660) (lf 5301739535)) (node (lf 4094009357) (lf 7895891089861657165840) (lf 4094009357) (lf 4094009357)) (node (lf 1613965) (lf 1080981565829988396) (lf 1613965) (lf 1613965)) (node (lf 1657395039200706664) (lf 882803389875388466) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 99516339626131) (lf 3228021) (lf 6936804527508742930474) (lf 99516339626131)) (node (lf 103916265447573) (lf 83567179038744) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 1135009369000771642) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 783715955829489692) (lf 7453367412465659838520) (lf 1286173)) (node (lf 67623924949035) (lf 837755296490553372) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 1004396184519131144) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 6272640657369000624136) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 7305658333200028598407) (lf 3326229) (lf 6936741460621285212172) (lf 7305658333200028598407)) (node (lf 1315106070263562244) (lf 963877535123947578) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 5839118407) (lf 1008919572671741992) (lf 5839118407) (lf 5839118407)) (node (lf 16040960235) (lf 1062930883168428052) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035172900632860393480) (lf 3162443) (lf 7231970434992514236436) (lf 10035172900632860393480)) (node (lf 16040452239) (lf 1116971880478507024) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092016033906830) (lf 1116988373153087534) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 882806686598291512) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 3539325) (lf 8560172049193664806954) (lf 3691175955)) (node (lf 101717107957927) (lf 9297969744653746339864) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 1008926169741606976) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 1062960569982378058) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 8560280143281303289912) (lf 103914386186381)) (node (lf 9224227824150620029082) (lf 837755296893321244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 7231925392399170682888) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1335429) (lf 9445859000902036996286) (lf 8707709954294892953608) (lf 1335429)) (node (lf 221207) (lf 4496818220) (lf 8560280145480326545468) (lf 221207)) (node (lf 33538661785629) (lf 8265123215508996046876) (lf 33538661785629) (lf 33538661785629)) (node (lf 893029) (lf 1004400582834143244) (lf 893029) (lf 893029))) (node (node (lf 5033517067) (lf 3424553) (lf 8707691942095406694412) (lf 5033517067)) (node (lf 7046766631) (lf 138549404860480) (lf 7046766631) (lf 7046766631)) (node (lf 860229) (lf 837768490630152236) (lf 860229) (lf 860229)) (node (lf 139104396091621) (lf 1004418176765280294) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 3277149) (lf 8560054953404329705510) (lf 1543675923)) (node (lf 102816619585683) (lf 9150593946049359642640) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309215443) (lf 8265069185507607035956) (lf 16309215443) (lf 16309215443)) (node (lf 68727597867123) (lf 1044938474622804028) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84122774184073) (lf 1080953530431176720) (lf 8117414167024857743410) (lf 84122774184073)) (node (lf 66524816023607) (lf 9150512885654113337368) (lf 66524816023607) (lf 66524816023607)) (node (lf 1567305453124927516) (lf 9298140915524447191126) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 1062977068226936936) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1409392645) (lf 17249018081) (lf 9002920909869565952008) (lf 1409392645)) (node (lf 1564823) (lf 963865988708352046) (lf 8560280150977884684358) (lf 1564823)) (node (lf 1564735) (lf 136347495268392) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1004423672578670604) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3359031) (lf 9002956940865608237068) (lf 9887652997286160605194)) (node (lf 129204361715851) (lf 1135026965952036954) (lf 129204361715851) (lf 129204361715851)) (node (lf 1663173) (lf 1116994970222805036) (lf 1663173) (lf 1663173)) (node (lf 16040911055) (lf 909832139498405930) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 3244397) (lf 8117414160427787976742) (lf 7748434236364146507923)) (node (lf 3825639445) (lf 810731499300388888) (lf 3825639445) (lf 3825639445)) (node (lf 120960373522580) (lf 1116992771199598646) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980549861) (lf 1062957271447494724) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644179) (lf 963859940656201752) (lf 9003001997752602951730) (lf 3959644179)) (node (lf 136901614297269) (lf 9298275989428408090648) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 122608163479612) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 7453115184498247565320) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617368583) (lf 3293453) (lf 8559955859918876213260) (lf 2617368583)) (node (lf 10805780625) (lf 100066497396790) (lf 10805780625) (lf 10805780625)) (node (lf 614467) (lf 102258876825640) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 891817739512496148) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5301723143) (lf 3440961) (lf 7305712375291212873748) (lf 5301723143)) (node (lf 11068532865973856059404) (lf 702640709660016656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906611397) (lf 1080983764853276716) (lf 15906611397) (lf 15906611397)) (node (lf 16175194345) (lf 1004413779524010034) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537345173) (lf 3252619) (lf 7748461266753439596586) (lf 10537345173)) (node (lf 846777897163571348) (lf 1080947480969183256) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 8120967255) (lf 9150548933142830039098) (lf 8120967255) (lf 8120967255)) (node (lf 16577781943) (lf 1062972120894373958) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 837759151358033948) (lf 8707746009480191049784) (lf 51129237020685)) (node (lf 103916399648939) (lf 981870486713892892) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 828737104602660872) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139104664527037) (lf 8117315064743311228936) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1677860873) (lf 3391773) (lf 8560054939110678544396) (lf 1677860873)) (node (lf 30239321546759) (lf 1080966176089964602) (lf 30239321546759) (lf 30239321546759)) (node (lf 56630687883271) (lf 1080981565829988392) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 1004396186532397094) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971784712) (lf 3293515) (lf 8117414150532183326740) (lf 1224996691971784712)) (node (lf 1425552) (lf 837748699823554576) (lf 1425552) (lf 1425552)) (node (lf 16175079631) (lf 6863008549512073887796) (lf 16175079631) (lf 16175079631)) (node (lf 7852679219) (lf 1004411580903374904) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282175639) (lf 3473791) (lf 8707755008982864412714) (lf 12282175639)) (node (lf 135802102669479) (lf 9150404799263056248856) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 1135030259721961536) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641238713) (lf 1099000918181838922) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121506840682645) (lf 10939269160) (lf 9003056044246666379320) (lf 121506840682645)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 9002812823478508863496) (lf 909407) (lf 909407))))) (node (node (node (node (lf 1335431) (lf 8658067553) (lf 8117450172732132589576) (lf 1335431)) (node (lf 778255) (lf 117660831105068) (lf 9003056046445689634876) (lf 778255)) (node (lf 95509714830349899919622172) (lf 9150593952646429409308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906709733) (lf 882782499154460684) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3375405) (lf 8117414146134136815628) (lf 13624254603)) (node (lf 7046897705) (lf 1008919579315667022) (lf 7046897705) (lf 7046897705)) (node (lf 1663051) (lf 1008905279020367916) (lf 1663051) (lf 1663051)) (node (lf 1135039063399416036) (lf 1044957720237375526) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570224147) (lf 3375457) (lf 8707664934791293583398) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 702645107706527768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 8265105214304626065460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724918087124272316468) (lf 891820491177246788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101715631349909) (lf 878287699444989976) (lf 7305793456577180106802) (lf 101715631349909)) (node (lf 35737953542185) (lf 8855401009271242670104) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 9150666042126304673878) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 8707854069482969071624) (lf 4630683653)) (node (lf 2214830097) (lf 1080959579020197934) (lf 9003074066341757288518) (lf 2214830097)) (node (lf 516143) (lf 819754091852234792) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 1062954524816015372) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3522871) (lf 9003056020057410568204) (lf 9731940491)) (node (lf 1053937981793255562) (lf 1135030259721961539) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832722117) (lf 123151745286188) (lf 14832722117) (lf 14832722117)) (node (lf 1974385) (lf 1004423674591936554) (lf 1974385) (lf 1974385))) (node (node (lf 10182728842672787832836) (lf 3285391) (lf 7305793449980110340134) (lf 10182728842672787832836)) (node (lf 7852171285) (lf 963853888912687128) (lf 7852171285) (lf 7852171285)) (node (lf 134155184144532) (lf 9150548930943806783542) (lf 134155184144532) (lf 134155184144532)) (node (lf 9298276040563618513076) (lf 909835989198389318) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12550643867) (lf 1008913529116033048) (lf 7231970454783723536440) (lf 12550643867)) (node (lf 136351858475188) (lf 85766202261532) (lf 136351858475188) (lf 136351858475188)) (node (lf 16980353181) (lf 1004379691844468744) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 9002641686692668473352) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 10134560903) (lf 3440913) (lf 6567788564747913576460) (lf 10134560903)) (node (lf 1400995) (lf 981891933365026870) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 1116994970222805032) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 909808494965243924) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731956871) (lf 3547567) (lf 6936804515414115024916) (lf 9731956871)) (node (lf 11142328850567594852390) (lf 79167790317584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1062970471896088716) (lf 1117015860944044076) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175177961) (lf 1004423675128807474) (lf 16175177961) (lf 16175177961))) (node (node (lf 99516339626117) (lf 3187075) (lf 9002839863767970807850) (lf 99516339626117)) (node (lf 1098981675520925844) (lf 6862999526919656341528) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120885273) (lf 9150593969139103825978) (lf 8120885273) (lf 8120885273)) (node (lf 66528440393785) (lf 1004418179181199434) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 85837127537679366701088780) (lf 963877533110681628) (lf 8560181064089500958776) (lf 85837127537679366701088780)) (node (lf 138001394393259) (lf 1134992876326191132) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 882780300131205128) (lf 876645) (lf 876645)) (node (lf 9445872513900345131196) (lf 6936741458422261956616) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 84122371432583) (lf 3522845) (lf 6936777489418304241676) (lf 84122371432583)) (node (lf 10847144907794660253702) (lf 113260637044800) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127008023044231) (lf 1080983764853276712) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 1004403883113906214) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956873) (lf 3539279) (lf 7305793440084505690132) (lf 9731956873)) (node (lf 16107552912) (lf 1008885487811166224) (lf 16107552912) (lf 16107552912)) (node (lf 1843345) (lf 9150404814656219037748) (lf 1843345) (lf 1843345)) (node (lf 7718199347) (lf 1004423675531460664) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282159239) (lf 89619861667856) (lf 8707854088174666743850) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8264979098121896673304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 8855401038958056620110) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315284664) (lf 1044957723190165586) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 117660831105064) (lf 9002893916859104002108) (lf 121508719730837)) (node (lf 33539064504365) (lf 1008892084880932892) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925315) (lf 1062924286098661384) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 7453313342881852227592) (lf 2105583) (lf 2105583)))))))
set_option maxRecDepth 524288 in
private def p37916 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0a191c26106450c76130831c8643098419042c384be0b0a244c45d0911121622e848489031174240448388ba120a2a5c5d10a9515362e8854c8bb717342ed45898b9e16222c2c5cf0b09160e2e785828b0f173c2c3537d88ba4df29bcc3b926f14cfe12f933ea533174494c420d84c20832959c44325651a2e12e868a90e32574438538f82ae069a9c6c685200d220e4418220a71717dc39f489792ba225a9aec17926ba069a45dc95d11754e26032823aa70f1c7c9c2c8e712a54e0e17380a1057d4e064368952a6ff1a4434b8606a6fb01b43228488a6f70394071802ca6f3110c3a7817707054dde12083fb036607829bac1c901ba08ea9b9c61f0cbd4dc6121892903c221fe46f887e83bf078416a81dea6df1e541f6536d856a0fb2355c6ad0d56181a9b5c44302ee0dfa4adc95d12b54da69b4936b16760e5c59c536b875e0e74627536987620e6c1d68b709f8f4da47e381d903b63e9a7e3cfc703aa3ee29b4cfc51f62075c809536780c24d960228082a6c70b9415e4b8196622e042028b58a6c30bb436c82f898ab1ff440287dc96ef31545bb535f88c2116c29d534da69a300c5fb83f917b94d762e8926d26a61d542a8534da69a330c1fd8cb6a6b7012404643ef88820fba69bc223045a069244ec8d11139315669b83ab072a315269bcc6b073234da9acc22b047206925bbcb77168e0e4c5c65357a6a24d4a9aac01d01054d4e030828ea6a3190c31f8816a69f09440d2534d880a10446a6534b8f2a0fba970c83125c14d2612b81aca503097431d828a91474a044515347819a0b8a9a2c253084e17049a043f188820fc29a1c4410f2a0fc29a0c1bf04114cfe33f80a705814cf640d87190f6d0ab604982aca6771ae435a8606a673024c158483f859a20fa99bc193031a413a275c4eb09694cd693e8850a4c33f740c690ca96bb49845ae933519f20ebc67f5335872a0e746884b5da4c22db45ae839716c14cce40287fb0f054cc640e87b6a65f05e42a7532d80761192995c223045a069a994c0970561119630a8464907f18543348453012600ec41f48e7923a239a993c223045a06b2992d293028521b648e886ca6471ba436c8816a64318943eb873ea5b7114c0eb92a125b64c7e474886f91a221ba98ec5f50bee1e82936c64524d94c6e30f863b0f1d4c664058807050e0bca98bc58d16814c56352843f019a0b82989c96512ce250a226c81f0872093c209844ca6232084225530f8b8a20a42eb530d8c261ebc346530b8c2e19a404992c7055e4c2693e8888a60f0c34982c8ad10cd4c0e3c7882f102d4c0622e85d30ba2122297fc7710ef2205a97ec097055d22b64af88aca5f70a7414a9124835f186c30b9232835706ac11281aea5f304d428f436b887a0daa974c43925d14bde4b988a2a5eb248443bc96710ed4bce0bc81ac8f1f1e443c78606851b0974146526d84ba49b2978c6210eee196a977c7930b5a1f8a976c5c5049e4ba42eb88db124b249c49252eb887a0e4c974c24f089d4b9e024812500594b963c681b907a54b8e220879d25c31aac40b52df8b9a16cc2ed52dd8b9e11043cf8816841b1c4409a831e8417082c111820ca5b70ccc08d814492c31844137484f9116258442752d9820e021a96bc33d05a209c296ac2d925a703b417d47858f2a205a3c0c7850ffa1e02968c8310fb94b3e49b888ca59b0a8413652cb8f5a1a32964c7ad0e414b1e01c82d304e14b163338688a587073c0a252c188a6119295fc669059a1a2295ec25103514aee06481e903e608ea95cc8e3126f255c49b52b78d7e0bea957c1f90206032244cd2af11314ad6128842a908f211c4a88720907f0ac444c883f11c21192959c75903060e0a958c111010d4a9604d92a491df23bc957c95f11c14ab60eb80b8a55723bc4af8888a55300ec16392a78c3a09b2952c01b002602640838085254706740cb823aa543186401f8464a53f1c3c3cf8320a53b04740a2529b8c360cfc13852998eb2060c2a7529788b21bd408e8512a52b0514949c88f10d724fc435529191de257c428528f8eda1dcc40b468f8f261612046c09d0191022e046801101151a2e31d837500d20a3a2efc68f0bbe1a2a946d28b033e059a945c125047606640b352898cce1a3293dc09d05ca0afa093c1670046049408480c8824b049c092823a8fcf174c35d84ee8fcb1f943fd87e6a4bf09841a6925e800b0014000927aa50f1bdc186528585ca0bea941c7f90d9a25c4940c973128149fe4af88eea4fb257c44c49318cd20aba482c84712092106420893091d72104475527b8cce12a2425c84b113549e640e86cc91ef1bac32e484b909623da44ac95f112949de4918861928e218293ac17d030200b2939c17f02f600b2938c17502e600b2937c79303821612936c06d051d49ae461897312c549a621c844ca4cf028417382c2a4cb0d14094831ea4c7498c1d1838b073e3152931d2631a6e0e34635526387220e9c6275261a4c2498c1d4839116e1498e9308d37071e2e32930c3a307160e845bb525f82521c1c18f525d844a08b4104525b84a205dc0d65259900620040f681f70475495e113822f0411495619e91f2a4a7495492b9252a0ff41fc19890a4a4af0ce4193919ca4ab0cd492a5253a4a6495619e832d231d494e8c183312395494601a803d00723e9a927c24f0895) (ReplayFast.packedGroup 6 0x218446c8947089e158c67f838916da05dc128943982ae06a2a1bc1bb02a2081aa1ac53309bd50ce3fe88050fc550c642c893c9a5f162c2e0936d082634baa17c751102d1c2e3858816a85b1aa4170542b9082222a9c8d39109bd50a601d80b8a7d71e741f852f58a2a1614402854e8b3f1e4c2cf87e2a5db10549f54d2595e62fac69292ed1a2134965f58c4b15e608fc69492f51a5e0c0437686e526ae349443089230bae20b46885427901a0bca97ac23f0b265094491886126ae34b4651841d25e950962c9881f0bad4bb627e8d2d047e20ac97693cd0822328a692d3c90b16163c3f187931a49508e0d994218f160f52a0fc67505795076410941ba4d250663dc940392a22352976c8d9128a236c47e886309e2500c976541782ae06aaa0ac24f26d9504e063816104094fee352882b27f5504644988e8a81f49cc1c2540d81b2139aa05c59325e95026120859326d9501e3cf8588a5eb090c057930f25ea248c10c886101e950160bb8382a77f1a8c9df540389e234643519401819e139c24a86cca7ff03349fed269278e03d29fdd3cf27f34ee4365487f90fe25ba9fbc1b90f1a0f529fac227046a069a9f9c17707094fc6030828ca7df133c29b5397a72e175a9f6c63b05194fae4109268a7d307042c353e78a2a1602272c6a309c94f9603c80f6a7c7191424353e1837e10b29efc4af0b0d4f7630b82d327b74b1c9ecd2cf0d194bd612192f4a7af09440ab8204a7ab0b1c1ea53cb903a4f2c98753d3895e4f460e5879f0b0d1b3e40685508d931b3c3f586c8a79f09049e653cb9242248c4a8894527954f364159268a7971ee43f886caa793312c1fa8d11279234a4416824f24d2236c43193cb15e64f349abc07926ad4f3618093cb9a220fd462593c91a52140468883f5049e312c416926911b2251469693b389ea4eca9e4c4ff09fa13c45798d2d1a3201e4125882b019e49a407b93c790c6236a2d6c5d10a2a16b29abc0f7019e4d5a9e2c82d24d14f0e34e87370fb94bd698792f503c54db6416936ca78306ac0bb83bea77f033c27253bd928a1b329dac82d27694eee351846f09cd4ee646e894a90e721cc46d53b7a6c6021a9dac3ab11bd4ece68c93b18c9e1a8c36653af8bae4eb64928948a6234c4407b48fb91f621729d5c11101154ea612c85daa74f1aa417153a58c764d4a9d1c0f726221b329d0c90511c94e7e3c48572a73b4c4c3dc539b8d7e0c029ccc23503594e5e3dc939592a224829b6d36d24d14e4e0628204a6eb112c9b6c8db124a175a9b4c89d11094d8e02e805f04754d7642488808cb7187c32d535789e634629a3c22112554c6e07a86cb262321944a5530b8036020a97ec0c100594bb668c92eb819e03da466c8cd12514b8646183d2a5b70a941ea52d9826a1c4419052cb8f6e184c3dc41278092049a95dc049257513ae22f84eaa59309749ae52af84ba4d5a94dc613259149ee30992caa49f10e49764b778b9e4dd24bdc44526d925e63c892e092ef09749b14975887e4d1a4b9d36916ed25c612e931a92cf10e4988446588a611924b2c2d32615257e01f92da92bb19b497e4957807a4a6a4a3c82d25d5249e02192ae923b010c96c491184be49ea227c439089d0b8621f82e0895b115c25645d78b8a175a1b6c43d06d90b8e21f82e28953115c2544369887a0da21e8c43b07a10b7e21f82de91bf10e4927444b8872112a224c4390891111e21c84468a231164288447988aa11e2286c4590a19143e22c850e89cb172c27248dd91be2372466c8df119922fe46f88be9157237c455486591be2192110c927044121f6493887c91fb249c47e48d1924e2442431c92710c521ce4938872801f2344007489391a2224a42cc8d110b1212648e88489233247448c4909923a242242bc91d10ad25164a38944914f251c45348a1928e228245ac95d116925464b38964921f259c48748c592ce2312459c9671165221e4b98886909b25cc426490d92e6243247dc97311f5230e4b988c2916f25cc45b493f927e254248bc93f122d233e49f88ce918324fc460491592ae2452479c95711e5214e4ab88528bd3257c2f4483d92be20f2480c95f12011fe64bb87f8925f25ec3fc492d92ea1fe2495c9790ff1221e4b887f88bd324ac2f44885925e17a2440c92d0bd10886443822090b72214110484d9102088206dc85b01b5003e426800e909321240074845908a003a421c843001d20f641e800ea72313a425a52d78c264b5a1e9c43b07a50f5621d83d48aeb171c2ba45738b8e15ca273c5cb09cd129e22b84a68957115c25544a588ae1292289c4590a254e0e12f9382a6df11049b7468f8b9e1a3a9a9c25d26a54cbe2e8932ea69711049a55345818a4d12987c24d261d4ca641692e8a63319b499452f981ca4c62972c71125f14a8622992a0a58f185c96352df84aa4b7a94fc261253d49be21d92e48b5b16b493742f3888a0bca277c5d309dd0aee12f82ba857f097c15f42bd84be0af22c0c5cf0b0112d622f84b4a4cb0984932438188860e021c2c44307090e1e221838687e711041f943ed88820fb21f5c44107d50a3e12e828e85170974145429184ba0a42160c25f0581499e12f92668637098418d431f84c20c7a28fc4610a3d0a2612e8288890f117424345538ba2154a2a8c5d10aa1153e2e8854e86ff110c1bf43838886)) (q (ReplayFast.packedGroup 6 0x1a9e30d87610736221c13586a7110933b622287ab8dbe0be216fc399064a11042218e812a3e0b7c73c8345069a04a473e8ea70646186c37787ab19da09c4447893f0ece1c7a676c0390082382c26d8e848f570b7c73c8441088604a419186ef07320d34753861b068a3a041928ea10f5e1eac455c847111d1eae753861b1d02547c1cc83252a2e09aa3d2d50b07320c949ed42df9d02547c1cc83251b6a110421b8443088a53ac75086172a4a382c01c92c71112223493e89372a161a34a848689261a1e943d58e750d7e3a9c17f835301da39f44558d3119da0d9416f550b8cd2542c73a55259d02547ca9254eba9d63a02a93d507016953aea8f8441195e546ca75551f85a20b14a8f48ab87320c9430b92c72a1622444468857126e02ec204868c85bf1a9416f88ab125d54962208caf2a0253aaa91c10505ed540622084452a0154860c58b3aaa3f3a84a8d8e74aa3b111408682f6aa371104222941eaa33050c9c0871eaa2f3a0473e8ea71016200c22188111d421f7c3d78d3907361dfc6bc55158e0e0c72a89c3fb1a0d54462978e84aa1f50c405c550d812602e2a85c441088a199433382c3014e3a42a84c3cb0cd24ce2a83c853111953ce30d86f729e554165f18be107fa2fb2a81c763128d540604e82baa527050c9498960a9ff00f40a1929304dd53f637f81230a2153ee0ab842ea9f3063c0a154f796d253d65b3858d16dd53ce67b826ea9c309c467bc71f19d324fc4474399a9c2110c222839919d2110467b8c95054e39d415e82bb0cea0274a78cea105a6382aa77c52d1d3153b60e7842ea9d70f2c73a54e9899a3a82a73c6f70e3d0e661cc94e3888a044417b439988860e641de94e30eba538411b8441045211146e381a7006a517473c849d1d3a1ddc753861b0dee1c7c4aa889304e20be436f8ea105a23a040ab842a8733538c40188110efe39f41cc829f053a3a746e384450222539637582fe873339f4a7294e10732200c11494e7188e14c42ed54e7a9c653840ab872f0a622eec62685931d315396a708e7d073208dc11481a8873353941c9839916c1539659b83951885538ea708443128e0efc73e83970736310aa70d4e11cf211042218327065e0cc41968e7d1c8e3a9c74083bd077e055c397842ea9c31104221831d28ba1c1c723833f1d4d537e1dd815d03515376221844529b7018414454d9881e259aa6bc43b0f16221aa6ac82b29a7092c9fe54d1a82209b2385c70f0e15533e3c587b884d300f413454cd8e521cdc99d54cb84b205e42ed87fd0aa1531e2de8bef2996340439d94c6a99716f45f78417195d53260bc81a6a98f353c20e8caea98b086407b54c3818a094c10454c183961e7c2c254bf905e1cbc3bf54bd906e1dfaa5dc5b3297320dca5654b7810201fc01653c7a78e113aa5ac1b329671e2c1e954b18eae0e1aa57c81f0b1a175aa56c2550bb52bce1268af286db1d1c0b8836ca84710741539422910b224c44254ab8e2a0d723fcc6c5128a1fe2a54d273005a0c4c1c1487b928a21ea973c09d04be4b9aa53d007031a43aaa52c39d02d61d141b654a3a94647d43b3924ca9471d8c3b491f8a943527c5d7855b1739527e2ae85671b35527666f856716a9526ea4c8cdb0b1e2f7aa4cc58d0b262f5aa4bc5610aaa36542c68da2a917158ca4554958aaa2cfaa49c6850f7952460c18552a91f1634599548d8f124e5aa45c561174315545d0412f826604bc11d54898a2a152a6acc78b0f123562a43c591095552160df84230405520e123840f10420e842255481888206fc11d547f837e0fc2a3ec78b1b5951ee0e084b10b0d2ede5db858d175151460b89450a8f30fe415393f6a8ef0c94a2e925291430f544509268a78b0f54450c8c511a9227e12793c485af0a9c1fc82d7113e228497b88d905c21fac9344d19837e4d2a331c8871a31198633085eb0cc55096a129475a4ee03d2a39c14d02b600b242dc85b01e951c602180c8a8df14542a7546d8c4a1cfaa35c67d058151a609d823d03c1519e1219424a8cb1e243dc5445a88a0782a31c805253e0e0aa30c16d0441517e182926ea8bb04a418d545b83061542a2cc1790aa14e5e40f9396a8af4e542eb545588c2117c2c15443854e4c54a2183d4a82706fc10352fd8b7a08b40ba817327ae504c97e5453843a03daa28c74706d5513e25981c90b0d513600e8166a63702bc98d544b838a08eaa24c8fb01ed511e43f81e2a88b21f44655443918a22929e5c6852795510602480c8a87f145494c543d90b223a2a1dc8f310855086022936300594f7e9b18082a793404c14a9136a767104468253a38f264f7a9abc8d1036a1e2411085450ae534be80b8295227534b60bb81a89a534f1c9944d1182464d72682d26903c6328e43e88da95e7033c07a4947928e14044a384ff15e52fae0d98bea9147228c3654c4b837606f40164af39a522bcc1278d1095e72bcc6944beb88125082579c9471a5a20a49e48af317d6094c0628c4b1a22328c9d98d2f12964d0446e8d0507f24f12579c9471a5a20a46258d1119464ecc208894b11ba4f124a3c94709fa2bca692c23b06f20bca42dc86110b534664a086ca95e734b4579882b1a212bce5798d190496344268ccaf3128e13c468c80cf1a5a1a8c6258cff8c9e01e49d1494786022bcc694824d1a4a3444625882d26ae) (q (ReplayFast.packedGroup 6 0x3df437f8d109d8312dc3d58f3101a2285c2458f4c9cf319a43338ec11cf23d9a78fc4951e3d52963d580d1142e126c2478f4ca90f1d741e252938cce4a4aa15c33904dd4f6e336936926314c3693e82b0a5271afc34452818882110c2228365857a0d9415d4ea78882110c09483229d43046c0a14e9d8bfa1cfa74cd4dd1ba13a56a1586529d23110422184450512007419185f705153a2e2208443088a3a1618e831b0bee00741484de3891a126c6f14e81812602d273ed4dd1bb9378ea6e8de29cf31104222867f014e0b0a73acce92535395e33485e88f571eac0684e478cda12a2705ce231cae075c7a44dc78aca364261dc60d066630ea6dac5591b4d213e427826c99e3172c06c822099db046c197929298771bdc6774a1788861114322806d05211eae221844525010d962fa801b0521035630b8271259e4a22068c0d11d0a0d9474c951d1c1600e406a88891122223493f8857126e133425b8ea11d22185ca8582d325120e6604a948701710356a8e8e0b01a23a141cc8325258e53a2068c0410c3a035472380d107320c9496088e911ca224c49f826f04e2547c740834f06aa39f475383ad0f551d8665181e086cb0354723852f1d0a0d942458e8a86cb0d9406a8e470ec23a742978e850c7208dc408854f0932121c0318dc68f4b0254448885701711d8606a8e47092e54421b2c0d50a4a391a16fc063090d09a604b866d0955080604a80b881ab1e9406a8e9904022224456888f127e0e64192803d112221b40a2814304d20d9416f8ea686cb03441208399064a0d94390871f082a20841d78e81089639f446b8343117639e4a52830c85bf00f43d28399064a035474c8201112221b40a18145111222b4068818f1cfa0d441a38e811cf20fec18786ff0a463a52134c0d504d23a62100c201007a0e64192827104d3187430b8e8509ae3a82100c4412a3e0b7c7408e7505920b1c7508e0b0fb6080421840d5807a0e64192844501aa3a9c30d826912ae09bc16f8e7505920b1c17b82f91d42382c36f810519da3a72134c0d51d4e0d9430d87a5007a0e641928891111e21b449f8a1681ab1e9401e8399064a03546e387611d0a09a4448886d028a050c0ec818b187509a66e3803d07320c9467886110c2e3a747508db504d20a7473e87770dbe19826dac6171d420b7c73a82c709b6382a678c399064a33c23b0c0d51b8e00f41cc83250c3a1d844488cf184e209bca8f829d18773a041a88e7c81ab00f41cc8325088a0354742861d0ec2224413882df1cea0b1c17b81051c151d8630e803d086f239c96040d58b160e6411b880b088208c440887350e76149c74a85850a9e03540e7876081ab1e9401e8399064a0514434886b122a223c06a8e910ada525c2cb40d587320c9426184c11c164b1c75040d187320c9406a8e9d0c2210dc61d803d0f4a09c4448886d01a23a046788ea706a253e473e4a17828a1c843d18a169a73041c0424cf186ca035474e861107320c9421b8c3b007a09c4447893f19df1d8c38f40d1886e110465780d51d3a18441cc8325086e30ec01e8271112221b43d2814519de3a9c06a8e9d0c220e641928437187600f4138889108120342677c3f501aa3a743088399064a10dc61d803d04e2223c49f889110da04e4220871506ca0d743538e95253a1c84648c409195d30ee1cc8e4718760d4c7538365086e035474e8611064a32446778cf704d533be06a8e9d0542538c6e34ced8542371a648c39906a61d8c7534c3b886e035474e8e7d053e30b254cc111010910de06a8e9d073211044018811088a547c16f8e811cea10dc723834f06aa39f4753877d0eca35341538cee886f0b7c73a82c71c161114a9184368f570d9438f44378f4a00f416f8e752a3e3a0406a8e9d0c220e6419284451b8e0a841378889115a10dc1a883431d4e39e41b2830f054e30ea21bc0d51d3a371c1508139046e08a473e81a52a41035622280d505be39d416487ab1d410b7ea80951b29e1035616f87a5007a04e41cc832501aa178430e861b0c2e3a147538ea1086e051443389010a5a324439d8a98992308a411884db04092a6674c88030452301429385db1d2a2ffc2c68512886f035430d8ea70c3a3a1416f843729de285e0e784410ec307642188e80886f185c750861b1d4e1f543eb8e9903b23a0206ac2df007a0e64192827111221d847538a1701a321b41cc8325007a1e940a28143047a36d422084370886111439a873b1af22a646a78d3919e252940d9816b117a088406a80d11091285e3b08ea707320c9416f803d04e2224443687a50882050c0a28a171d0210240ec94c71d31285e1cc8351031e39f23b0c399064a0b7c01e8271111e24fc448886d0f4a110c1b28761194d0d9637b83651cf11e9608e811b1d2a1a9c73c476187320c9438f803d02861d841ce8e7c8ec300f41cc832508861c7c0a1875d030e0f12353c44108860f3e09a871106450f363d1843086cb110422186ef0dea0c8c09a8e9485bf391c6768ea107320b7c1aa8ea70c360f341b28e0b05a61e921e6c39906aa3a9c22087a30f5a10c40ff8e9886cb391c6768ea12a160e6416f83491cf20d5475386f7069e39f41fa83251b6a202c2208803086e110c4088445015607eca8084311cea1f74164858b1922285c6578ca717a20f3c1e6836503ca21d4353877f1985) (ReplayFast.packedGroup 6 0x23a4471927f10de24dc343858d0b2630342558157001604fc736493b9f1620047cd86bf1012174411985cf1c7a4f5c1698c0d0bbe24ec47395390b1e075c5528d971cda4cb43ee85331e6954e62e88bd4981b17442e7858d0b263032a9bc4b90996134c7b58f351c7a00eca9ac2d329d554cea9986c50d7e2b3c2e685d1161254dc7cd95350972132c26985bd1ed63cd471e8c0f007602bca755535959e54cc2e685d1161254dc7cd85cf1b222aa47c595350156133c25e8f351ed615b47bf92e51dc654e460781571cda00fc08d84652a774c7c09f55398ba617342e88d7d019e173c6c883891012200411f859101ea367443087e311b20fd42238d6aaa6b17342e882332a6954de2e685d1046613542689535999a38f49eb80af181d54ce28086c4a75b4ef422752e990524c3c6c9d3ad0d99331e42988428d8b0e242e685d10ba61b146678ccd198e20a435186cd129623749948cbc8d8b2b3c3628f9b05a638f45c8c10d06011b161c485cd0ba208cc2e7868309aa13447c586c507ea2e446cc8d930b1e4f5c6084b918b9a1744364894b11ba2e446b58d69905611225c8c5d10466173c9948d690b1e4f5c5fe46c59f1638f42e685d1045608cc2e98f190412076c6078c0717fa304441692e90d464ee43624acf871217342e885d317222e745678b9f0d4620a4366894b11ba4ca45c24acf8ba22cfc280808b159e01e46fd53bda77a2362a98c0ed0a0954be127882d0f12163420794d92a5b500c3db552b8b9a1744a94c55b0ac231d2a4fc75d0b9a17442b2949eaa4b0184a91c04503422a62a90c12b0a3d547e2af8d1eaa3b17442e78115023a046c7188e170e22147aa8bc46125c954461b0830caa170cfc1374e0d9c4e4df4706550980c6120a2dcc8330b7252b2a78c79f03960fc2a77c41508122deaa0dc8210f12506aa75c6671bbb18546ee53e380da4f8aa74c4252695523e595948f1659538e41a87828f0b20c43c2530582361bdc1998143260a0c3a677c60d19dd531e1e482c0a94b016c13f54918c763b6a992c29705014a06172828c9be702546f94fc185a6255a7cec8c507a53e5e1638fe89f1b0cc419f8fc09f13025408e81d70ada0514433927f120212ac7c0c5e70a253df631c84849e930b3c7a44f738bfa0b027b6c3d7267d3d9e94a92c69ec31afc32e4f53867a0b3c1384f4d8f2616027a4c33b03aa4a541384f3f857e17d41464f31812a02d278fc3d706413b9604a866709513b8633482cd26713b6e1b7828e9dab0dbc18f4ec590de050a760d325258d3ade40287fd0e721f7a753c75929213a6604982c705624c24748c04104e13a2e01c80351f653976091832d061e39741384e7da7424b0273cc063123939a616182709cbb22b444442a985560aa471fc27704f24d72682c2411a0938e609186ff0a2538ce1fe8c989c5b24fc49c4e2991ba113a709c827089d383e20a8cb89c07380c0a24e0b8ada144a701c86b11ca4b026fec83d10cd37de44a827e9bc719a43444ddda5824ae43444dd1852a09ba6ddc5c90a21285e161826e8f57034414982951ba91a9e3758658886f1d9438f4399802a007454c42c3886e2242148c2d304d903466ee8dd1006a36ec1cc87ab0c22133426784b7099603447728e131daa3b6c1698667012a09b44448891111a49fc42b89371bf903466dd84cb096e133c2668dd1006a1eac0688a170882110c22286a71d160c944b08889112249fc42b8e031d4e0c8c08a8023003a0a442fa82c31bee383c1698de308ae025442480b900aa382a6f1cdbb099a133c25b84cb0d4e374401a87ab01a23a2c1928961111249fc22084431c060c8c0118445003a0a442fa82c31bee383c1698ea71122215c75b8f611bc63972701cdd1006a36ec3d580d11d160c944b0888d126e222493f86a7099612dc26784cd0882110c22285f70dde17f4383829100360b0c6fb8e0f05a6380c75b8f611ee6388e334927a9c1f3e047b68f8d1d8a02543368df29c070b4c44689371122215c444927f1ba200d43d5861101a2285c22b8667012a12ac34685e9017216443178f489bef38fc7168e291c66383c33380971be537460688e911ba137ce2b684aa9bc7075ca864dd187323a640684dbb87321eac06882a129ba3a446e84d11a59e1a221cccddd099e37dc6f18ddd1a221eac30880d1142e12dc2658dbb04da37cc4448891111a388c79f8f4924fe215c49b83989bfb12ac6f4c0b91b8316449444dbb81a253746fb8de31bba34443d58611054236ec6f4827106620cbc70185331b8137ce06894dd1bee378c68887ab0c2209b46f98de91b7537ce24a87aa9bd3223449b889110ae222493f8ddd099612dc6f18d110f5618446f98de907334a2433383989bef37dc3d580d1142e3d4ca6e84951bf937de2668ddc9bc7377406892811bc637dc16382d3099a3b126fbc0d12502383c16484cd1c7d378e2678ddd81a2377473e87ab01a2285c78f4ddd8f56034450b8de29a230344a6e8035007201046ee84cf1b751eae06894dd0f5637dc73484cf0f5634447cb8df70f5652942668f309a231eac71c8df7006a185c1698e791d823d9c04a8d1111122244446927f10ae24dc25580b90d1a16447c484cb1cd352947984d118f5639e430b80d1142e3d3402a803508aa110c22292c705163a443168ee106620cbc7ce8e690a56)))) (q (q (ReplayFast.packedGroup 6 0x4f47368f8b0b9a173c1e18b9d16be07ec71e8afd0d8a3e840e781df0ba62eac4e38b9902a20cc401c8ee31a3a3dfc285856d1ed62d8c19085f70bfa12d4047801b014e4c047618f51058e543423a8cc696c73e2c1e18afd0d8a3e841988ee3027a39b42e685cf173a2d7c0fd8e3d07ae2d6c1638ec296bf3e2c1e18afd0d8a3e8419e8f1895fb04f47368f8b0b9a173c1e1874382c62e7209ecfa11f1617342e783c3173a073c3af822b046604e41038743064a0d0c771811b0dee00f430d813d10ce21b44568953061a1c7c1b094868e873e2c1e18fa1067e1b162e685cf29ed0f0e5af8e6d15fa1b141e18b67039e2d7c736803d15fa1e8c7c581df1b72202440085cd1f421f7430d833f16d2051c5b0886d105a254c5b187430e452d9e5af8e6d15fa3e2c2e685cf1b263e8419f8b6916ce163c5904d9396be39b457e86c583be2c2c1978ee31a3a3dfc36285d30ba24df474f8f8b16be39b457e8b0b065e3b8c68e8f7f0b9e1cbc2418bb700c63dac6fd856d052a54ac5d44d1d8ba2173ca8b4bb78ba2173c2e98481090617d400d84b496bf0f0c57e8f8b03be173c2e98b5f1a3a1f5c29585331f363dfc79a86170a8601049608f5111c22edc4808023003a04a49808ee30bea38e425a856d1ed5347657e8b5f1f16202440085cf1f421f7468e8e3d009213240b38f6b025604a47bf8ee30ada0cc45b34d1d95fa0f0c5af8f8b0b9a34746c9858f16d22d541318b429b27173c5b38b5304c62d0268ecb21163e0cc41638ee31d860f5c2154c1180822db6a6892c096bf2db477183c303f638f421383f515fa1d7c1c48b5f066230447d04b5f8b9a173c5b48b6716be2d845a581b90f1a20b412782c7278a112a608c1fb1c7a077c2e687d71f360b4c5aa872f0aae2d625b6c3c3084e2bf4400880f02520c84383877b078e1d7a1e1cf8b03be202440085cd045608cc2e787e10fc62db41e1820909923dac2958f7f0e5e15b45d28be58aae2ea21e1cb6d15fa202440087e10ebe077c11c85d1101e174c397852b1efe150c7a8937d176e04a41c383c2976f174c2e881670022120a5b6cafd101220043f08b0b1e320cec7364afd8ebe20244008afd16da2dce39d87e096db0c943d183430fae0d3c7718fa11cda046c37b861b007a050c9c0872095fb202440087e306a21f723fcc22b0466173c5d4858f166210a45bc475f9f162024400880f0b9e3c0457e877d16e61f845b68429176e1d7c5d4858f16611d7e7c58f011002203c57e877d16e620243ee8b6d0fc210a45db84251f4236e42e788250ebe1fe45c383ad16811fe634185c30ba6163c5938b230f1a1a6c3fc8b2e976f17345d78b89075a2d0a5b6cafd101220045b987e10fba203c3be8fa11e023e2c6dc85cd06722db43af8b69104a2d8e34185c30b9e174c5b38b630b1e2c84213869b16be2dac3c687f98d461fe25b9c801101e2bf43be8fa11f1617342e78b7317ca2edc608858d0e322d9a608cf0116de0e9c5a44be597622da438c8bae96e73e2c2e68801101e2bf43be8fa11e022dcc56a8767175d2b562e685cf173a08ac11985d30b1a2edc5cc882502c6081410380ab018a0fd456a8b8f049a033c9fe4b738b9e20044078afd0efa3e84780876717512bf67c585cd0b9e2bf45858b730e762e76a478b9d174a164c5d54b9d8b1e16445d84b7395fa2c2c7808f8b045608cc5b98b7982c6081a5b9c239101e173c214834b07062de45b98b87072e1cd45d44b798b9a173c5bc8b8916ea0e5c39a8bae96f316345c78b79072e1cd45db4b0b9f16077c2e685cf16d22d9c2c68b6f0e5e155c5b64afd9e02077c11c85d1101e174c19b83271cda3b8c92f852b070a4df47bf86c58a863d420efc5d10b9a077c5ce86c51002203c3c1948a83bf1b1411c822b2872077a552c239045614bc0d441df954a134455284cb1e6a2f9471e803b08a616ec2c586c50b9a17442e98f9b265a23a442c84b91ed6025457e8c1103be36746cc86852a6202d20efc66708a64cb4470927f012a12ac0da8ee511d2216401d85d1048634746d094eb295e02bc4908b0b10ee04440ef813926b1347604a86a31b25304660a80b90d0a304257ec03b0ba21afc28094eb05aa3474a0a8bfd015e2bf2974c0d9285934762e685d1181e02bc5844be589a62a963628f010b9a17442e78f8b1a3a39b45528d9117ca303c2c88d9d25d20cdc68f4be58ba2173c2e68aa51b222aa43628d1d1cda3e2c11981cf27ae135426784bd1f363cd47b5803f0c2a4b042b688e91efe21bc972813f02363b8a552c6c51a3a39b47c58233154a4f5c0e785cd0ba6031428284d5099e12f435f8f9b1e6a3dac01f86152582199c47088e911c649fc4378937027e1a1c005858d09552a963628d1d1cda3e2c5528be525d31b1468e880910021cec3ee85d10b9e0d6c26695170a792f96780833717c934767c58f010ba2173c0ab815d25d22a945f283391f421cbc68e858f1b2a0e9c6394d1d98260e9c5e04be58ba2173c68e858f17c92a9660685d10b9e2a92974c15d1e0217342e88d1f100217342e8880f0f06366c1d38c749b274ba441480b3159f090c49dcd930bad1b163628acf0ba208cc2e7953312761354268869b27ae3e2c6068aa59b2e163c60a493baa661b1435f8acf1f3654dc7c5893b099e12f479a8f6b0c2a199c020846511c2) (q (ReplayFast.packedGroup 6 0x12ac16980951bd1142605584de801319d431280050a1214cc2958009015608ac11985cf0412178c7958f271e5e3c2c2b681db17ad178e01c86112582047e01c861111c223a493f890110b2224c748826d053e0a5c1508855012a02e405a80ed0bc63c54788856d023d2156787832d0b85047e38a8e39023e170e7498ef91dae04861b7925e823f38e404a84a7017212ac05a85e701da08fc0678513023e04842e185e383b637d477f8e9b03424d9a2e1c5c31b6e0d044598882801300e430885d10ba60b3c42a8f0b1e2a3c44787856d2582238444a927f120237cc71c85e30bce3b34289850d24be00242a183611e1a4df49928e8290ab19d431285098fae2d8a26bc1cf086911c600a935483bf0b34a86943d08c900160ef84cf08e2149c7bf80050a6639b40c68dfb079a3d442a1852d1f1617342e8822b046638f410281d70ac6303a238c4d708e2133c79a44d79f4211c479a8e3d0a12135c42a84b71ed5215642a84cb1f15215604a83cd1ea21154023845b000a061c2e885cf0ada3dfc97285291dc639b4199811b006e075c0a2886710d220f44298051016603b4041450990aa3dac238850890ab37ec2388f3510aa255c7c54845920a21124abc00509ae06342b68e6d0a523dfa42ac4711e6a0014297818d1cd91d7e166950c89b30cc438f44d7800a20042e685d1101e173c3bd84d71b6a365226bc5cd0ba2173c2af8dc6878723bc232430780c64c02002c00503bf11c479a413d90de04fa002c0051efe135c7d083c30d060c1c7b581df101220042e6880f0b9e1dec09e852f1f161f742b687ad1b5a155c6d4413d800a3dfc09e81df047208ac0d38543079a3d42239c6670ada1292002c3c309ae3e84309845b060e3dac3338457027a077c11c85d10456173c97285291dc639b437b811b066614847c581a725360f344a689531ea249fc2f4886d08e600140a143cd8ba2174ca8443c3879a0f0c71e44c5908e2392238c75f09163d421e6c3cd09ae3cd401d83071ed613147c5809508ae077c2e885cf09b23dfc23092e50a563b8c736811b03ae04fc433883d0ebe11c47a844d989ae3cd44e381de89af04f40ef82390ba208ac2e985270a663dfc0d385432a123d42262cafd0a5a3cd21e6cf9b079a13447c543cd9f420c1c7b580951f36135c1e684c51cda075c05c88571122255a262c4d7079a162c7d084cd098a14d226bc03b099a3cd21e6cfa1027a17442e783cd099a3cd430c92c111ca24fc26b8f7f08c24b94771815d02ae1bdc16783311e321c843d1843489af162c2838534879b162c05583071ed6174411582330b9e39b410281d709ae3cd422d861b059e0cfc78c8f89028e3dfc43692e512a63b8c37b93050e420f241e644d783ae257c9508ee311d234744378f7f023a04fa264c0ed05ed13162e885cf08c24b9477185291e6a00ec30c83311cd10c1e2e885cf0ba62eac76184d71efe0c1c7368529025614942958f350a3e3e2c7d085fd0c3212d404f8e3d00764b04471893709b212fe1668e2288ef17f428f4307899238f42e885cf08be135c7bf92e51dc6174c1838f9b0ce6130426284b51e6a3e2c011895f0a3e1c147d04307899238f401b8bab1d86024c2e885cf08be135c7bf92e51dc6046c16683071e6a12fc7c581d701722154435813e860f132471e80370ba2173c22f84d71efe4b94771811b0ba6114c18384b50046147c3828fa1265a0ccc76288e8860f18542298bab1d8619a42648e3d006e024c2e885cf08be135c7bf92e51dc6046c0ef85f50bfa147c00e932d107e4c0447088e91ea220f4437847702860c1c2f444c98ba2173c22f84d71efe4b94771811b09923e6c2618f350c2a00fc96088e910de0cbc0a144d789ae12f471e44d7827a135c73684bb16163c647cd82d3101220040ae815717ca14c47c587e30f62076c5ef4be59e323e6c40488011f421f7c19e87af19492c2e09e84d71cda055c5d58b0b1d852eae2e785d3172f029c33f84b4961712ec7cd850908b219a41698617265a20fc47488e30792224c49b92c70d1a0c943d1842e8a171c1c19044d789ae136625d8f9a89af135c26c8509896e3cd226cc037023a1164a9d932c89af075c25c8f8a88eb006c064413d827a077c2e885d31616116c297852d0a42136426b84bf1cda3e8423a8f7f1c7a3e6c7b5850908b2142c2a18037012a199c3098f510902120c316805126b92c2e0ef8555161514262e885cf0a121bdc7bf92e51dc52c2e585880f10021dec0ef85cd0ab62eba585cf35027a2bf60ef85231efe271e2a18f510ebf17442e984990906018c6fd40d78b9a174c3af40d381a6035c41e475f972a155c5cb44758b9a173c5d281df1002203c3bd8be4878713547cd413d827a0f0c2e68bb10aaa077a09ecf8b138e04f47c585cd0b9e0f0c5ce875f045608cc23a8f19040e10641a98b0a88eb04f47c585cd0b9e0f0c5ce875f06a21b1423a8afd1f362eac0fd8e6d05920cbc76183d71dc52eae1698e3c95fb0f0c09e862515fa38f41638ec316cf19d45b1c6e50d3d2d7ea0187b495fb3e2c2e685cf07862e743af813d06a21b140fd8e6d065e3b8c68e84db0a6d11d61a8842c827b3e2c2e685cf07862e747d0813d1cda2bf43628b5f03f638f41988ee308ea0b1c76183d7085911d67c58475138f17344e3858d16a9271e2e78b5288eb) (ReplayFast.packedGroup 6 0x244558cdb058535066d5858f1b61336e6a08bab16ce001466d84b90cd22eac5b380390c2217342e98de90d121a3435f87a31b9e388c77f829f04da224442b95311d0137a649a893d24fa224c77092c707920c942154cdb901220042e685cf09721f8c78a8dcf19c2163c66d4dcf8b9a173c2c8949919a935063348bab16ce00143088809100208cc1fa83f1096e12e43f18dcf03b63504797868d0836102474c4dcf807254345e78bdf10ae100c44892c69a8324d449e927d11263b8420092c6858700245d588ab1c962eac00284b71d8e2d9c01c86111d660b0c01c861105220a7c75780390c220a4473682971b9e549473b4b6785a60b1c76348ab89760022307c12902cd0f2e960943d017100260048d411bd237ec3078b670a5e0f2c3338039000a182c2928e011cda22ac24b8de09c03115c444889111ce4b047958f3d16161bd42f448ab80e20f2c01c80050c160a4414f82971156193ca754b67801214c46a048ab9bc23bcca928e888c1f00e41e58531000a3ddc4558f0f0c1e14bc5b348ab8a4a3d7c37a860b0f5e4b5c19e88aa8c1f14947af80050c16183c400880f069e06843bd83c68c1f3ddc37a80051df20a7c3b2833919ee09b21e5c039000a0f2c700860f11d2224c736c61125990f2e7b883cb11c2183a730c61104d9183e002852f1e72183c96043cb808a0f2c04a84570a4a3e147368e5d003a018441e81231dce39840d085bd02cd398611c880f070a497c7304e6d80a2397602292b0908b011454c43cb812a115c2928f85000a0c941e583451dce00e442a8123111220f402888452a463802422c5d10ba601540298f5726fa3a921e5c3250a4a3e140028239101e3c147368355069a3c6c1c18ee70c2200e442a81230dfe3974444883d079622b40288ec7061a0d8c4228ea49cdb3c1419285251f0a00147d2860d0dea1d9467b88549bf737a40048d4105a637ec1678f1a9bf7149401c81ff0a6214bc7c28fa50dea0fd40028f390c220b1c76392c111d22394449893f1cda0d3c6fd4e6d9f4a3984711842b0f460f5c39083311dcd398678280051002203c7d2877d0eca38f619c89469c470d3c21a4dfb8472203c1928961053e0a5c1508eaf1dda39fc6ec834900c20b941c182889bd313440044dc78cea0b025b3cb671e4d35066a08db9892200126a0c0091a82132c72a4d419a8200126dbc0af1991002600480d69a83396c605c3cd09363712434c5d10ba618c43178e4926fa396a06bc005093a12446e283cd1cb50026004886901ae302c6a080051002203c3bd8da18a5236842b6849d092236d66f883cd1e8d36862e685d10b9e369c6c9c5551b293506434800901ae302c29480050ec617342e885cf1f0e15b42b0855b1b21331e3b187691e0d302e002849d09222f966f683cd1e852f5e2e885d30c6218bc749937d1e852d9e24d8dec961717442e986310c5e3a249be8f22908b0b9414444d988ae170c091884481af21a400480051002174440785d30ef62bf47938f3d0ec62c2c06b84d90ada3cac248895f1e4617dc24044d99d1208e42e685d1101e173c6ca8da7156a14d42ac92e517523b441c381a11a820d8c77940d79e7a1d8c30684570ba2173c2e9937d1e4618bc5b3856d1e561184972895f1da2035c37785e9129a13625b3c2390b9a174440785cf1b2a369c55a85350ab24b944af8ba90bee06841c193529617001424e8de095fb125c00249c780c20222250c5d10ba63aac9be8f5a81af17342e885d3094236346c0858f0ab2302c0ab80d692bf17442e7952092af04a4190489d82221412434c005093a12446fa83cd1e95178e2e885d30c6218bc284ce9b26fa3d2a08fc6750d3d00260558005045608cc0048e671cc2081404a811f1ce2178c434889d0a4e3954307803b2582238447488590172076c2848e50913b399c055822b04660814731856d0b9a173c5eb8cd503b6526472887d719b521a604a832510d22404308803910aa224442b88e701724b040ed8e551ca2149c1a58e630b863932434c32511122156308803904e1178e0048e671cc202ac1158233040a047c73885e3059e39422f1c6250fae0b1c5b38e4a8b8715b471c45098fae240493f84330a12398c2b68df31c7219b472683d71c95142629384971ca9047e04a80050c16199c08f8e630a4e395401d92c111c223a4471927f10b224dc2f1411f8cce00142b68df311f223d493f889d120a24d471c8e4d0a12392c169860b25121e8c3d88e5107ae047a284c0050c160b34770928907921e8c3d88e51023f0d2c21740098a66142400285330a56002442a8093023e3dec7b28f2f08b219b4307803b25822384474927d120221a44598edf02461bfc288800f0bd2150c028862d26023d2a08fc0050a6614ac0048855012608cc4048801101e047c7af8f270c1e00ec96088e111d2240444989570bce257c76b8707069a22cc1f893210f064aa41c482970b85257e2958f5f08b217442e981230a22003c2a1805109063d0a4abc90124fa1164049886911663b5c09186ff0a22003c2f4854300a218b49808f42823f19b408f8f2b0ada37cc47c88f5113a241471c8ed110d222ca08fc66d0126183c01d92c111c223a493e885910d20b1c08f80b90fae0d54a7648b38e0e04a41a6832090d30f24163933890ab125c75940098a6602ac00484de8bc7))) (q (ReplayFast.packedGroup 6 0xa4266dc03d19b50c1e31283068f0b11043c2543d80764b02a1cc615251133c621f8cf0a78716ec9e1540b883a502a9b6c24d26d924c61668930a85b10449e74e6d806a39b2745c0411d15500620494b4a7fb16aca3d52ed84824bb29d1c5a9274525ee3ce897aa65b114c99648df905a237a74fc8691d3d4ece2168435271f06fc1f94e698c3a39a2498c09312614e263ac945aa70318d431b8816a50318ec940535d8b4e4d729b3c74506d54d7628a9355838216129a9c251271d4ce60358482a64b08b41128204a64318f4242530580ce08ea980c3b705154b969728331065e441a972d0d7067e46b2427c84f23760cfc86d484f86620cbc888407d852a213c03e52cda6a20a3c0ba9388a55308cc11889b98e160c824dbc9b71372181a94ac9151205493e1fb83fb17d13e8618283409f371a8c06788db11b2218c47e8945280203da359c6b30c0d3e2e121882d27653e26416924e9f031a1440e86ca89cf033c35184e69eff1afc2824e69808239a27b8c09d05813dae3ff88070fb93d46417877a9e93095c5bb94b70b9e512a79ac795062210941f7822d06fd3c6e39a87809e1f06d47874f198486078278ac24d295d3c3e12181e29dff23749944ee39eee2eac7644edb899a3e42705c11d1c153b0e2a194fc9d330d1c18f4e93823a046c76c47f58ae61fd44264e918ba2173c73bc7050a3d3836383873e9b9700f494a826e9b5707ec9ad4da18dfe2d9a69cc2c712b933a63128675060d336e19b826e9617010c5854bd78bd2199466d4b0b80c234e256ac56d1f0237ca434c491005d1fe60118015019112862c88c0e861b109c3f0426b86de0efa017ceff02220f34747806104d617d42e685cf0ba6141435f86e5010e3d5c009802f0086011c25a8e0d1e4654d47a143078fae1a7a135c30d0ff2368472b83071d1e19241358ad50672035c2508533092e3c8a135c30d0ff2368472b829f0c2234747488459060e10dc400880f0c922f5c75a8ce91e4621a470684c31e8619b458580d70a6612843be87650dea251c2f4834911123c34162826a90d30c343fc8da11cae0a7c3088d1d1d221924004803910d133a618687f91b42395c14f8611142d2f5e18687f91b42395c14f8611060e3a3c030825d0c922c2c00480d71c1a0114094809d005a116c7918a178082285a585c30d0ff234747488da11cae00f414f861110d309bc448886d07070474a7c430d860e3a3c0308239101e0c0c1868383051d178e45685e9061e1994a63430d860e3a3c9a993f10bc6184419782d91d1e01841728eb5061a2474706430d807a0b1c0498271111249f445682af0bce0c322f1ce8f0c92002406b8d411c1910de324862d0c6218bc24e8dcb060e3a3c21b800901ae38342f187f910d2350472b45e38c9218b4318862f093a372c183843701ae368472b85e3094214cc74c44378c6218bc24e8dcb086e18b47478ad5865e0cdc3fc8bd71cad22be28f853a90d30c9c21b47f98ba2174c74945e3867210da186c36106de3b4c08d830c8bbb33a413744379d3222bc317863110d212843b18e77101e1924400877b086e035c0ae852f0bc510de457862f0c6221a425087631cee203c32488010ef610dc31681390bba2c2c29085e38b9e2ea42e68baf0bc61fe456a4b0b847208ac0d383b5079a4d4c74745dd915e18bc318886909421d8c2ee85e50e3e254c4368e91023a3b12457c4370c5e18c43168b0b031a22bc6e58da1879a3a3c5ebc0611db52c2e318862f101e192440088690ef612843b1800901ae383424b8b0b0a5e130c2f18da117ad22be317863110d212843b185dd0bca1c7c4a688ad0c5a06346e583cd1d1e3b4c9a9811b2a2121a6317863110d23a442938e9890d310dc31786310bba179431686491d3221a47718dab030e37ec4a3811d007a06346e583cd1d1e4d4c1b0836f1da60c3476188af10da05140e78f018e5e10d2771ce991dc618c43178eff893a372a771c4370c5e18c42f2862d0c920f34747935300c23b6c1b08ed302460c34457886d1b563b1601e814290d33a6421b862f0c6217742f2862d06a60d1c1a88869007a0474761814310ce21ac456888f04de0a846e583cd1d1e3b4ca8893529d8700f40c3818d1b960f340238e8f1e1a01847a48083020a38325d0c9370d0d10de318862f1d863a4472b864917420a7c06b80091c1a17742f284971616130c5eb8533094210dc4a689551202224c13780030a2615b429785e29d8719245d080d70a523a6624b8b0a9d273b4c9be8e7a974308e41158139035218bc3188e57031e203c32488010f061da42e68baf0ba22e82748c5d10ba63a5c9be8f46886f17742f284369b9717442e98de726fa372a73bc7151002203c324877b2a05395e2e885d31dee4df473f4e0d8ba2174c7064e4b8dca0bea700c09d057d244633a89109bf717342e88de99bd2547c5b44de98aae15945b24dcf8a8636526d5c53301ad35060d0810526cd336e2e785d3013e12d2611c6670bd12d9e3058e5691573dc42b68f848587350461140098012001445582c316cd302e011816696cf2edc2488f5685870b0c004800516ce12dc72a4b679816123472d42c3858619a40048bab11562d9c01c80050c22336c0e78daa99b70b0c3348009175622ac5b38039000a184466d8dabaa1a216442b893d11221a24327829099b7) (q (ReplayFast.packedGroup 6 0x44e2b23c6352c4f187c32e407d80a601f2aedc3fb2c4d53b6a768c32927720a449d5529aa52576ab22c3c50686563ab1fd63f2c871584b20c563168d58fe5a18567190d58f63988f50ac770bb417c511785420a5488b563985923eaab1bc2c920b958d616391809f2f3e5c7de5633a4e206b29ecc2d327b158c630b826e835f18540d75629ac522ffab17c2c91fb958b61649150ac57201c3ff95c78e76571aaf7d415169d5666acc95eea77b20ac9de93ceac5335242028cbeac4f06cc68255fb85a647d2af7d5fb2bdd428e16990a0996b428c163916897eb32d45ed83f917e9296632586cc902b296440a5577836a163c78c444f9056113a52cd577075e2962ac3c429100e1ffcac356259a860e545d65623891e42bab10c16306bd572eae58bf307f22f62363c82b0d8d587e398877e96b3158c5ac561d90561b1c9dc93cc996b10441fd8cb4ab9710441fd8cb29d030b1c740534ba6de572c9a5561b90561b2ab0cc56129395666afd824704822cb23dcc78b03661ee25f5c789036a16442b947b9ab321ee2466d467119a2faa40ac81513892fdeb0c83fd082a2fdab0ccc2507f63582adbd5a52b6d585e18f860324e158561168235015249c27cecf9d26cd584e9b38217842e0f4ab08c1630415583e0b195bc9f3b3e7445c55d3aba62faab06c2250bb5582e2008403180954fe413953eaacb0964ab25609a1be0cbc8c140f181e2175aabac05b2ae9581e0218084915f168c4575605825614d2ad4d2d9116614daabbca59072e26b2a9fc81b1aed46d601c95a8902b2a541ca8a6490272054409880d070e08eca9f8815102604b4abb510ba2160cbc8da5603904e112ab00c707063d57fe06f806eabfb14642a755fb849e090c1248b24abf357e424b849d201557e68fe8499202957de20d8d78abeb4e24a4555f38c7a1202a50c25b0bb5522ea4594a0ab4f56bcad355f187ee10342078bf8abdf2e2411e8bfeabdb51441828d48abd757a4af58abcabd31584af44c138aaa304aaf5c555155557a62ad8aa8abcf10342078c24a45b48dc247922cabcb026c04c823aabc704c41ec831aabc3019c24255df8cf20afaaeec30528a1576e643855518f15766051823a9b3f15842aa8d9e829749c40a5802cabaf118422d8534abab168c2c055d3a4d6533a43fc7890b2206d443f55d18cf20af252cc9b3073a2962ae7c6350cb94cf600f8484834b0904206844a8297052c0d2487f83c221fc99e55cd8742251aac3c73b2b0d2f3e5e78bcb07f6325a5e7c40d07ee2f3aae4c7292b91572e0e382beab93201c3ff869b2b8f16ec3ee45178a2e153aae2c22d0d1d570e0248166ab8319bc34f55bf818a56f62de820aa88b097413083808d6f500420481b328891ace35b86b2ab772f6c20a8ce4ab73235c45a8340ab6f56bc30355b588362f42ad9c5172b63153c2a58181090956be230845d0a9556b613084610e22181a4d1c9a11346181a512ca23144a181aad5c17707724d22668d5ab19be155466855ab8ac2156c66655a98c2e09b261ac64b0ca230d2ad3d2750aa1569628b932eab47070410255a18b52161aacfc17928dd567605082beab371e240da87b72b3321fc0f05597823a372aacac41517b155763ff880d2ab9564e1eb82bcab230c44959558f83060e1a9b8d3710bad56362ac8c789fe70cc47f9558b84461612ac4c5630ace36baac3c5bf0fc1561618894e8ab070c44a749581845a0e1aabfc16b26cd4dd64169374aafb16c42ed557b80824b020c2c125030955e639e84670c5555de098823aaaeb18cc23c557383060e12ab8cfab20e6125483b556f808209ba6fbcdf7111155b68c09171091a45daab5d0bd215612348585569806a00e47de55678862405aab2c5af0bb5558e821922f091e48ea93bc4270fc503c693b80f0a94b18cca525533aa6654c2ab0c1312a7d557e120841512cd5576399877a921f243c46a555b8b7a4f5aaacc4b70996161a740c0392aaa3a02aabc03900025556a83826ca88f06d4a239464aaa7554c816848b2045554e24c84932449554609d81949f1b3e347e6832f1fed553e95584aa83cf0f5c1ad41e583ca083c0f3554d807a09b2a2dc33f1cd14e562c99467272a516aaa5c5bd09bd5526034828e98a72d14634839518a53c7e1a58f1eaa57026ca9555478b521f72aa2c1cb07e5550e036828caa831cb421a5025a05e41142469024aa7f0f641904879916a21e2a9ec5a30a2a14d2a9dc0130036022223ac01108e95446a888cad0716330aa9cc3a1185954de5aa855716a154d61eb8f70aa6715942af8cccaa632d6466f855919a154ae0f780c8aa474ae4232530b80264c2aa8fc3dd058154461c883a3194d540e094831ea9fb04940b354f9892a126c91240bb825e147a05bc15d06bd000605d8001016d53de0318f7ca9db158c59a4cb9a9da103c1fb8cb8a9db32bc2018cc4985730b461c83fd185537f66fe8144a9bb0dc4a68c12d063d531e636840718ad52de0318484a96b32342098c68a9331bdc08d830ea92731b420e8bbea91f051400580b8a50f046c943548d80360afa03ec03500f93d9e01c8f669d8300e476053db88ae4f6a275c67709d5521e01f92c0a8f71634a464ced807a33b2a2dc81d29254bf611292fca7ff092c9ff52afa9ba4aba954c13125513c3e2c78f0ea8970414a3842918072) (ReplayFast.packedGroup 6 0x231ca0083d307a206dc1648651007a09b4448886d0ace04fa108c7190f16206c18283912c261d144ac876b11623e8409c82170422259c19283610eba22ec1b4839d26ce0a5c0b4856118ce0efc59d972584b206a2108c391060a0842b09c8b71186584ab91c74d0a955c8639987270c0d5c7e22286b9102d3eb67d683311f7d5c761aa835103515c6e1a592b2ae3318e4240570f83925c3ab8bc251034d580e28a85829b6f36dc58354038f6e500cb01571583961e7c1f7571392de237493457118c720b7ab12d6251ae55c3e0e2802c8a3b1e5c28e86070962160228ec51d0ea256c2aeac4b12ba91abe35795cea8335064225570d9946112aa03c1cb280d1e5e3cb879b0c0d5c2eb0b865aae131864a1e570791260a42b82c6370ea2181ab81c2e52a855c060eb88f52dff245c2cb490b9126242a36ac6d5102d12b62e585c7012e19b425656fd8b9217146aa8ccd080e3672b73d6f52dce040ab7dc8352d8950ae14f942aade3172c2e396f0adf3149471756f785b20bea286c6f50b8e172428652958b8e172437a8103252a1432081c5c70b8a5bda04dc09b2bca4a8c0819606a743171c2e486f527421192b7bc7ad0b294e869d0850cadeb172c2e3866709495bce14f8cdaade3025425356ef83ae5bac94a8596addb075c2cb56eb8b8e172408e850eadd3129cb73d27f122504ae095802cadcb01fc9a456e38cce12aa9bac24f26e945be221874f102d19160368644a2d7195c32a86069fc345ac8b784951fc119163228484a6134c241384acd80f601e456656e18eaa1542972cf8d09264b92a35c3df28d55b7e2fa85ed0cbd5b76385831ca9c3186ca7056db9fe2122c7f747098e1a1c2440b45538ea2205c3868552adb318ec147526ba4d60f52381c7030e02205ab6bc23f083a02bc0f156d58f2a0fcab69c24b082649a298dc23f26354f9612593e4ada305440b0937aa74f03649d356cf90ee235422356cd8e961d2430356cb8cea3dc29e3c24b278d5b261dd8660ad8f0ee49f956c58e9a1deab61c58b1f114a4679892911dc901d61258075278f4f1c07b56c1905e1f72b5fc7251ea15af63a68550ad77057c063820aad731204af996b78c82205ab5ad3810cb15ace9958204ad6320dc2ed56af8c963122b56c25d05e5509ea138386ad5713f4b54c4ff060139de29f8e770a6d5a9e033848294b3092c934482390462962b52d3c701e94cf62fd933cad471a8cb3356a182ae081ab0bc5eb0bea1a7a719c26102e605dcb0b4c97992e38cc652569f80c6021ab4ec23f083a02bca23569b881e2084a9694829f3b19c434f42118422083c7ce421791ae234c45d88c3042e0daab4cc73b0fc95a5e3978f50a79b195c32a878e914b05dc1e348a187f20a9c41586a5114a0b8410982191141229645292f7118a234c1ea820f27994fe64348004828f20ac9fc844882830474a7f4003828e000c0a056958c721972567c829159d5a4e08e811b23412ef61fe8bbcad230eac1c98b7498af2efc636840918ad5a3e6bb85911add5a366d28db10b223072b45cc890b222f12abfc64f0d9106be34181aeaa7f2094a9f45178ea2145a1cec39d2afd55f612c957ca81b1aa4a0642918c2e0a42ad2c7512b4955ce3ac9572aa871914aa153fd8f364ff268cc4271a314d5e2e393569a4b111469256478d761abc17c532189da4c82a9bc6d12c8d54ce3ed87d506bd54c6a9895332a6d5a26a0892c6a2630a5c8985687a2560a5c8f74cb5a0de32d2b42c6350c461972b41c607134628942ac8a1ca0e30b4c1649070a0df0b448375635ac6a42f2837c2d3059241bab40d13b052e4872b3fc0a307c604c40e6567d990e31d42af8b428d7b18d435e567ba1420b1c8b3487390e6111a31fc0610c7d59e6116858496e704445b95677922a238ab3ac0a50afa0732b39c2c5059e41c2b38d21f052e44f25b9c6db16e559be1d68baeacbf561ca504c59836a06cc62c4fd79fae0a8414a91428d8f1b1c22753698cda4da44ae53af90524ebc365558dab1a2d1c2ab8b3eab1b1594ac6562bacbe113a714c82b048e38a44a55587ab0e58da5b9cb732c5559b603d8b8aacd70b3c83c563d82ba06aab1dcc2d186e0e5c6145639ac720a741498fdaac73401c14a912ea2bb425c163915cab0f0b4cac3563785a658e2ac3c2952c6d5286a509147052a410aa50c2a1052e3f6a5b9cb732b0e2034b23963d0ffe1f6ca50963b2cd2095c9798fd12a5159a67e8963eab0f1ffcac385b12941561e40696472c7a561cb34966b2c534d342b095cbab9658a2b35d66b100e2034b1d9583078a0be4174936f07e20d149955669acd659a4b23963b2c9159ae266966aacd31334b23966b2bf259a42b08c37178e1044635566b8fb61f5cb2746c7a7721b1ab34cc67178a10446194b73900e1ffc5b95667acbe4f32b32c24f04862efa5b9c4d116e5598e7da848d1f75598624d848f2479597e9dc961a9c8f025c723565d97ea33027d5c2c51f553f5e7eb82972079596e14a9066acb3595c1638fceacaf3ea414b8fbaacab0eb41cd8ca6aca70d7c1b7835c9fb318449264fd1a25a3f4414f82931fb13f467e89004a25b0a7415082952259594630886170c3a48ba31fc63f0519593e1a7853e9fa30a5c7e8564d8dee1c827e7cfe7052e3f3ab25c6f50e415926b249015052e3f4ab24c2950542))))) (q (q (q (ReplayFast.packedGroup 6 0x11748cf90d7230e010430e9487263e0e0abacc45b08ba11848d0848b23515d5e17a8086aeab08cc40b4e7d8082187473e85c2aea707fc0b3575182225d3e3728300aadf1874ab7574d86aa10d2ba5c10506015a763a78380acb73b94b0fd27f11c250f2af8c15d0a7555ae0df83ea910b185c333888504e1304630e8c10aa2757c4a895475a53e1602a32c6bf09c21412987c0350c2e3444136519d83f60322869c53109bd40e640287fb0efd3eae417961e9e2b15b413449b3936613fc01382fd09fa26ca54ac24d28ea175a546c1791529286641b85af2aca2a023d9c7b3143227ba013c02709fe26ce4d98a8c9537434c8ce4a9588ba11842a64a918542596a543c685299d2a0ea508fd70f62592247fc6030be2116c230853711fe14d250cca1915812a06015845b0032118429b85350e6a059a525c7fb0b0128662c78ab693f33eac7d849db8ab2267a4c4c45f08c23d323d9c7b30b22164c55947b393ce16344f144e582f21532078c74d2b5d009e27284fd151a117c22d8a8313121ecc26f8027003203240788a9b08b611842b08a950e5e1f940fd853c81e3515454380ab2e922a0412680cf103e16344fc80f08f67093422d84610d061a6c50c8a9b103e3c5449089511522276ca2a8a870b1a1e24a3287b308321c5452581630a792a462c98a909e2b519ca57974a9507262427284fd151a162c54186830d36286454d8a910b7a276a548c24d103e175c490887708be118420e96d72d3a4e5c0d88a870f0e1622541c5bd152127e603c89f8936711842b085630aaa2a544d996c715052a464ed898909ca009c00c8a19019202bc50c89890042116c00c845d0dd627e4043956b00f258dc172965691ff058c39f486584b25ac2272c9f92e922a04548898909ca2a6c4328f152d562a32432c0791311139622f846109ca5d3454344e5ae9e262403c84e48b6b20ccabe44e595225d2454086a3019e4c3c54688330b6a139447f886501ee08fc96f89da8b6b2a442f885f908c216d432e864f207a15b481c574f80420064043530f849a20a407b886110c6248c4a4930f0d9a162c3268a952baf1cbcaeb574d8f2616a42c057498d765d2278ac0cf049a03dc4308923261e3c54a33858b2e972a1ca2a89daae93117422f80e909dd5d1e1168225040d51560e09454a443125491047e781d21f9aba2c25102aa081aba1c58d1f111a3e28592d902621a3a696c3b91a59079e0f3835eae830944a4055f1882a4a4aa89d2932be2544aad1c2512b455cfe1db9590ae7b311c2b18b368f9f158c5a547c58f9e1f1440b573b8ace15845b45739870a0b7e320875905bd5cde121858f26e15cd61fe94cea72f164c1219396ae67029425a57318c821d3416f4c4f87420e3c62746718cde19c440b572f8752310ab96c74f297d3a762f68e9cae5705f4b5655fd8e9a57f2b94c80d0ffe1e0a392c7250e5a181ab3ec44501c6029411d558dab1a59f2b93c1fb2b8506263a78386822f062408b8ec4ad8f05e4b56c74d0a9d33e6121858f0bad0e6e1cd8cf8ac9705dcaa44acbac962b7c03d8acaac9701e403b8b34ab1f1d64ac745b18b6220cc2ed561389d24ce2b05c2d9126157662748644aa33195cb6654d5814e19fc15f548d852a0a42a24c6eb0cc1511e00d80132561434e198833d067e434a8ced447065e0cec8ce5447a1fa0cb486e542f8e9e5b1a9e2c591288d4a4ea8295f12c162fba8b8c8e7287942ae2fb85ef0cbd41e62e8942ea0e31c2c191451b8dea0474a8c41c5838a146c2c14f5387b20c8a109c61b1ea504ae30e943c81f3011409540f381e6084c07c4f95845208dc0d34f91904206d42c88d049ef7033ca6a4f658496139e067944909cd1fbe1fd93cf03664f121e9c7ef07a5100e14582890bea52320dbc403036d3d2e15d80a12bb13cbe3a78782830b061411d4edf858a41e276dc61d0c224752058c03904e2541c0584ebf8bea17b432c4e9b84be5ab2733d3892a8655ca38cc3a3081e1c641a04e37a0e245c416390aa9bef11146fac2f90a020bda5b6c4e929ed227630b8d110521214e1ca8b569093110422183450635210e334868c8a1350c4a8643d18ba2174cb8c405580aa3d2c2678f2e873b257c29a4055873a0f4437585d300aa37d42e6889c873b0e747978509096e3d92284c39d1e5e142430b8eda8a1338dc1ce8f2f0072399c1368891111a215c49b80950b9a174c05a80ed099a14149498f90873b38dc01c8e670c3a2db202ac0551eca3b7c25b8f2e80ab14247ca861b1c6e01541e882951d3618ec1ce8edf1e5d0e7631188f680ab025422b80550072399c2e685d304da2224448883d10ae0e7400480b501da584a284c84300ab17442e9805300aa1422421ce3710923d945d58ebf01263b7c79785271ef6116442148499c6e115c04a8edf1e5e210e421839d1bed210e01c8e670b9a174c42488431122214c73680b501da584c00252f18c761bac97856138dd61412733ce671e5e3d2e76f8df5079a122c7a54edf8ba2174c24d848f000a5c647a54e67899e38dc1698eda9bef14cc73349598bee19722eec61b0bba592a458c09d03f60434a2045138c3e1b7c34f439d823a046c1ce43d1800a0a5c434439d9dbe34747bd43698dea144a108cdf704d906de1c883050e8a1e2c40d87192c2622c44ac89631f421dac3da860b0422) (ReplayFast.packedGroup 6 0x57443f890c81a72abc3c487150f6e25b44928cf88113107450f40218b5e06942c5845f08c200840448aa9154e090ca0385a514de2abc3c59401103e102435b88c30272258c9af87150f6d022601085550b462aca010c1a50042162c069834115522a7c4d9808909e62aec1209749147a10fc0da882b24d2151406684f513290d060d2858b136615541a094148a8b171c22e846111b6234c11085470a8a480a2ebc76114b1034e0d280210b1616ec06989b30e322abc20a882d048606d49b885d7027224849af89510e2a42da38cc559282a10542068ac51392294c228c73502ba0eec1af40d3836a114422d845d15522b043c489b30872090420a87190fea21f4468935703c2078c2b984e3006e04748fd80d3102b238409547f591b64bb2044c6030be217fc2fc80888e33117422f84612402150c90643418822287a0d2c45d08be118475395af0a9a03c45468741100a20340b4822d046a16242778815034a0dac45e88b711a60d044e28ab515461c644f5823d036a33c452180272abe16ec562471981e21174230854d08be56bc11688050b122ad454689c50e8205a40d2836b117a249438c85b715791c6612485bf295e2b121a0c45d08c23a9c0788a8d102a1c642b283410b7a267a1a0ca8d0aca1174230854d046a117cad7880d09de26d411688050b1226ec3a08169034a0dac45b88d3117a090c0da8cf10682269a38cc5af2b5e1d0422e84611d4e03c4546854d102a05a40d2836b116e234c45e823508be2034277822d100a16244df8ab3153e16f44f3823d036a0d046788a3c8683384c01341a588ba118454680f11d4e26b453285650b5e298a044c4111449008622d846100420c9404480f1151a3fbc0d287d90a75069630185f108b6118439f853a8113008419286030be206943ae808926be1f6439f4089834a07fc1a089df0aae02221a0c02106820692225d15f058e42621a0c325003207fc015816702720fd42c589b30746209c120844b11ae236c45a887d0e3221e44b785571172434455b41a580420c941fa858b0056006422f84610fea0e241a0813903fe059c4d98969077227ac0d288db10fa4ddc43c8a7b280e2ad20d2c8df2abe069455e8ac5103255f24b4c325003207fc0158167136604e41c483f50b1625a44ef82412d9e25be22f846126ee21e45379407154d25a64d983f50b16117c230896928a22754120844711b621f49bb887914aa501c52f496993660fd42c588bd116e21f446988df117225a443c89ef1042112245cc3f50b161f4cabe85a513ce2acc43cc241036a07821a0c7f50712008419286030be24d7c38a87d90e7e21e41a088b912d30fd44d990d1154e2adc52f9451116e234c46f955f156616cc4f148b980421fd49af87150fb20c9430185f10e7e21e41a0838907ea26cc5348969155e22e4a2849698b1654bc85b896912de22ec46e94512abe2aa42d989de94d3162c534952f216e298c4b785b311ba557c4ea48b98b1622e445b895111a6237c85b8ac10b6627bc1208446a16f1e2441087b686830e2419283f50b164de44d990d121020d042d990d9216e27242ac8ac0a1b326ec2ac8ab2a1a3117c23094070b4e10ba85bc58b0ad654bc3c483412d3616cc4df4879864a4d7c30185f10fb21cfc38a838907ea162c015845f08c20c7c19083b9280e26cc2de8341a16e27bc4e48ab7027606d41a0887928d142de85b878913c626ec09d95b92abd42de410969b0f6e267c4b788dd2abd420630185f10bfe17e44db8aa7155e1e24b4d47f580420c94301802b0b7a1fd418f908115565cb421a5081864a42043ec8434a103180c192802b06420f5c1e4845b08be118484090d10a86490485b917d210648aa868c45b08ba117c91a90b3244e45e4841c09500721874163866d21064b02840c45b08ba117c840861b0672476c8469153239a0254a1e82c70cda420e98688e0a103150c19c845b08c2122c8e847f58042117423087f5210214c486883392105434622e84612366150c8d647f580422aac2ff85f90fea17c430189b726f2296c22d845d13660e2c8c2848b230d420622e846121020cdc841d1870a8646223fac021064a180c2f881871fde4d7c38a87d90e7e15743fa508188ba118486c854321ad3fbe01580192ea51fd601083250b16180c015845f08c21fd418f83212e5a501c5578aa70f125a6c4d947f580421fd4760c5bd13bd1fd60c38325005600640e7813b02ce43441d289fe8fb71f6c28945d98aca16bc55440219d8217640ff87f5121a0d2401040898b5e279a010c15d0042116c00c80890916124c54c8fee811311740ae802108b600648cf849901123fc2486c02b0032059c5468a4c8feb180c015801921020d24307831f0ab615544a38a4f07721d3ca5e4547921a17242a185470fe94206840845d08c2156c24591a9210646b430e86f5270e50f2840c45b08ba11848d08543233d3b062ec935e9a5b02bc68245d98c0600ac2f887d90a62468c39f8ec1063e03c452685550aba293c4d485d91a593b068408ec0a3470d441a58ec0a103180c2f8845b08c20d4439f80f10eee293484085432342125c8d850818eee116c22e919f092e46aa760c5ff08b61184bac931f0a86521c84090d5230a00e4b498383031e219c4358ec11202223c8d285110bc25bcc28991a2a90f5d64245931f88b6)) (q (ReplayFast.packedGroup 6 0x13c451f8a350d0a5a8a4e4ca33049e5aac51d49bf948a28e450689bf0d0a28fc51c8a3312d213f451d89c58b1a50524dfca33104202ac4b493c5139e0314a0d858d147613f417e49b784ba26dc8318297214126de12e825f058e445414b9166936726dc4d9868312d228cc3728a3f09ea13fc51a8a3b13771a8c1279666936f392c4d9c969141a28cc12f8cb5015626dc4d982fc936f25a412f8a0d021a32d24dac969146620847c88a390d6e28c4aed84ff0b2628ea4d9c98309fa28ec44f88db10c62bcc2798a3492d3283451983f90826102c5188a4512d228b24d6c0ab2bb526a613089a7a4360cc48cb499f946609741d083a307162694520942f145d26562c890b69313207434287b487a70f4c1b5496f903a2a1a4b6d13d052a406235bc1cb0d6d1ef627f8a3b106228fc3de89f292d3098412f842526dd1ef64178a410f7a13d451a492ba82a28ea486c6b505e523fe41393c68f7b193445c47bb8f7a1fa43dd48df87de0fac45ec67d1c0122e612786a30c0522de17282f88dc32dac3428b6e8da71b4c3708702916b0b7c9f94883901a1ffc3bd487f808e021a40dc8212a5a11223fac82d278d1ece2c98f888ec300643cc879d22d51c6621a83ea8d6f098412f879f07e5180e41593ac8bff3f4c89a848f226517e62fc900b092a47f22fcc48f091a40522f8cf9b089d151671485448bb3237422745b982220c022d9c495239915ce84a848d2119151e14b8fd48a373ff424690048947123c24d91de88c358bc803445fac6e3e5a22ec8070fc1116e24d9174869b20143f0420f841e49aa1a0c247089d0c1680f9029091a40f2078c3a50762251a015c22f2e89009e21194128043128c41e401988ba118401080192b5e15343fe82250bb603c200cc02108b6118400c83410a360d3443289e70a6a14dc01385470e2a04e45278ac1083600ac3d98ab3060a21f44b690b713650c1643c89b28057146c0108019069a21942a38ac10682279c0138a4f0836118422d8537027214d438a86030056117ca038a7506424de453183052802231c45a8fa1071a28121a6c019069a57aa28dc5550a35157e2c78243103e566a2a3c0212bad146e1a080190042116c22f846113be14d429b871502720574526834d1552090c28d872f155e164c40f841b2b362a9ca038a6f11661adc9bc830514b5146e1a089df00320d34554824308c2008422d853702ba293409c85350c0617c4555873f104a262455381b50b1e4dc420b8a1e869b1184010845b0a6e057429a86030be20964b5885b10e7d0d0600c802108b611840ab8536803300841a0851b155200642dc94b911fd006601083410a3626cc2ff85f90be2180c4db802b08b6006422f846113be14d429b8a8102ce2aac39d835306aa0d341d78aaf082a46fc8e09183238a39f48e1451b8042146c540855d0ab6271228dc0210a8e146c2dc88fe8a8f52ec2ae89be8683008422d84610baa14d438a85470ab20d04540872f0e6a51544e489a921b2163440f89b3049e103ca2b90b68a8f0084230845b0a6a1c5430185f10bfe17e44db856515562a04397873528aa2abc5268aa70b1a42044d9451b937e157c55e43418aae15644e2432b819e534a0f1c4151f210086269802082e3094410180d3845a06a2044c821278d009e22d846101110086069855503c616bc069854100420c0caf5855d137e4de42dd85bd0b46298c56089e7156605c40da80270b92162c30185f10bfe17e42798501153e265411f80cf110621dcb6b8a2483c716bc06980210a8e0cac01383410b921504181858b2bd657a42ae89bf26f216ec2de85a314c62b044f38ab30e8e20740da8789125624b443e88d112a215cc28d81e3048226ca28dc4151365078e40e92cb03c6078499880370666146a013c439087e009c51e45478b5e034c2aa8aba8a8b20ac36643418d461a9454f974914790cae2aa80d381a616bc078c0f10656158c2b38abc86572a3407889bf0ac227120d2c87711aa227a069c58b0c0617c42ff85f9034a0fd42dd8aaf06562aac40d85af155215944db80d313be07fc2d3935f154e1c543c489b313fe093c1d6940281a7168c554858b01a50cae1958aa90b662862195c021034a16ec1fa858b0c0617c42ff845b0bf211844d9832b0e6a151429d89df027205744b789b710ee23549da89fe865726cc1278aaf07ea0c0c2c5845b08c229348688aa706821c5419583330a7653640ff88db13be21f4abb4341954e2abc840952f26f20e2c52d41a593660d0455581a513be162c30185f10bfe17e42dd8aaf082a17644db85af0b462aa4069c0d3154d0d060d289df0042162c4d983410b762aba1a0c3030c0617c42ff85f9082a0d04526854714b64de44db813b2906328c4b745479042105422f8461060a0e2c537955f280e236c46a8aa710fa25443c4887906661eda1a0c41508b6118439a853b06b204e41c4896f1946557a0d2c58b0b7e16cc5578aa92bd6151452689b3081e5052010c1a500423b0401083410b7a16ec4f74341804216bc38c85470b7a279c1a0855713d51c662de89db13cd151e2c585bd13ce50544d9454582c61cd49af434188b611844d9840f13a2022639a95f0804300842ad8021034a162c30185f10bfe17e42d78aa90aca26dc2dd85a3155e2a9c04480d3955e090c41281cf08b61184069853b0272) (q (ReplayFast.packedGroup 6 0x2014ac0432ba22a0b2489d42f5854e28a20eec25d04be0a5488a418989e627ea0aac02b04be101c1538fde81eb23f4a06408385b24ada015d6ab00562a2404196ab03ba0cac0158a9d003e097400b818905ea1bac4c88a03019e092c0aa80ab01ea218404388d91fa20e24223415587ee5aac015825d03ba062417a8a0302aa007c12f8017010e561a1fbd6ab005609740ee818905ea280c37586e5003e005c04394a08313055404196ab03ba0cac0158a9d04c2097455c86a3060204440868a030312091c4de83f7028e0e24366c39326d629821fbc02b2d56280c12e825f2b0d0626b5581dd065600ac54e86a302aa020c12e825f2b0e599a0aad6ab0056288a041c02b2d5607741fa89a514e62a241fc8a228057077401580e11d36020c1fa89a502aa285453589b507fe2dcc524415582aa0fe4209840b14fa2dcc523415594260ff41fb8a2b16e6283a041c08303ba00ac0708e9b0d420bd40aa8a27142a20a444f88d9128a193c3664155810600ac0ee80e11d36043408882f502aa17cc300825d0bf6097c32e95872c921584a50830711062a4a0aac08303ba00ac0708e9b0d42097c086811105ea17cc300824f02aa2744b1b869f2cce2dcc1318a5082ab097412f81dd0056020c086811105ea17cc2fd865d133e0b1c88b408383ba00ac0708e9b100e1a8412f810d02220bd450389f113ee279c414824f13ea0fe444f966711b258dc4a2849d0d9901d612e825f133e59641659116805725fc0ee8261003e097412f801727362664416898f0056055404180750d620bcc375823503123f420aac1dd07ea269400f825d04be005c4ef89b30d620bccbab823526a500ae0ee897f1332263c9cd815513465b0c015407583ba0cac4cb8aa100ea2702015c1dd07ea26944d983f504ba097c35882f30056277a4d1c99903ba25fc1fa89a50c0a17cc30085fb0ac626bc1fc89a280eb033c03a49ab8e6a5bea0aac3f504c209741c483ab075a0e4c1ab815526d65a744e14155935605544ef4999a73607744bf83f5134a29ac5478a1513be26d41ff8a4904ba097c0ee86b105e6089c11785c116f1263e1fa89a513ea0fe44f8498d82f25af24bfc30112fe26342b189b0931b097412f81dd0d620bcc11a8227142a1b9437589f7004a005c4c694a1034e59248ce9586931b007c00b808693171cbc3c0497f8602227c46d8863049e0774195825d04be1ac437286eb05e6032c11a898b131a25fc07b898f267a5af42b08a08931f097412f81dd0d620bcc0658a0092ff097412f81dd0d620bcc065801f002e25fc4c08a01010e27424c6c25d04be077435882f3046a032c416832b0156534c99e96bd0ac226624c5c25d04be077435882f3019620b44c580ab29a615544c6498b83ba097412f86b105e6032c4fe86eb0dca227c46d8863049e0cac4c7898b143603dc038965e931f077412e825f0d620bcc06589fd046a089c11786eb0dca227c46d8863282a162c127801f002e2804975898f1302263465a89d10aae020c4cc94df27ae10aa4fec55513f92806038825d04be5284ac393e51301263e0ee8261131d279e35b89a513ce28041fa89cb0b1e50524c7c6b7134a263c1fa94150b1e16344be8d19133506261de8189078d2816b6a842a93ff033c9e349f38d4658aa4d6ca8f105a2b0c53b8a270be6180434f825f086227a465a8593135927be0b1820493d744bc14b91f493cf098412f938e93c7091c1d586028be3092c41585f08c97192c9de49df87ea26944ed8a1513b2101453549db93b627341fd8a1293b70fe420889d693a3097c22f49cf819e23fa4e4c735077926fe130825d04be08b41179426936b285454b840714d526ce5138a8f07f229da4d2c26104be0fac1f6822f100e3a6a4cfc25d13072a44b2b4969a0c20a547d7492b846a0bca2d6c3fd14b101d61d58074865703a435d8e9a83bb07742d689cf12d22834519850109fa13cc4c18a3b146a02bc416832a83bb16b44e781dd141a28cc12f8a3f105650b446c894525a624ac4c18a350d46586c366849d022258da495d2d309ea260a2d6c92b139226cc4b48a33085228b44cf844711a6230c4da89a52d5628ec1308d19146226cc2148a2d12d209742b08555148228dca1785ad145e517c51c49b5936624ac2148a2d133e25a451989c9088e26d451f882b0ac628ec27f898309e23e6c51a49b589fa158c51d492b937e28ec4958a39136a16ac0e081dd27ae158c4d249bf93a22912495c9b5148a077450685f30c0217ec12f892b0b1a28ec27e94bb147e1a7c52086590d0a192cb1a492b948a28cc4b489c9141a506c3428a3f09fa24aa4dac9cf148a26cc21886b7147228345198969104206d42c88d2d130627244da87bd85a6506a0eec9c91366276c0ee89bf0d6e10c20eec017004a276c0648969146613fc51d81a5002e00944ed80c909fe28ec4e784d5015627244d98969146609847878a390f261adc2d48a31085606cc0ee81390e761f741ad83890f79276e0558969146603144c189db147613f451f84f11ef628d24edca33018a260c4b489c91366276c2148a2d133e111c46988c311b6218c1308d19146207bc055825d15e628d49d18a3928be28bcac78555146d276e5068a33018a260c0558a4510425b4c46d886313a228ec5798a3513ab13cc17e49d1939225a45068a3309fa) (ReplayFast.packedGroup 6 0x111c93787eb06c625d20b6c26104ba1adc508958f143a05b42cf46b782d6167e2da89a085af03b4012801701920b5a17ac4c905f203b40c48025002e03240aa859f05ae0bd451042d7847e00ac066825f015e41bc16b459f82aa098412f936f14e20bd6372859e85c300ac066843f04c20974426822111a622a452c84470fd6209c1c482e12d3a0bd453c459f9066167a264d2d500550be6076826104be05549b78a6b004a005c064832b14290b6e16d83fb080a285216dc26104be05549b789db14d5083e39783c68313083c0c4826104be05549b789db142906261078a23139a090c130825f02aa4dbc50981b30312206c16d8a150056227c46992f7274e13d450d42db80560be4130825d2b1e287450a89f1113e236c16d855714510be64cb8a1085bb5bdc015420f8312098412f815526de00ac012825d002e0a9c4eb8a73041e0b1c16482f90192261465a9063019a0b743728a7710524c6a17cc26104be05549b782f90d3625fa17cc26104be05549b789d704c2097c0aa936f14d600ac130825f02aa4dbc9fd8a76841f098412f815526de00ac15389d7082229aa0eec3310dee53820c4c18904c2097c0aa936f00560b6450a8a2305ee0be44ed882d0d9a234c97b89ae8313098412f815526de00ac0c48a7314d6276c107889f11a64bdc97484f514d9062635b8405099200ac16c82f903ba27dc501889f11a64bdc974818883bb097c12e911503ba0a5c7ef9167020a1b7c65a46b789922794015899104c2097c0aa936f005627644ed889f11a64bdc97487bc8993097c0aa802b004a005c064906f065627944be84c913d2140c34d85b784be59aa281c15504be13ee34d8cb489931a9441488a326290cae0aa802b05b2097c2028cb50d360bea107c017004a0324130825f02aa4dbc01582d913b6392c65a415580560b6417b84ff041e055419584c90a0600ac35b87bb054e13ec2db47bb93ae164c53946b793b2164c54444fb8992083c195899b09f6140a2dbc20f0656266c26485030be6180412f869f22d21a144d68ab889f700ac41086cd11a64bdc46192e909e629b4a1189dc841f17cc3008b6304be266c0158503041e0a9c16c8cb5018a0bf427986eb099e4cf48b383f7a2c212348b1420f8be618045b1850300560cac53584c91042266c12f8cb5015603149ff898482ab0cac4cd84c90a06083c53581550d0a29dc27e941514e50556195820f14d605544cd84c90be618041fb8b6324310fde2db85ab14e629c4127941a841f05544cd85030056097c1539165041e13448b4420f80560b6417b825f0a06031483741558656266c26485030056009412f801707ee27644eb82a7041e41bc064810502aa07744e5420f8f162084b9a820f28390fde195899b0992140c01583f714d60a9c0d986b687ef1324281802b25da234c97b88c3284613ec16485030056132497688d325ee2354461942309f6254446d887d07ee266c26487bb0e2a0cac28189a9058e268c52343f78b460fda27dc32b133600ac2f9860104be4ba453684fb22d213cc34f44fb86561324281802504be005c342906f14ee13ec06443f78a0613244cd832b07ee00ac4ec89e113ae1e2415394791142232446189e9114e234c97489a50f7b13ec4ee43f78656266c264850300560fdc5428a7110420a9cae982d32bb50fde195899b0992140c01581b507ee29ac15386b7a846232c46488c310fa229c4b196d712de261c54784fb25d229fa1fbc1b513361324281882104821ef4682432b93361324281826104be1adc1f583f7037e0cac4c78a5d13a609042c887bd1f21263e4de826104be0fac0df86b70992263c27f89b50b2626ca4c7c26104be0fac0df8503136e02ac4de802b0656132441081b107da1e1c4cd825d1a0a27044e58275131d2706a0e824f09fe27924dbc50304be266c2f98601136d26f6281826104be0fac0df899b0be600943008017019226de5b18cb4936b27842c689e493671644558432b84be0fdc52b899b0a0609744d984d5065600ac13a89f69367266c281860104be32d428989b713ed266e264850304c2097c209841d136a55ac4ec44c98a06098412f8a9709920fe42088a7d2ad627b2264c4c91336140c015860104be282c4d9827514ce0fdc53e82a703ba0a5c7ef9167020a144c65a49b3941613244cd85030c02097412f9115058e0b24831913b020a144cb2444c980560b6426449b18b2251a24d2c82114b24bb44be49a384c207943dd81392955206e01582d905ed140e281881b00560b6450a8a2b13e2284c511882107fa227c46992f713320bdc4d193a71349268e97b802b134626be97489a589f6286a4d1c01904c2097401582751422563c51185c50c0a17cc30085fb05ba535c3a0838702ee5a0a4cfc2512d411b36130825d24d2112444f82470712280c36689bc8a0700ac16c89990a060bda16dc02b087e098412e827505b62844ac7942f143a26842e49460933300ac4c8c2d905f10bfe27e84ff05fd206e515826104be0fac0df89cd1036105450a481b8056264440d899784ea27c24c8c3f71421206e12e8261223a097c88a83eb037e0fb43c386b7079228544f88a21139a0e4c2c882411f22206ca0d80390662186c9848ee0931f0b2488a497f8056097412f8cb5227645a408282a7202e0a544fa43f784c2097412f83ed07d6)))) (q (q (ReplayFast.packedGroup 6 0x5b7c33086bf0d0e24f4449827125ae0b2413c8e311a3a385a13cc2791e223b64a9a8eba84f317442e78d1d0a3e374c00e810510fd00363d68295067e04e42c5894d12a625544a7886d112624dc9638279001a179c34386bf0a72347470b974b1ba500361e8846705560034a8e84c30bc6199c2f486870c5a3d822f1c5d10b9e28ba155c03d0ba2173c2e981451d8a073c0c385e3055628b431985e90cca199c25a8a2f9dae545c7af4a2d9c4e512c6f342ab811e54ec41e805b1bcd09e619f803d12aa224c13882c912a621b44a688ad0f5a046c37b92871d8a09e413b85e3107a023c15545e38b9a17445568559157d0aae2e785d30bd2178c3328667096a3ae20eec3d1067e00f409c8f8514523d5c68e811b0dee115402d8633145a077438f894d115a17a441e830f0556023c2f18ec6945b1d74a244a2b867e00f4137888f111a24fc49b8a2b0f5a28a408d86f729fe527c38f4a2b8e421c8c2f386f70eba28a434386bf0cc128a62e885cf1dce545c7c24a279d3e001414b88010b9a1744407877b2a51289609c833f007a09bc447893f1446347461d8e169447162c29c4a2195ba2b642c68ada943f55bc30e94112af52876a8b8efa943718649c3957a9433006c0434a15942a39cc1988e4c942b0cfc1978eea94270764788439d873a14fa508c5d10b9e15b46e74a0f93ee34aa506cd1d1da1282e2dd872f18a9281ea778b2307fa2c9236ac3512e351a6637186d48d271a4c34c860694071a5434e89949403010c9ef49fdaa864e224fdc1292e4d131630c87ad098a11923a8c75102fa15324fbcbe90b22348a4fac8392ac927c6057942493db4f5c21948a5914a0e1a4f4d099066241f24f3c74d0efd26c60da89b093cb09449eb815701a5243e2c8890e93c314542a649df90ee5b5a4eec48b215d276e42d81a6939b16ac0e089cc93b3187c34f406b80d64c124ebc253018a16f44e9c999040927469e09352939b094c9c949cb84a234dc10149c384e64d4431d93f893831044a0a49bd8b761f924dbc5cf0b524a3c62a88168b4b1454a3785a52b89243e0da939f121e557a4dac06310fd1d462a593890ea20c7a4d9c5fb0c7618e4037802c935f195c3b0879703990f861f0842e935b1914ab948238b3a176c112946e848b091403b931110451c9631d865c8c7b18f4b5b401980321c924d4c0192a3103e600c80f8934b0064b90451d803214723cbc0190f2d268e00c970493430064b87499b80325b424ccc0191895265e00c93cc932b0064b66498f8032503a4c3c0192c65261600c9614829700640a546b380321aca4c0c0191e9125fe00c94cc92fb0064a544975803251ca4b8c01925cd25be00c933a9193006497e48af80325082454c01926fd1aae00c86aa914f00644b848a380324c0a3c7c0190f1d228600c927290b70064938484d803249d2016c0190059181e00c860687a7235c46988bb11860f4a424d53104c6206e6f4894683bb53840ee833f1c991c3638685770a3d1fae00c928f0cfa5c823dec7ad0bbd1eee01e81dc8f730b646fa478d852e43a23a0c2c905a64172366c58f1f151b2e88c82c720d10b6e01582d905b60bda35bd1171f9d00a600b860500520d3c1a882a6834b0694abb46a9a0c20a5c84a466384625d52300c75d2c3116b641085ac8b6f10544ca459f880e25ba281c7932a8d13ee308942a8993033c9f241558e92055221fc041254d0fde0988f5286cf1e4cad042138072084a195c6112de50bee0ba96e485f31d24b5f42f5813a51aa16ec12910910b5e00c82d900564dea153c8af0a7d062620487b882db090c9b841558bee56ca03ac41d2729005e12f802b05ae005c153807513321bac3729167196a13cc267933d07ed005e4cc82d700ea005c0aa802b087e098412e85c10d3606240b694330b8e06e416d8981019a093416e80ab05ea286c3548af310b621740b492f711860e1c4ba926f06ce284217ac4f313310b760aa8017133220c434d92ef004a180416e82e189e612d216ec99902aa1a6c17042db8a02266216bc2db05ae0b7216dc1550dca0b5c12f826126de284c03a8cb509fa29cc0558985005629ac41693fe85af098412f815526de284c130825f02aa4dbc27f8a7305ae29dc414802b0d4a005c062807520de1b2c4a588dd113e29aa16bc017018a01d4130825f02aa4dbc16b407580ea0b6c130825f02aa4dbc509801710361704a6181c114421e3427f8a2310521714062925d00561a9421f80250c0213d450d933d096a036417086830d96198c4a4874111fa4eec2a88a1c85c3005c0aa85c1041650d43f242db85b600ac153881b002e097c062906f0b6e13d4266933d2ce60b3c8398111091e27e216dc02b00ea1a9440d801704c2097c0aa936f018a13fc8378a7309ea20a453686cb12824bdc16292e880eb206c0868075140e140440d4075903617cc2fd81110a02289c32e80748313055441880170d364bbc510416d89fa288a00bc18909fe0b6c01582d905f605b40128017139a032428142db84c2097c0aa936f02da276c4ec416d831213fc0b6826104be05549b78025002e26044c280c9065505b616d80ed04c2097c0aa936f004a005c26480c902da0b5e27d8a1282db0bd417c82db03120b5c0da85c7005608fc066826104be05549b7843f02da213411082e111a622a44658a1114b2) (q (ReplayFast.packedGroup 6 0x122c1e88f5a83bb0e240178327001a015409c8325000a002419c83351c8a3bac78e89fb154a125c79e402f801a14c402a400d801a061c4a6400d805e003411c88010b9a1744115880f03ba04e43c181a929150776194800d101e08e401781dd27f209cc1c280050c2210dc06b80090a6614ac92f8e191de63bec76584532af639f437f88e117ae3be2194c00d101e08e401781dd27f209cc1c280050652035c4a7853324be1da41958947064e125c768432b83ba17342e7873b02ba1d0a194c00d101e08e401781dd27f209cc1c28005052e184466d833729fe224408a886d1d223a4c1ce87071101077601780050c22162c0ee8329053e0cac09c833719da14f450b8a0c86570ca40ee802f0b1617442e780d706560ce419386ef1dd50cae017800506520a7c0ee880f001a20043be86110b9a173c50b8f3d0eca251c0ae816316622ea42c78bae8653077401780050c2200347798f072af6239449f83291d960cc437b8cc70e3d0ca62c585d10b9e1bba0eec02f001a0f3406b81dd1e0e133c70c832910d6223c2668fc11e09077601783cd01ae0014308829f066e0cac67694ff1122223c08e886d127e000c0eb81dd144a1d9426d87230f5a28a21e6c959079a00bc407800d10021df400285cd0ba2331c4af894702ba522a4afc02f101e0034400877d0a5204e40048005198e257c19c81dc92bf003477b8e191df6130c5088ef892b300bc407800d10021df44ac80051bb2381c19c8765128e25340ae9358865300342e885cf03ae00dc09f8329023a28747654329801a046c0a1832906663c1a4acc94f00e2003411c85cd0ba208ac0d6948a929f00bc0068801101e1e0a4a6c02f001a20042e685d1101e1e0ca4548f7a4fe240456a48ab93ee164c2c68be691033b1408a8e9306960c7a404c2c910851b163628e4f066a3942362c33706763bb21cecec50006047450942338ba2174c31c8488805f003411c822b07a200bc77b82330352124c9d58dd8846700341e8802f1dee2004407848b1de614cc375877f0cc100be006880f047200bc1c2880104660e74a24877f0e6a20221cec233005e0f447478293073a17342e89528873b00344078239070a20043bf87350a5614cc1ce4233801a08e411581a90466063c0c993ab1b8908ce2c5823304561734407800d0ba208e40d4948b297e173c5ce820510021dfc39a86c5066e0c9c726951727dd21a6266853e901314ac299925f10110e7692f800d101e08e41c288091e460e7476948098ba2122c7448ed11e560d8c193854319f51c8630e8337142d0e7630e8327142d00be31d88f70c420e72006c00d04e6202401787210009059e0228166898b131478e832d1dd520266dc800d0e431c8431d88f7073b162c2f7862307391c8613992f127f111de2b18d1e835f11dc25a400d835e001400685e38eee51220d7c00d10d20a5c2f182f70a4e124424e81af1b6a1c8425b8be48e431334267856d10120f347ab87211c4d20262c58233027208ac10282390b9e069c6df81d7165506be2e685d10b9e158c2ae8d91035e3d1c2b684b71e851c863338291255637ca0d7c3cd176e06340d745e38c92003406b853305ef125c24885d10ba63c8c24e95091bc109e62c68bc2801b003451382f704f2178a377d5170a69178e2c585350dbe187c4ac895e898b0cc419e8ecc86d3068404542f784f2162c29f4279899a00320d7cdf10ada37b2006ca270ba2174c0d7800d2e323d6a006c1af001a2004404858b0fba289c30d82f7098a0f4472d8f570a521eb47a386f504f21c6c4a6894f24fe240449b85e31e8615b4b71800b06d1178e5d584c31d6a12fc71344c58ba2174cb8c8f2285ef06bc51385d10ba60bdc3d697191ead0bde30d957b11ca24fc23181af144e162c15585350ba2174c68e97191da50aae30d83312c9906be00682ab05ee06bc22a858b0a6a0e742838d1d0dde178c3198ea51d1239ec02083310989178e30d85e32af63ce476883310e4225342f486670cd21a1e7938bab1d65178e30d88e111ca17a449f8721066228a433386690bc62eac75641af801a0aac22a858b1d563e9479e8633035e55ec470839d0dde1a1a17bc00d055611542c5839d0dde0bdc0d787ad1d563cf4319957b11c21a1e2f486670cd23b8a17bc00d0556122c79c42ab900220242c587dd05ee39c42948f850a860aac34384b711550bde40088090b161f7417b8e730a520aac7c385430d0e15b425b8f768d0f17342e885cf1b22158c606815717350bde3d682ab8b9a174411985cf0556365c6ce858f0ac630545d184cf2ab50aae2e685d30aaa11bc6c742798ac217342e8855b1b39003600686170c363e92006c03d0272289c2e885cf0ba600347558fa50556347450a827905a60b247228ee31d92115c333809d0d0e2244b1882951c0e53dc02181051eb60c0417b86332eae220400e86ef0a3d1a1e68e8eeb023621b40a18145039e512c0c68e0684f33474775811b007a39a41388f3d112221b413c8144855704e4511427983ae07762678e44801b04e42c5800d0a0e14e2006c33f007a2004404858b0fba003474b8ea51a3a39ec08d86f7253625344a98955115a21b4449830f028a4b5c1e481cf08623a0a006c1390b1614fc19f803d100220242c587dd144e28ac14a81dd0f5a003494d87230bce1bbc37b875d27ba) (ReplayFast.packedGroup 6 0x251c1cb8c42800b00140354a01800a280231ec0050c791a6600286988da7001436947eb800a1faa4fdc0052db927de00294fc93730014b3e4671800a19c24bcc0052e811f1600287c4830b00140c24977800a3d2a4b8c00520e1257e002971e8137001404d4553800a154a4acc0051371253e00296b4929b0014af24709800a1c22381c0050e0522be00296b8914700149db4881800a45ba435c0052545215600292cc909300149c04817800a4c8a3c2c0050f091c2e002870a901f0014a404801800a25c2097c005025d1f6e00288ae8e870014692471f800a4d8a377c00525751b1600289788d0f001495745d3800a4bfa2e8c0051145173e002928e8b9b0014971455f800a4a9226ec0052519131e002928a824b00140924127800a049a262c005102d08ee002823a88ef09041fd970d26ed02ee0028709017510de214873b2c410da63eb974c846726543bf41fd800a01ac2424119800a19e43f54055800a09743df87cb0d2a4d443034021823207440a2400d8e0e3c7a004c11106d10016010848b0012001424b8020801300840fe800d00aa174ca7b82331c4e13447ab932d00125a220eec06127d900860ee82331c42008479e8009001a01542e685d30c3610dc28284b909a21afc7938f39258e0b4c96792c4886f04440fe4329aa4e215217bc1d5059e02c211cd2c70072549a115c3bb275507fe2fb85ef0cb900be31985e88043008417b800d00aa08e411585310351008617b8187001a0154291802f1e5607f400481a11caa047401e8ec510d6223c21b802f03fa0bdc0d08e550012061c00680550a463cac08e8ec510ce240401e83291c4212f479384590ba2174ca7b8f230a863b0c2878ed1068e34540ff802085ef17342e8948b08ee1ddc17b44778b9a1744a458735005e003402a85231e5607f400488010b9a174440785d31bf6251c3c194f71e46150c23b8b648653003402a8523005e3cac0fe80090ba2174c2988e550652131417b873529ee1ddc7918ef30a86063c5b244c58ba21734a458329801a0154291802f1e5614c472a811d006e0ca422c8009047208ac0c381a90286219c4358901111e20f40ff8437800a4fe414b896083ff014400680550a4600bc79581fd0ba653dc7918ec300b607fa17bc02f05ee0012194c09501261a1a0fec32903fa07746f041fd88c6122c0fe430f8dfe0c3a1e8c1b52e6d0f363518ace873b03b41804329801a015424984cb03f908ce00684d300a907fe76894911d1107f617b800507a2379c24c8f2283bb0034265805480130024192800d00aa16ec06bc5bd086900be006852d00a900260178009001a015406b833b03fe2bf4017c009001a01540ee852d0ba600bca7b833b079a3c320eec009001a015429685310ba600bca7b8e5b09163952017c009001a01540178ddb067614c46e2402f805e1274002402f801207743bb8325001a015411c85cd0ba208ac0178531034e2122017c009001a015429881dd00121ddc11c85cd0ba208ac0d3958c801308cc78e800906760ca47394009867600bc7758e7303ba0c9400680550012391402481fd0c1e14bc0d08f3d0932381a119c33d073a0cfc728800d00aa174c11994f71e1a14bc1e6c48b1e1508ce19e833f1ca2003402a82330a5e3c2a119c33d04650e760178ecd067e394409481dd064a003402a80091c3a07f4ae1852f03423c2c119c4991bb507760ee839d1e0e08cc19e8eec846707740178ecb073a3c1c19f8e4f025208cc192800d00aa08e44078437070a0c7c2fe83cd0fb63c121e6c1dd073a3c1c19f8e4f001a0154192880f005e3b2c11c8437070a51741e4822b0a5e3bcc2e785d12a2e3bec73f83cd1d5e186c11986f50ba60b2441f8e1913f6131c0d68ef929ee4f6c3198ef6886f07741398e57001a01541ce8f07067e393c297848b1de50f360ee839d1e0e0cfc727802f1d960c9411c880f07ae51744ab83850bfa25da119c1dd073a3c1c002860d086e173c2e8802f1d96545c77d86f508b2003402a833f0012131470c8ef30466131c782957b079a3be2262c00d00aa14bc727448980460b021e6cc2311c10e760ee802f1d960c9400680550472174440785d30e0e0e7400293f904e60e1492f831f003a1b143ec83cd0bd618a42448ef3091a3bda1e6c801101e1e0c706439d83ba003402a85d30a5a3bcc1ce94f709163bda1cec4991bb100be196802e81af003402a853101ad07fe2968f0a805f0cbc18181dd064a003402a802f03fe393c06b8a150fb21ddc31090ab0e7d0cae008944c83ff003402a853103ba07fc1988f068467003426e805483ff003402a81ff0b76388a017c4c5005e39420eec1dd005e003402a81dd0a460cac1198293066e17442e983cd26fa398c2a18e5a865708cc1cf83a5071208e42e8822b065606a45c24233846607760ee839c84670cdc2e885d30712203c11c8233070a4df400680550a461c542e685cf066a1bbc2988e631cb6150c63a8c7b18e6157c2de8bc08ddf003402a87d90a621b12119c23327f2003402a8523071208e42e8822b0ba600bc0d483cd26fa4e9419b8e631cb637142a18193167d0f3619b8e4884670e24192800d00aa08e44078273070a0cac1ce8337064e035c7268707063e14b400e8e550466122c72d439d866e0ce4739432b805e07760ee83390653003402a852f1e7a))) (q (ReplayFast.packedGroup 6 0x110c450802d047604c41c34eed817614d274ace9512c13bae5a18c67072a3142632cc6518cd349621a843106223492773d2f32a5137166e284309dc7154cb7086069daf456c163909481e303c476b839f074e2e3276bced7128d3b7e892829723a93b6614991489daf0ec41d68b609da74544163908a8c7f1ac431f4ed1888208ea035d26300d53b3600b80190fbd3b2e39796c09d930b4416491669d8f046ca7f4eb99d723fa2762c3ed03993b0e16482d320ed3b06450885b078932d665a82cf1dbd3aeeb2283c69c3b38744c34eb9858a405a75acc6708222f12759c43508620d0c6e94c05996a2fe672a8bf917de101c6024eaf9cf63ab614e845e9d5719f42624ea5acde2e2274fc2cf212d3a5e16882d321113a4e16991d69d1320d43bd88111d113a46051802c9d1320d43bd96fb1d113a3e22083d70b9e174c1ad4e89900a22ba741c64509024ce4a584e7fab1e19149c44b37a91657d4322958e87372cdc59d83a3168d01ae0358947075a0e6a73dd15d05a60b248364e73ac920b44a504e7195ee0b4c6854e639caa4a4a386c70d0a75396e141802c97f30fe42098bf89caf281c5994e55882210742028d4e9ca320c43ef4e4f8816105c20c8c049c9b2e242b38d7499f715845c64cf799f633da072c227046a03940d681a9008a021a725c0a32a3d3926a4a8b429c8b0ad41eb8753070d38c601182ba9c5b1a043034de9886a37a42184e2990921972713c0a30581319659d855918c9388662d878b1911387602481aa829705640a54e198e061c2429d4e178c3e196cb0b87d10f8e253a703c2b508613066188843085870b0c2c9858d1831380640687ff0efd37ee31c96e08f33110426285cd0f3137c640882370aa1054e0a9802c9bb720146ed4baba3ae401c24791e092ef2eac4bb4ded932a1dea6f4c34307e5379e3eb86251bc319c434f4ddb8d021d4a6ecd589176615845d64dd38f3e55126e8c6251d3a1a7a6e7c69d0d2a1d4a6e2c9cd0f4136fe00284869b7301a41444db584a608123e9c80507b60e1a3e4c7c90fa5365e3a984c49a9710c45b9842a9a17342cb31849b2c4534de41788809a5b1ac416c802b088a20d44ca84c49a4b0ed4a024d1d93860a3a68ac4c513861d4c1474d0ba14e42a424a8fb28ea308343a847998f32181a682d0790eaa181a550caa11ae927764ee90a7092242a24eec49713b91e763ce8606981b0b042fa8c0c99f74cdc0c78fa68fa71f4c2624cf98b76137a67bd3371f5d33c63b19094998f18f424247538eae1d4c3034c4b85b200ac22282b307ba216c11d4c3f858230ee2fe83228d6b0b6401586b90d6a26944414c238cf6131260ac351086930362fe875a97cf1dbc3ba84c497cb12742488fb497af19d43034bc38e1649925dbc3dd08552eae1ee823a97531f1c3e884c4973713cc3224b79888a216c51a4b63883a2e3a598cfaf2116123c8464b2b96e65702591cc01080a352a56ecadd0ed21d9c90f4afd95fa47f424891fa95fb122c24b920695ef558ca7c9023091a40b222dcfe115ee116c7f14af7891a123c7f34ae3891a4782560c9950ef917e62fc8ac123f52b768e58763238d2b6e57b84071605237e04e88df05752b6641787de95ab08bc1138206959f20143fd877c958b524c208841317912b0e19b94fe9583481c24d900c957f472c19f90de8ba326542e84abd8f961c0a55dc1a30336253255cc1a3033608ea55bc99904752ad6094802c8213042407d823a9567184430b90bc955f094c0df8204955b29ec2aa8b68955720bc554c78f0fb92a9e35193bc954b1cd47804aa390b64af2550c3911a692a7ea888c9519320e5c4a34a9d951a224254bd73b128d2a4ea2c8cd0951f1e5c2c04a8d806e21b442b948e951347ac0eb9090950f186c01e950a950b541c53b47bda59e1ef2540c6170c36444a53fd27f12025b8c005850e94fb00e4aaa8a7694f7342c5b2839519f529e6426854c94ef00e47984a758dea33da539c81110061dfa11cc2d3047129c63a695b094df293c4a34233934a08ca536c6672a9d29a65348c750ac62cfa534c55514d129ae572855515c529a62378c6e94cf1c2c18f465fa7e650bc31b865e93df10b44f78430935f34ac20a8d0c803f007400f801b0caa26ba2bfc57f14bd299653290b1058e45da532c2c905a641ca531c55d1b39298636c95ce94bf19ec25a4a5d8f62177a52dc3e9058129666228555188d295e26593ab02221bac52b85048b0f1e5c2c34a5789fa21943304a558c261eb43de8e2d0e451d8622087610989051608e81d7006e23dc433814494a7025411c4a51a5b24f44a8b4a4f8ac2156c68f4a4d934212cc05440ff81fe08ea524c15713ad291ea94826319a1291621587850869290e088887e948312cc2c14a3f896e261251ec1c300591abe64f85551939039e31186af008e12dc27a84ef01ce021a51dc44302ee08ea51cc3b92e5928de129880e946b095c070823a9347268cad34a338a2a5752518c5150b4653022bcc2b329e115de1eb92d88a9315242bb8579098a00149904a2f84b228b60bc81a894571874abd4a2985ae0bca513c2e529a928961988dd080d301a4032823a94471bac2dc4a1d83d208ea50bc0a30475285612083a12aa1284e11d899913ed284630f88a71f39283631287d70dbe144c7ce95c10b9e3afa035d263187e) (q (ReplayFast.packedGroup 6 0x380492983011bea20d432b8d2d11021c2c4fd831f056a04c41f84e4f94d2393c7009039060220d43bf8a7b91021d3453d4e4fa4a629a45a58e4d906a0c025a5ca731c0240e444091ca94d314045348661152e39343004a69821a29a472791b11f0e2d2c03d8c269f0f14043c081ff24a62d44806831f1e3f3d4c27a8f869c9f29a42808781216240e43f089d903fe29cc65a91c9270622dc0898e4f2e7a25a416a96389c9f494c7278f9d07c6530a534c10d073614043c090b120721f844ec8cb514d222dcb9e963905a23c7a534c39b09ea494c280878103fe29cc70090390202044c7ce8fd326820c7c69b8f871c9e4e24131833914d2482a89dc2632c7d3936726963e9f3b3f4c190439ba2763e741cd4aad8dd60c0253dca7b0aba2ab28e4d08905a64722726cf1d081633ee67d8e4ca397299c10681290a71470e7fc82cf1f5d47063758780a3672b2c8d8cff920120cf43e74a3d87da0fbc1598a3ca35322dcac151759a060ff46954409a2ea35342048d78a34b0cbc8c851798eea1c0c8bc51a3859e42f28d0d0a3243941ce2fe9072a33f1a6c180519d9aee1a1465f5189921e31f2837c61b249932d68378cb4a30f0f7c2165183997e098c633517d852e485a8bcc7a117cd45de19e832d234d45d65fb8c029b2f1f2c3df8d96a2df20ec6f04ef38e9e3bca8b5c7350a7d200e40888030ef507be0fc81ef0475376e4068ddaa2d317ac9c54fd3825a3f4a591cbf5164659728b2c6ad0c8d3cbe41b8f2ea2c31e54424515fa1d20cbc8c54c4f874a313a8aec6250ce21efc34f51538af6137a3e0c7c10f26453e52f84dea27b20bc424513b99322d2c1d58c26a2674f4496c4ed1826204b4768831ca25f251c32896ae9f3b0e941cf8b4e98473e7468646778cee308a1cdd539166903c6078839b225e0ebcae6512fae5e31aa891c8811a39447620e84111a25446633e867917cd3b8e44083bc944b1dd451246cf8d9e3b8a88bd11723aa122c8ef51178922125c8e650538082414a88ac7f1283943b64ca8faa8fc320bc3f050d9844e13ba6cbc4431b2d1f165b987c4a1a31d5c9f850b18bea17b432e4c1986be30641ad4fa18cfa51ac7d082c0a0a700e401e9052a157201c5b98de8a14f20143fd877aa1034cfcb8a8b96a0f30d1429f43a7905e0e9a839c5ef0d3d41c637b8a1aa0c7147c29a505d9b9e407e5b98ba89e473c8c19d832d21b53c8e8cc832f21f12f3e41089fe909725744258268944b1dbc33889a4858717541614761806a289217bc8350ec1015634e805481370cec17b40998132026a371c6e3179d3a667278f228dc7102c3714b2b8a022caa010c0370041202630b8808948320ac9d841df8076077a519c79b1465039e0738a56946b1c1c74c41c983922902222c44514691a4e16d869295831c3c560500d82fa57f24e1c2731385175e11f85d68137006c04d489d85a622727f7c45726d13f9e12896b292fb51144be4fe386760cf48764cbd9ca2330a0afc15f197938b616d8e2c9fbf0d6c1e7853a87ef0d6c1fb835e9433004c50c4be9928e158464f498f931e3f7c207841517d13f867ce8b891a1a0e946334f9d9f3a0e841cf8b429f3b2da41d58c46935f3e74206841b0ac235e21d8c3b11fc11b5e4d78be8803f20d436b801f09893a96afb8c0287633a941d583b11ae93f866338c87075e2d0a7efcd0d08362ffa4c7cc211aee103469545d1a88a263a00cc5d1003229ca7eac0190efd3f4e098823a98af3cc4a1892c48efb20d43be4bbd98ae2ef2651cca31fa634342008d489fa7493c2068d0299472ffc9278bf298af315c20a83fb18c12ef65e48bbd177d2d7e410941883cb328c0f2496790422d7c4b34fcf971215746b54c0f965a15746074fa58e6e1aaa7d0c3e506b93e762b095e718053e6e426854e9c5b1aac7164cfb8ac633ea7cbc537025e39da386c70d0a7d3e46a898c569f17103c61c4f878c8a18e4ab984809f0b1aac262410f891a47ba07fc10f01fd341668284c49ef7265c2e94f43994a3d0c64c4c979972325a65bcce707fa32da791cf232b6a33127bbc9952d2d3d86b25825700d228d41464f5f90621f8a669ccd3197d3d6eaff8974874f26546f687bf0989030e1d38f47198502f605e80c300593d5e1ed834312b13c9e7938b4e946f10d451b842c9ea74e245a847cf8f9e327a795c59319cd2d465a88f2b16a93d2e34d96989e9314c40d54f47873e0eb44a34e5197ba10546734e0f87f6383a454c2f90e5e5a5c402874b115239427a1c41517953cf608881a69e731e547284f2b96a215746664cd3ab2a33820afcbd5082a334a0a7c14f02be00b2793cb5b082a2c7a791c40f081a2f7a5a8c5550ac62d4278fc29d05263f4a78ecf1d053e0a7480a4f1da38e0a847fc4f019e020a7c14991389e233f1414a90c28893209c2244f0fa02a12448064a05940a10d2656d65519860e4c6564b59a5f63fea194c039065118063008b592939270e06889c29e1b18f46df488588ae2212785cb4f00f630b2557caaf08593c1e1a8853e93fb27f4ac74f05ad8a149cb564f01a2460a5c8e34efba0260a8490b4ef9858e3f7a77bc22d015222825f0ce4f17c6104c5f64a91880a2f8a165d659222e0b2c5484ac187ce04c419146e387f210445f04699a1120b1c8a746978d2e1a4437186df132a2b043df86989de7) (ReplayFast.packedGroup 6 0x15542ac8b3f0e9a3eac5a4898912962cd459d45598ac629ca226cb450ab231dc3a68fab191a314c63494b52e7e50fc959844d18ba356463f830311a606e49704a7380ea3c6c3498b43031e064c64280752162157463a874d1f5632244ec86851f963bac63381632e7e104cab3469380ea3c6c03a86490d2615542b18b45167e1d347d58b491312252c77f8b3a8d27192403a8b43190a157463a874d1f5632243498c66824f33c484c40fb81f6049a486d3332e521e0c440874b132a552415a890c94d70274534c2e92bbd1a4e1238693089d26a686082951f85212e3518cc8902f49b4aa496bc8d2723644a28988871f043473d40d78b222c3a03ac38f0c020e3ca76838f16a21d3403a86eb29c501d61c78b510e9a52fc03a858b0d260e6c06b8b551f122d3a06bc07b01ae46c2349c7330a460464b9196951fa10e3e1c7963f13520e3e349973d0d260e3c03a858b167a2d0c2aa8b3f0e9a52fc5a48b3b08325052349c38f00ea162c1318e4f16d22d943a694bf16de2d842099414874b538c180438f80ea162c1d2973d071e40e4700878114e6192442585630aba31d43a684c5297e20d46449183190a10641238692871f0e94b9e80750b160e3c40b884b96863e2459d48178ac6157463a900d0e4e1cbc29685230a621d34644929929c60c7c642915f0d0a134424b91d6874b01d42c583a520721e04539881704c62da47c48b60902f158c2ae82631a3e1d34a5f881716a61b1e8588512874b01d41c78fd104c61b1c5b483a516c91b1e2b1855d074a347a349c6850d8e1fc45af43a58a46046203ac0750c0201d45344119a53249b42a5854d0c86552203ac0750d260e9408c8b51109627163a694e290971c543e7872f29da3f446fa88b705b22714327900522b6126403d8f0b23aa2d545ad952f096e212c8f249c596ae1a262b18cdc82330e9403a86930ee61db44e286bf0a02195416d8acb200637545a887cf134a403433285cd0ce2046433b850b200e3f747ff8feb0c2e0cbc3448fc3126a14ac93f8f15200127163498621074a01d432e863b0c7253b45a897230a4e259e5ac849909163ff21d2c0750d260e3cb94933312ce140441a94e311021d341d282631fa22b34936900509223ff21d2ca6b074a01dc72449678d2601d41c787330e5e0e9424e849923aa133c76b9095023e57ea1d2d005092e3fec2678faf05a61334803438f871e1bac1318ac8871f1bacb9e86210cba0e94324878712ce1c541c749678e2a158c6338c850e5e102c1238c890d0a259a1d2c76d0ee6257c6fa40758d2601d459c82db074a18843b9876d16962d443e789c516990e96b949333074a0c0441a8a7b29c50e961c683a5073e0c045b8874f29c52d2e349807516961bac5644b6b96ca2da42ae8d1e96cb15542b18b6495932b243d54b4b84c601d259cc39b0a02098c5648c230ac62dac5b0872f2afe2dbc4a58b3591ba11323d5c7ab0c421dcc3b695cf0cba131431d915d2c712b265648d270d0a1cbc6954ac98ac61cbc37049898d0a1b221c7cb45071e1cbc5a4438f88321a144c493130d9101d634980752e7a0e3c9998b3d07362d0c5648555167e1cbc3a68b4929c610645a2940b27962c742c6935d16810e3e16d973d071e2d0c5648b350e5e2d242aa8b3f0eda188420c86eb0cba2d1431c93cb29124c5a1c7c76d0ee618842ae8563071e31d462889c58e4e403473392b32ae60a144b7850b0f32197203ad4ed0a025cf438a8b4b26662ce41fa8b3d16862d142aa8b3f0e5e2d2403a8b1d16764d744e28b4096732cf45a18b3b0aaa0e2c2058b3f167257e4293929896971404b9e86210cba18e459e8b43167615541c58b3f27122ce259ec3a1152f158c63346938d2634b24d4c263152d1d0eac4807b0c9e4012349c78114e638043498b3d135240e4b6087432366319489d8acd2012400c80387ad16962dba8d9cacb2012400c80387ad1872472c5ad513b84c6319681c96c118ca2d0c2aa8b3f0e9a3936726877e98cb158c5728c8900ee46ca3a1d0392d8226a434987430f9e5cf42808a730f0240e45a986e118c92d4e2b1807b1a4e4e346954743a0725b044d486930e8644ec5a8843526ba472c5a78b5516b65d0c5a951cb8ac601ec67091b3a012400c3d69006a2771a4c4d482630e853e1e31196948e8753b43c0850103fe140481c96c10e862d245a18b450d0a15548f88b3f0b1a164c5a0935d16391d0e2808e010aba158c6428c751912403434291f9066210d42168df5231a094c0df80e1063e0f5c3a149a99c0229cc3c0869313522cf636f863693532cf44d486929697158c69549a9a0725b0416d878114e610b418088171bea20d44d48b4b056a4eca5a6cf87074a0e345a64f87966a0e3c6144b3d873640e43498e010f0229cc28086372d822cf4280973d18ca1b84727c56307563432632c42d086a06fc12985012c7218ec034828f27da038451b8379116e4eca31bd0b10c3e1a7c32e863717512cf681c96c10f022cf43494c4f81c2567259ec5010c920fd46fa80e1146e13d459e83a5073e0e345c48b710aaa060c5c24b3d967a313c1d0818318c92cf65a48b4516862cf459d8685049e1a8cb0e46938d2634b63008a69a2762a5a349ca691c9e46cc69683010f0220d432a877f0e921a4c7c38acd2e793e1e7fc82d1200d34b63c0903914e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e145f48ac9886a3a6478e4a0d80ea29840bb9349060237d44b9828505ca496c75781ab02ba11349c48a0c94c351244b9926d14c229c6656911694c301d40d58df512e6055c1728a61021a3aba530cdf512e60b94757926d00ea06ac23a828f0c8651640ae8a0d84c629ba4b9d4491fa1054e0a98fae928718ec7b08aac81873d1c0618c98803310ac21a82b50031167e40083b087ef05740354193856e0bca0a9c2a1212901d60a980751e36064c3004381a2460ec20a9c15300ea1b7c2cf416586220e020a9c19300ea0b6c0b2862316a21804530874d0e6a3eac3bf88352162197431d86392dc20ec4b91822d044a06040a985290a420d7c0f389ee82cb1bac0c9807528922d4418081650c763c7c40b41658e6a1d34180810d1bea038470082db2ae60bcc1fb97231286059429295a7014e137a4a1c7351c0240e41af8e8f1fbd0fde39a8df50602038470082f32ae607fc6fb8639021a1cd427a953d0d2629c45cb83f70a4a137a3a1c5fd097212c48314153813a3dc40a981e68e47212430346d58ea60e1235dc4f50c891936ab98481267219041c243158d760c52230c6eb1e351136280847509e6121218ac0e905e50c4e2de81630a7d064e189948b03261b941898315089a59a42308e6705ca3abcb1f4461889a064c18983152cd2100cb1f86e51d5d1136267844d08c2064c5cd938888c31134189831524da25cc88b444d862a0c4cb34438f85ca37d218ac6eb03250c4e03a87352382064a0f1ce490ac6157463a41938e8601d418a873b0e6a19341c7844d05b611840f18fd103261b5478e835706220c4c4a18723271204640368523041602f418047238e4601d24a1cb810ed2155c4a18119287e148c5ce829d2079250e594841d17451b563a18075062a1cd436a948a8e87118403a83150e6a25ca391c735291519361c7844d062a3f4403a87350e450c5603a831506be0e3c3c08315089a3c74326807506b20c4423086c702c64d32363c7670ed21d0a326c461071e1e044b9440385ca100a18ac38f089a0c547e8406980360734034431586020434230838f0f0225cc2268df505da0c0403a8df7116e19341ad837b062a0c447568ba922de20ec2f68dc5098919364b983492566522a1c7cb91071d0a6614c8493093244fa1c7c44d08c2193445b838f0c6f18dcb1c469389ea044c0fe464d871e3abc226463785260a741698fa88b3f187c31b80170b3d18de03a8df71c2e1a4c31b4461889a118432686c712863c72363c4d50c9a11842268fd1116e29ca326c64d08c22b22326c64d1bee01d4349873b2e151a4e310876d0ee61cc46f0464d88c219341af80748b3f198485890ed13b11186349844d1fa222dc36384cf09aa167c59a84608d8f3f4445b8e7b1dae133424b8ed28d272e443638692916319e433e85ce8d8f37dc70b8a0d0c6d1936363844d0c9a3c74458894385a2167a458c64d0d8e11347e888b709aa29ca326c6c7089a3f4445888b70c9a167c23089431669193626a8075089a1b1c7e888b706aa22c43268ed708961d8c3278bb291631b1c78d80748d8f198436388b115932e4453dce971d3e4722458ca7b11622b24363807506aa0d243ae832508c22b3459ac4992c592b368fc918d20e2475a564c4cf14f71b1c349c44d1cf622dc34996388d8f29ec03a86c7002e187c34a90ec94f737dc03a83550c6f380431b4a739dae0a848e149699fa60c8a488c3e303991a4e16989688c9b158c0f1438f871e19821d8c30114e637d21c7c6c700ea187c7d5874b0cb9078e0f183b1071d108e2dd873b0a7d0e3e349844d1fa2108c45b838f0601108e0f183b10c99064e0c9818f08451d0e14e90448c9b11343a18bad03c62ebc32686931fa2244478e8a7b19d2135476b4a7b8d2611343a18bad03c62ebc3268ac91fa2244478e90051bee01d45668a7b0c4e136c08f8ed6959b0d6ca9984250a720c041e7837b203d244616282cf22b6244484a4ac98d2611347e88743175a078c5d7864d200a250c53dc49923a929ce08082f28e4714ac3914743889a078c3498742928714a4391c11929151c762dd853e82a701240a946938cc2078e03a81e31e35167e8fa84778542401a211c29f1f91078e38e847703c62ec45d686850c92113403a87350d2629cc53d916b0b161b244a189510b3e2dfc1af84230e4529ee31187252c7129ce03a8bad0d0a19240b18b2d083a1b244a588dd279e2e22391cb8918325a4238ec47703c62ec45d686850d26401c24c849323ae3e1c8f046938d8e11de22680751f561cc4402874b0e9e078c5d68b750cba187c3118eb72d8210a4212858b165a2dfc5c48fdf072620ac09c847683c7113403a869303c60eac6b9873503c60eac6bb818f03261d7485889d90d0a3f2c38e8325208e58e48118a1b0dee122c7fa902d06925c0c75c41e38e6a42c44ec87231b6201ec80490070f5a400c6b985bd0b4630746d282d303c51c8e3ae873521622764192872314f6529c342807b20123fec7e18559007e29ca53dd0b10c46197431d963905a60b244b4926103ce3dc2391c75d0e6a42c44ec83250e3a1c8c342807b20123fec132855914e74e14232472380f6401a38ec6230a52197431d86392c725c8c3428a628d271cd481c8fab105e1d2c9e1865c8ab31c8c2f0871c889b58fc03a8f1b00ea1a4c539844d0c92) (ReplayFast.packedGroup 6 0x2fdc20441e5a3ca1d8c8f441ad995a58ea0afc6e5172103961678fbc813f19f43d0401980325aa427e801880eb191432640559fa60c7a00cc0750356039400c8055013e057c3c0409f80ea027c17d85010032039402a87810c4a4cccb9481ad002e07941d3882f0cea0e020f2c09f0a02006407280550f02189403a9729035a4c9cb0b811f1ec20ec20afc15706d101560af8055051d06262b08c32813f027c180415f80ea057c9a4817900aa54a20b6c28527e5057e180815f0d3600620afc075035605740ad815700321a0c0728055027210d4562816d15ba321c5e3894718d6323c0af96650b26494c416941b269206246fa8e33190215e462f416d80ea06ac0ae8019035a3744369946c82bf2b146438bc715ce31ac64780af0b26079444f409f8dca006603a941701ca05b4b94878100ea057c0d583f7269237d474d801906aa10ac21a882f0e5a243200cc0e502da5ca403a83f703561e04ad5925f05f64ccc00c81ad00aa4c9c1f7809f0762448c4178bbd021a32d46198bb9185a502461c409f87ee01d499381ab01ca05b43c095ab24be4ccc1f7815f2e5237d474d809f06b10fde00c830087a3127480d416d8032015403a830104ae3b9a04fc15f03560a6404e82571c390066279809f01ca01d402a81ab264e05b43c09729266620d4a7188810e9a497c00c83f30c8632d41aa8a0b29f5006603a81ab02ae05b407294e30e965ca441a933311021e0404f82db00ea06ac9938df507a20d54aa0801887a31e0492f933307de0d6699f82298a66434a0b6c0750356055c6fa86b100ea057c11482f3013e0154322816d051d08a63768df505ca1ac416d8075035a01540d582292a5205742158435056a0f7c9e18d048453027c02a8075035608a4ab99528845308a4147cc330ac230da114c3f714f5027e27980750356057c280829901ca08a4a0b94e30e961e042809441013e1ccc31b422980ea06ac0ab80750356057c280829900aa11d436d8df505e61914a94814b82f24e24b70828e81cb052c375944900ea06b430f8229060256ac17d96d901c908a612f8675023e37d44ca882f05d21dfc8ae84c482972ab403a82fb289256acb6c814b0dd6167a0b6c45f092629920acc10d1559052e03a81ab02ae01d499381ad155a095c11486c70dd6512426d815f05f606ac12f814b02da13ba0a5d44902b2188481c86231bea01d499381ad155a095c11486eb03fe057c17d81ab10024d240b995ab0c92015409c86970d5e137c292858902960fd42aa83d0829701d40d58055264e052c191947706b21b620a5c25f05660fbc0a5831e82b32ab427a825f0dd642c4a2489951bea2ab403a815f04ae0bec0d681ab100256ac114864900aa4c9c34b86af02b201342658b7905660574a5f853313de51dc36cc55518891abe12f816d814e25d20acc0550c921bac556807502be095c17d81ad0356200434b825f216251244ca8df509b6137c0b687c9086a10c40ac8c4a8d2f30cc6428bc518ce3ad45538c6e82db1bac0ff807503562ab40af825705f606b440084df0a4a162c12f90b1289226546fa934902e656ac152805502724c9c34b90390efe1624417815d02b60c7c51e92531f2205b45dd46979e9201d21e8cc7717820f44639423784be1faa0b6cc591e3205b443a87e91052230c1ea8c5c84531bac03a817926920c020d6c229046e06b232bc2831be9190e6198555185d18de40287491c590a6612f8049013a540442d86ee82bf089c9cc405580aa37dc03a81ab264e37d414c87812e524ccc7e882e5282e057c1b483f10c6e0c0417d8f61224620bcb0b46379e3a0b6c34b8bf90c6d057e6fa829900ea06ac02a87811fa20b9499997291bee4c9c32183012b560bec9a4925f224605e41f9882f08623c745fc95cb0aaa057a321cdf5053201d40d580550f023f4417293332e520b6c6fb93270a0220d4440912324be11d41f98eaf0c6e0d542154637a9c61d3478e95cb0aaa22a40af429980aa37dc14c86830c3e1b7c3d590b10cba40e489e8512853301d46fb9327128601d40d5805501ca055c14c80751bea0b9c32b8257035658f44b342998c6e015403a942f03562ab414c8501269207fc0bc817302ba14cc18f92530d5d039607285010b3f136c1d840e59bea0c0407286d8853318dc03a81ab1bee01542cf942f05b64c9c55680ed0a020bec9a4825703fe05e40b986c705320c7c32186ae853358e40d583250296023c14c463780ea37dc0d580550b3e18dc757865704ae37d4173815d12cf10ac0ad8c4a8caf37d417480750356015416d83010cae19540ae80188b3f37d402489670a020bec12b80e109b6167a4b3cdf50602039404686d98db20bca31bc63714f51b1e31c8dbe8533259c11c829905263ea2321c96705320c9cb6d43d190520f4226dce010c42573a02acdf512e60b9416d944900ea06ac5068055009a136c0ae81570a52130408c898514de4d248cf8ac880ab283403a805502ee4d24ba74055a89225cc9368a7100ea4c9c0d58df7289237d44b98157141a0bb41728a61159a14047b085f70c86585c5d4805526863c7453986c726992b36ba78a0c94c31354506cdf512e60b9403a81ab141a2b345308eae959b3344294811894c3133c506d4491bea25cc1768075035629840bb925b26920c045068cd125661d64ad2815d12ae)) (q (ReplayFast.packedGroup 6 0x120c74c89811e45167e14487351b5e10d2260c257030e0b6c4ed81c9086a167c2608719040d167e507855518450a2627f828889833bec8cb90f719da485a144c1111b5e14042cf883b06a2005cb6483b5068e14b429385330c52095c7ca94c92656069c6ea81752a5213042508fd72c962154144931d05ca0faa260c5011076005ca6085830b0a1304b098805100e1e5c14482e5180a33424c0c49d1e1d167e6d786290e7e5694296853309fe167a302c177034d167e280862922d2196439f86051d3a383412b83bf16a6110c0bb8f61034e08bc4c08a6f2a5212848858d930c9e367a250c59f292e156c6ce84a11b21385e0628fe69bab095c02580bf817e276a6c9d5290c9e364a6d7c72f04ae1cec29983bf02ee3cf26c9cd990ab636ba609c4b70b0128d62b08d930b1e304a38cd3f504ae4cac51d81a702e628d40ba8f9505b63f5c4ed964b10aa0a2498e82b30e3137462c8859318f936fe6219415188d3186164907a98734b741b99714986328a46fa4bfd87f2104c6304be1986230cc2c68c38925717d414294b1058224aa28cc0230a323e6a3a8d3890ea12c0e8bb8b02975f44745f0413785b600b409b80c894cf2ebc533455798062ffc2ab8bfc97db1d5c4af4acd9fae260cb248acd1156076c5f64dad9fae260cb248acd03b654126bec5c50b92172c6be4da3966a5af20b0d25702c12cf63fe8b3c8f2f131432387969b2f481424892169a233f1415090f898d345f489b4c6598d20cd46324bd797ae344492984410e15266687b832f232d04de4cc81368f330cd43cc4d4f957e255c9294cb9902256da5ebd477157d294e3fd8d4e8ec3186c3b0441985a6294a0c9c4191971038e071819285e319e4178457f814a15fa55ac261156926de12f8bd6846320bc4db401f8462007a549ca930c01356612f8e449a9f201c7ab4d2d905e3b3268fcc810b1e321a60fcce119aa16445ec4c1ba7a21e4ca278dc68b3f167c60f8c250b1a306a688cabf2a06494a59ac22d046a2cd267ec45d2b812fbe049950d266a0aba1ffc4170dc60ffc5f74cf1994a2f2c2c98c9e9817004c6054cd394d2131220cc40b07fe10646a74161815205460b08151005932b63fc95c28b3f167c2c9858f1b5932366468417081a32fa646cbd908162ffa34cc2cf0d3131fe33a934b283d31de24484c498e719d4a0f959d00aa4d2a098c31f063a04c49a14a918dc634045488c9885e30bc4ace42ef85de0bf2632c33924352afe6328fe3157d20463fe881098d349548e24c65866e0cd419c90fc98bb1ff4b064c59a3e61d8c8f74c539fa60c6a5a6cb4d128d31468ca83312425308e4558d20815306f4054487f80c221fa610d5610409303e283890e96a72d4c1df4bf783ea07ac38f4bb3808a06840424133826600b21edc37307b613125d7c44106350f86217844107c12e865d0849d093248a25d0d0272066123480e43e184760f842624b798a6a2de428f4359a3fe482c247901885f70d642b382fa973719142fc4b8590de000a326c1f30c992e0ea578da297031efc3e5894e96f3581429f4b7583ae076c87c459f8b3e36ca5b8cc8f190e164c5e34b6fa5b214f25b1c5af0a7d2d7e6cb83c496b30dbc7424b538ea62292331c22d07b20e1a1f3c37106e60f9c331823a969b579c7524b4ba08a0a548a44b29981e158c2aa8b289687497c106853696830d1c83c4b3f96922d042c68b4288bb1ffc22e4b3d8ffe191a1a6c7fd069926164c281a6914b22941df4acd959a592259cc199047507de30f969483db07dc0f6823a966b02a44264b318c620842581d191066247fa387c70f28fd0f9e11d83e71f392bee450838695b7075485c4acd865a0cf47fb82a12375229e3f088a71ea129c6538844e95935b1c94c83be954f05e42a78aa18ffa20144068d04947b499418f8173034d269e51e89a694e704ccb3a4a71a7721b22530d207052e44d24f0c55113c220147624a3d867a0cb48db4811900a20344088d04942f3b4418f4a0d876a4eaa503c88314ce2a6a4a6c157269d030e061894c93e34094b309227092a48c24f7c0a314b5122633e83e5091225c24e5c1571395266e4cd8cd2935f1d9c3b490be9337266c6bb841d17fd266e2098411184125ce12689f092cf37d436d82f29287250c4a38d0d072e33f24a6cc2d186e0e8c613494395420e2c1d18d44921b10c41a48dd2919b548c2ef40a18142285a454cba1111921d606380c110b520a64a694408f9304a44ac45b38b661f2459245b388222d8a28dc51b1f76125c7d9451b8932127485444a38b66128c28d48018e764b423f5c2d31661190e7318c96840f190c6138f8b1859080e10384d304051fa658f839517991f262098b32813f0f9404f46378e9618da3d5c66907ed1e6619e91d88e5b54047558f708b6747542d98ffa8e5300ec6ee46d3846a3bda357c22713360812321c64318da102c62643a98da60ea43578b8887530ea41d08d748ddf1e54215469795b6104c34b46d98c8e1e62369c9471a1a0ebc5b446af87462eba34bcb0307f22bea326c15103d2001401646438832104c621459f8b22369a2c4d62d23ad09e62c982788af33f3c2b185551709136e39487370c0d10262c78f8887ef185c6888270874f29bc4d7898e8703461419891d886d3311c6268bbb119a31021acca071cae2e3c1fd8b8285f7) (q (ReplayFast.packedGroup 6 0x11140ae843508561e540e385d312ea0bb4aff40a5834e00a40cc850105b637d422280a5035f22dc0518f5a814b1404025802902ba06640ad825705b604046fa8445035e37dc27a82b7014a134417c90a70fc20a1c0e583ec85f3189439787750ede3782143d0a716f21f8483940a5829a056c35a8a29196a1b1c17c85a31342137c14380a50962269429a46c78772057492f8ac115b211ac74c95f885f305340cc815d05f207344dc8cf907db190cafc42f992f6071c1f684b50452429a15bca4714dd06be21a842b0386578c5db8dd3077e2a9417c85bb16f1069e01481990a0204046fa8df7088a05cc17480a3034e42c452d8a8e834f00a40ae81991bea11140808173176e0b64015804b034e06bc27a8480835f17ac2fa8f772bf23a645d7846a834f00a40ae81991bea1114080817305b200ac0518975077e13d424081af0bee0f8c4ab4173a7c60bcc18a95f28053095c0d394c90096013c28084f509fe4ce40b983bb2d9200a44ed8985014e37d415b82b30d8e1c34268853f0e761cf434f470d99f217e45fc8cd08d8f0d4438e843082e7095c0d3817727ea3e54a64804b009e140451e801713b62614053817309a214fc7cb86251836047a0b9c04b04ae013c99581a702e605dc51e801713b6261405384df0b46162c67c84ff27ea3e54a648501077e37d445b82b705d20acc8bc8c530c861c343638a8f2c9126164ed81a702ea05cc9fa94c9130a293425c8e76947b10d438e8aa5077d070e21583dd0386071c1ec8e5b284d281e40287fb22b90ffe1ff8a908aaf342c16785f8835f0a0ca588556814b02942be81ae937f47bc87481d72129110e2218a3b1fa622aa38cc7192d0d012e088804a93135424a5b8755265d213e5a9845f092a2992025c04b0031020672884130822309203fc3d71876564a025c84f0102012c03f8988934f37dc11d498985b62922427c10d13111b1e6df8f8d25ca1274363884e9313012c3a3c1570b7a3f9a2abc4812bfd0fa616d802c85133fd41989046817f155c4c484930e8d01be6878f891a4d012e27f8289009614bc0ad84cd137e1f94086810102ba14a40d0814d0332095c2808df7098e0fa44d38a3d115632d45bb80bf140e13d403740bf817e2b125bbc6230e4a573c1d84ac5a4960cf490b40bf8c9202fcb6388831d320ec451fd3e3098102fe32480bf19a2244608c8fd69157028c48843e988d632d41f480a30f3511ae1c48cf1193e3e2464c43e99bee32d40518a69039a0fa45478a3f11562b142358c4c947f28fc90b82d124912a3e2e98660947f192489783b9175e11ac6df49a78512012c0ae815b029a14bc294810d137e040412b8df7098e13343f28017034206644d38a3f16ee1e6c65a8467096e30144d98a8e980b119c25b8a8f0b0217d48538aa719a11e6ea60933f05821e6c2c04a3f821a040428084f5147e01be2cf8ac5002e32d40378e90958b0ee494c84a080df32d4201806f15923a64b8c91a0947f281c24e8fad1d320b4c80b4a3da53e304a503cbe12936193c66e49bf8202012c0ad84cd02ba14bc1448257048126267f990448e8f48f419891aa8aaf124424e8ff1066240ba120cdf71bea388c21584c70f2a071c12096c1077d13e66788fd6848326fc21a842b1ed6312c0e18e5b05e5012e086804a80ab102c20b8556809713e412b811127ea012c9958a3b29923e5414485011312133412086490c46573c0ff86610ba601543c38a9b1942327464a8c990b921d1c21e882b25061a8c27a8c9a848313e412082570222069c9fa804b002e4cac51d828909fe26f42658a3f0a72100c1068dad2e2a2b324c4c4f90482095c08893f500964cac51d94c91f2a0a2428089890c4607fc39284cd00aa2a6c27f89bd09962ebc9e4896d1a5e1eb469585551a412626266846a89f30eec120825702224fd4025932b1476532428096c9099a11ac27f8cd088d732d42018e728483095c08893f500964cac51d94c91f2a0e24144850108d6192431195cf03fe1c94b6486610ba60ec402a8787054a2a6c6218c27189231145dd942d04821fbc2aa88d90c06310462389450d461e5427c89891a3511ae235811100960a249fa8257034e05cc9958a3b29923e541df8a3d184e30bc5038555106e30ca51ed3f5265628ec1df90a7034e05d40b994c91f2a30145038a9b105e28f456285f7090e1302602cc43188a2eec20885550982311c41b8f0c88d7095c08883bb180902fe61a8c36809711ac1dd825702224cac28096c9183e308c8558d1d00960ec412e80be9a3b044423583bb0a025b2460f8c2304ae069c16d8a3f88d228fa611c25704be308c12b93f5265628eca648403130613fc2668cd105a6528260fc11108d60eec60f4c23809602744ed4c1f84ae3016a6484ff2a512d4e7619634941f09bcb18906e9303411419f8fc888d7095c08881a702ea4fd49958a3b1f2a0a2428083bf086a10ac41787951a3a11ac3118e2888d737d416c802b11063d441d88c4b056a11ac4ca4855886a10ac2dd87952d811f7e40587de9077158450747198526450a144c533051204440d542898a5a14cc1448e17051214b4299825700fe020406282db13a5167ea4d8c1e8513044414444c19e1e12742499206851314cc12b81a702ea0a243938735077228f429688650a4e5b1c3ba87771b5e11a4260859f09ea) (ReplayFast.packedGroup 6 0x4532566c4cd234d2aee55d930a81cf26d407348538a02214a564c0432a56286449388a28fbf1f7c20d841518851f7e5dd840f177d110e682844283db1f940f692590fbd2b161e39585078926ce11781bb13652af63ca9276939f308410546098186326c4a38ae9193218244e747e782e61f9a548c6230e4929ce7b88a72950b15fc25e820494e7392c10248a5a0a64b02421c96f05f9205e2788b968e1b59dc9604209841206f43864803959e1f723d2c0751d4d1c6601c87a504d9189ea869431108518265748079184d17ceb43829f0e3117b6372810b0601155e163915a8217044400c85eb0c3e189c372810b0be6044434e84ff14e637d407083b70c4a220c40184bb09aa1344192802901da17b4304851b102e0bcc2ab88a517423a2c5428270914b13fc01486931c9657e479385631335155e2ab86931c9622922abd64f0aad205e9368817116e012c5a84a7389fe13d426885f30c4e189401483c520f22cda50bcfd703b60e7a3f4cc73082231fa2f9c1110be60062205c40d08160e7a2f9c0290216189c31281110c3e0f1c1de90a7110634dc2f7c43502c3069cafc410bae9e1b4431386250626042a0afc205069e0822085d74f0d3a13d425d815f09a2189c312861f0be617bc2f685eb1bee094c01483c7077a429c9f4816103fa042a0b0c74f04a608b411781bf1c4e28dc2368df504160a0c0b0472380520ef2368c1110031121e11781bf090d0f9e1f38a168d2320c431087bf0d221b4455e87228d8f0b6c3b88f7b05ee10b22f8c7e528d65b02236c80f0d8d0eb60148300873f11b458f802906022ee41cf8bd10be211b458f802915ae1fa45ec882d13fe13cc5e9439f97a211b458f838907260e7c5e68bcb14e60eb45ee4a738e9e5cb469284508fd32f442f8846d163e00a456b85b509ee2f7c5e78bd28be311b458f802914e62b5a236c46d0ac62f62236c46d0aba2f52236c46d09fe2b5a236c18709fa01dc2788bdb17a62f447b285f108da4e243f44a7380f22ee240fc825103e339a371c6e30989296e2b18b5a949b3a4c8454a49a8d6334a158c669056119ce3398306948f412c1649058947b20bc50186951fa9282e69383a1175927ee01485012c49214e66080290a02214c65549f993f22f146448c750a2a37424fcc9f90b26163c63d8515190527e65e08bc90a2a09e24f0c08b00311b9e3bc86e70cc1208e2ce85151046176c402958a92f313141b989fa84db00e413642d784be216c16082bf05ae25e24edc60722c23dc2199c333293127662c59390934317041054087802a0074043498580ba03aa4abc0631765229e24c88a6915711ec65c48a7891640aa145c37705152296afc82cf0a350c464fc82cf1df10bee0868747114a13fc1ae96530622583c4de80292c7e0becb2448a589ea13fc0148343166e1d1a3f0d33f09bd1d1e01483c481f700a407d410ba7122de207ec0290092031407e810b13ed09261248b69048e3432386c01702a11b8e33e82be8b0f005c7a890a714062b62040c0811af2107460142498492093c5b0441186e2071c11d4401ab76330212bc25708022fc41fc8bfa880310142088d4686cf0d9cb0b858687ff10042068cae829b1b8c1ff814d15211b1e7ce83868d6b485c24e9012813f1c2c04f84c487d72e5c1f545fb9922331228bccf90a06297c3ee44f983d62ce21bfc37f21a25012243ce2705e511ae3158dec888b185c9ec8290888718f424343ed9a3e2f1a1c6c0952dc50be68c88fed091e464a143c5fb0be61972135ce7b053e2d4a12bccbb17a60fec658424188be38dc24d8b52840f0e7c1c68ca6838f028c1f18f731f3900a6088810d0e8e00a20d3ce99034d070e39789bc8053043401441af98fe047a0d3cbaf1e85056e60c8434805304440148018814b117c71b848f14c901a614991408097116c1638d0a8053044427f802900d2066428080a5009637ecb13404b814a00a40cc804b02ba056c03485170a0237d456480e1088a14ac2928515035e070cb0b81c7077e499440b81a6838f13d412b93891cfe1aec22195f9040e3a6416584f8838700a40ae819902b601a40528df501c21114564852b035e145429282570a0211741a69697077e070c13584430761070e014815d02b601a456485250a5606640528df501c211140d7834d2d2e516435d88a4835f0b64015843503861f44b6283be829b32bc2008bd0814b012c014815d00d206640528df51592111429285150a0213d426f90b12e650296025802902ba056c0a680690332095c2808df515920384222852b0a4a145412087e5014a22dc45581a7959a081cafc40a580520664025815d02b6053403485171bea0b640158ac90a5618ac4b7825701c21494120850107623b54222804b04ae13d426f86451372278203eca0b2d2d01a628081a70052066416d8df5088a06bc01481a7014a140433082db1bea37dc14387770ee242c40a6815b00d254dc26889d9114e28a2034c4f50052069c05285010cc2012c16d8df51bee0a1c0cc84450eee26f403485a30396137c539853480d300a40d380a50a021984025825705b637d46fb8287196a066422283b903fe49943bb90b1029a056c0ae97332aa6185c03e96d900d20f242358e9918a241fc58190830916458a03ec18701da57fc01681c70c860d642ff846b066201f4b6d42878332)))) (q (q (ReplayFast.packedGroup 6 0x2d6a3a1c04715991b564058a528147140405140d185b609cc06888311f091b3e02480c90ceb07cc6fb8a1c81f737dc07d464d896e1d0a2ffc0490c99161e486843489131efc3e043599be21b3a118c79304610be66fb882884bf201c24442578b663c9a0d7c2590b3a176a0c2c1571459042e34e894f109228f2051c4ff0222042c268811f0fd206bc1a681850146530c12b4185835e047c3f481850b0e006436a802905f1095e08f81af0fd20d3400c81850b0e1b54014825704be0be66e391a90789097e0d7811f0fd206142c380190052028c562962884af1fa40c284cd2bf10616a8d81af00320e2408f87a30daa2cac3f483250cea313c014825f0c9219843ae83b7132a174c41781ff03ee1c943e287950912276c27a8e271b8e530c00d835d030a5c8c29482f92b962c8c12b856311722d3c5bd840516490be62ff82f906b23a2ca7945ff92da15644a9895511ce224c17c85ff14561d8480541858052044c0c247e98cea392c36a8b5f283e564ca7487e896bf19d436a951b0052097c17480190216047c5d4905d132a0f1236ad51b00521b546fa82e900320ef41e3874f17521fa236acb7904be06bc3f4869d1b9e1b5425d8675270608942688c1b19fa13340c1951b005200641e3882f1dd91b566fa951b005219d412f82e905ca1b541c383c7105e34dc3ca8dc7004625623f4c10b023d1f7e6e88bc4881b1f7c6368c4d081a2f220d7c1110c4a00a433a825f023e1cbc00c81af05d22d7a0d7c675270600646748625023e546c0d78707068e044c3f44bcd85d237d25dcc69d0f1e341250ac8050ffa1a54ae344858a9e1534320848490e7091c20688731429274e12889d29503002c09f43cf86b6079c1e7429b8536440c24c8497177126d627494b6853712dc88484cb221a133488984cf20b60a6c5408444853726d45118fcd0c460a6c14a8725219126d64da8bd094db139429094ca936b26d425b9108936b133488989b50522222493f82d3222218445e649b5936a3f340888bce888b0254148844514d92f3e4da8fcd22220a5c43f90c8888b199c16987190b2211125e5c61111f249fc44989351cc2193c96249b5936a133488949b5899e416c88882d30c160a84736888924fe2f3a14dc6e522260a6c8678669179626d47e686bf05924c3a14dc9b51f9a1bac888829b2e0612548834bd1899e416a5e5cbcb136a0a847e649b5936a018c8838bd1099a288c88889b500c2432414b8063220e18bc02886110d7e444c5ed905b0072227416982110cd2199c16c8bd897b726d40319107099e2f424dac9b5220e290c5e84bd9a19e53548844bd580865a7a5e9c2d3182126d651191110a0226d424b910297a3440c511848d22212f2e3759110978301849584bb99f9a288c88847538ba60062073c11101cd0a6e14d8bb920b50a6e8648bcb006a0a6c730888924fe18445e091130ea62f3e25b9109179b199c04a8719088a12ac265859122192f2e5dc905b05a6444c5e0c4cd0ea52ee626787538936440a23dc47b2e4517de2fb82db0ea652c43c283209767082c1cf4173a7c60c54b53817285870b0cb4640d78b26035a28cc519100a20343408810975f376ca02496792ce0c021e5c03b07952e0601f8e028d2318943488b808327064c5d78d13194a0fe46834baf8f46325c20384131a0121d616d8874888306fcaad8b91005209440df84410086228a5d0c2e71be92e4616d8b38930f4b1404a950e8fb70b6c3ed898691630a7c76f44ed96a629942468e36846f1bac458823709da1af617486bc96f31c8c00c4b7780520f1a1f3c70b07cd2da655f894696c32ff461540e38c0e25bc071483980524b7c41c8300851720143fe89c305152d6e3fe837314cd2a86550854a9673055c4649716963f1b4c6ed8384961701845214b0382223f942808b0322f61264249916d1f0e45ca581c49d1fc92ba63bb866095af07541cf4acf80e20062566c063010910fe088969e826f0a4c66d41338266448409b8295052e3fdc51191ba826f10fc44888e7026e28ac8d34137959a04dc8de8acf0c2e10fc4468937111249fc25b84cb235e46dc04a92890e321644b714137899a04dc8d3843f1122239c095443f887e46ec57481111fee2b5c8438291237a1bac0fb849323592ba656b908705225d3c8de4ad7887e05648dd443f887e2b3c24b91a6959f133c84382d3099a46f221fc611087e09b48d38acd899e421a11dc061123904ce09991bb0476288c7fb423b8476421c5c881330dd646ea11dc13315ae46ea09bc4d5210d04ce6fa82e5229a08ec8438ae902663fdc6fa82e5229a0b64736888924fa257409b91ae847704cc7fb82a10c2237d4172914d058e09b4444927d159e2b348de4137893612dc8d341338c2237d4172914d05d60b647748b1f05922c0c0999087126249f444489350522193c6f1413380c209740218b0b020a35040cd81a3157604dc099823a96072c7c0308df505ca453416c918f16064ac258fd75123792c0e0218045210e437419b8964959b126c56640fb81f632b20a4c02902921fe2574c2c909aa46f256bcad715b246f4169803505ca2b3c8a6889b24fa024c42b8889016a01e41484ad7a9ca2b648de803501da0b4c56b80b510a249f46fa8acf85b20b945674ad7812a024c56b91ae95b318ec36f962695af289c8a64acf9262) (q (ReplayFast.packedGroup 6 0x2f6608384791e76056472182d32bb23aa414a8c1082b32f640ac8f9e97b311e479d849b020d11e623c84cf1c8511e65ec8f9f0c4611e408385cb1dca23e43758725112652347544bd985a6041c2e58e6d111249fc7728479896e3dd2083ce05022238140838e430c2e172c23c8f9f01ce3cec5ec84b92cb63dd25ecc0e71e76041c34184df16da122c7ac4633866e39a223cc1071c86125c79d84cb096e3e4c7ba8445052e21fc7544107820e12f47ba41078086041c2e585c70b92199c25288f111d65a7c48e8f5900a2018423c86331d512f460888bd09607024c04a8b0297a30e2400c4bcf84965a920f8c04303e21d4a5e6c2d1058a55b25e1cc0d1491229e87f849122010f461e88497114d0f461e88493092240821e8c3d124452ee600284829753141c5f54b7f800a3df25bdc5c11ed52de61b8810896d714043304b5f8d0a4eba323d4330c8e1f02377c6ef0fc92d6e1698a46941f25845074b45803651ac97c4b31a25241848609127028a44aa377c6ef0fb925567e589551f7922c656d86a880d33b7c458806896470a4c14f914695b70a4c14f9066943b37dc50e4ac99bee2ee240ecdf710391e0e6fb8782821737dc08547c19bee1f0255ccdf7157125a66fb8968846f37dc11b47db9bee1f6a348cdf70d212aee6fb8aba954f37dc5fb40a19bee0282221cdf7088511b66fb846c954337dc5504a499bee29224bccdf712f110466fb841087cf37dc1f341c79bee071a04fcdf7013d0f6e6fb83da951f37dc54747979bee1e5a2ffcdf70bfd28ee6fb8aa684bf37dc12f4a399bee3e72349cdf70d2528966fb8fd2940f37dc5034a139bee44620f7cdf703dd19de6fb8676940337dc6f349f79bee3dea4bbcdf7175125c66fb8a2481ff37dc07f49599bee25da457cdf71c31228e6fb8cc690d737dc5f345499bee1522084cdf7021121266fb8a12817737dc05d42319bee08c2002cdf700091f866fb8a008c7b37dc31e47c99bee27da338cdf70ce11e766fb89708aa737dc2a9477d9bee2562384cdf70e111c0e6fb87028ec337dc45747539bee228a38fcdf710d51c2e6fb88488dd337dc385412f9bee04ba366cdf70e3d1b166fb86c48ba737dc2e944dd9bee1372263cdf7098d04966fb8124898b37dc2624679836a1b322fdcdf71a29173e21781f688a351bc28a96788883304487043a5864e0cdc86d90d5091a435a0fecdf709be02942bf863903f90c667b887e085ef30b49ba8c32826304c49b741dd88a250bc9bc83b9005207742fd88b3074a1dcc0d58df7010e0c844ac863f03fd07760ee83b90e9e00a417b877d06010bdea17874f00520b6c9b082f683bb4de418c8441285e0ee416d8733074a18ec2e7860712de19e49f581dd264d0e961dc874f00520e922e7cdf70c761e742e742f785ee0c02220c3b90e9e1ba422094bf1a491ba62288a3908591b1e220842c88a31b1c22846e3850a37d227ccbf909f11b1e9bc834b0bf71d3c1dc80291c9913e61cf82f19c1e17ea094cdf70ea5038e6fb834f1742038c56483bf078e13e45db8a3a81c737dc1a7838f01c61b1c18080290e465aacac78b5116d6098c0f140e39bee04a41a2876105e21de45e686e318ee174c3e480e306e21f4a071cdf70ef20d142e987c90f2a37dc1a281290ec2038c3e48c39013d0bc61a281290ec22b2417886e8959b3efc14a906a8dd30d141df42f19bee0dc420880a127060b9c17886e91d7d2b260cf83c6958b18445984ab79bee094455b45b18e9a51ba12dc25b0b61294e6fb8ac8927b011c21f4539899614e20fbca3d21de133c49e90f9147a43bc82881f701ce3f120fbc071127a43e451e90ef03ee3c443758a9083ef28f487781f7099643da0fbca3d21de07dc56690fa927b28f487781f721f6192449e8d1114a643dc5629051159b111425b90f2958b28f426790ee94a728f426590ee927b28f4877893d03ee43ec26784b70996414487990f7088a0a5c43f90c2947b125c87c848b21e228f47e2893d2d3e010c82894f709c207dc87d8b6d21e63b9493f88e1265928f651e849b21f128f6375893d06011b8e6fb928105ca006c14586e2927b04447e2893d093243ba49eca3d021a41440888fc5006203b40fb90fb096e132c87990f70cce3cc4428885924fe24f46f9927b21ea149c14d4a3d821a41440fb82d321f51b7e6db8c0883ef133487781f7092e43e20fbc6df0b723f1426690ef03ee123c8784a2da0a20cdc844460f809a183a4eac4f513a90bc66fb82f10dc5287611781c101751e0e42487828f1b1e3486049db90223e6a4aac1d7207d253e280802916890bee280866105f5243648681d903ae4282486cadb242d20a626f84f3172d1156088969f15f900be22a802e903b0dd46dc480b9f021a1440e939c81cb202c0728d2e90170b441698fb08fd332243f3c5631691113e227832508561f9cae587e8889f1f9cae5844f0fd335240148b7f18b60eac088807b1ff1113e68187e717e6352421887e900522dfc6998395089d1fa63a78faa8fcf2fcc1c48d49089f00a45bf8c5b047a14046ae844f11b2251452084f51aa51f1662a8f508f83181c3c786710fc50b76b959299063d038e16e8bc2804b009407144458c2e111235ec6790d7903f66fb80fc81d303a43f3425f8ff6097a14cc029053102666fb80988abf37dc2af4761901a) (ReplayFast.packedGroup 6 0x13f42578d7c836f13f416d80350a56084c2e585c70b8a13cc6c28a33036e188428e8639154106de2e285cb09e600d429582130b8e3614a608d53096628cc94c8d3d0a022c1c16d86bf0976000408183330c2a4cb44718937257e06dc51d89db172a011403b933f1b9906de01a85cb0b8a55e439987371a2e36340db8d8e89ef172c2e385c90b8a364427b8d7a8667000424b8f9885bf00d4459925f0b96171c2e485c50a56530494c8d9109e235ea000c103000200d4299852d096e133429383330a4a0b7a199c5c70b8a3d8c72f96ef1eb90b7e7378f6f06663e3a000c103006a165479682df1e66188437587251d0e000479296f111ea23c448b88eb0c1a3c8431c86590ee61db42bb8f370b3219c428940018dd63cb401a800109f619cc79b44fb89f60b6c11944fb8dd600d431087251d0e198431c8f210c1a23b444980350eee3bc41698293236908ce37580350c4219643bb87730eda19dc11940018fee085410f87ed1e12076c25d8f3709f60b543d8891b122e216444989390002177c67f829085bf165408182df1e6e12746ef8f2d09223c8403184bb1e4a0ccc72e8e528b431fec22842df8b2a3cb408180350b8e17242e286830cea241448b84fb0b2e3c240e781d71ca614ac1aa8f290a1e38e424e8491022a3b3c6ef8f21168616840b395d905be06849f946758206172c44788f51dca3c9414882971d0e57642488f208b3300d42e385c50f461f5c2cc81db1e11168608185771e6d110e31287cb0d2a1efc22145958b2a134479b4595820612e42bbcf250a4b172c772927f126a23e444988590fee085410f87ed0c2e0b4c1488a7719fe4b1212ac5a10382095410244fb8b8e17140ed87b10b31041e2998034820700d40818e09020e14cc70f4107820e122c712410789f638d424b84991c7636f4020810689f7040c70482138a6200d208fc6ff024636ea081c11f1c3e00fc0818e35092e38ec08f8e1f007e12642458dbd020e389208fc0350a4e38bcb75890311e612dc71596f5099a3902083c0350c422db471583c31456390436e81068207134425c8e41078638aa01ac2130a4a047c7208103006a13ec71785211c6a5b9c25b8e2a89f7084c29284fb1c1200d42e39297120623cc109811f0a4a390408184b72dea38aa27dc213023e14947208103006a13ec717852f252a38d2292c4cf020513ee294810389f6126408144fb806a084c70f811f1e6e13ec292410389f6084c08f80350206387c79b85259e5a5b9c25e8f248a1b017c02e86748207149427d811f02063e3c02083c3097a3d8a081c525023e00d42bb803f020637fc021848b0a1915de292811f006a15dc7378dff047600247518f0305260ce450f4577806a0104081452589f6010429241038c32040a292c0350c32084c08f8e411c6a040e38681028a1b10fc7aa43c387865bd227dc213023e00d426984b91c82387c71596f511ea49fc48288e12542382428696f888f33f0419f8a9c842700d427d861308f200ec9d092c117b2239448b810304263d7425c8f78842711e401a84fb0c262f642ca82130972149472f42138076184c96088e5122e040c474889311c249f49638213064a0cc47898edd25b215dc1e48ee11d79165601a84fb08f200ec30992c111d2224c7e044bf9b4a2c3c67f8c7c88f313ec01a8595097e12dc2658815027211e240ac595097e12dc40a85291cbd11e67b18e5f020611e47e04815897e165427d8035102a3d742868903122a040c2658f62902b12dc25fc5951e4a13ec01a84bf1e524a5425c8f2c897f12e479687ad0206246c48b8919112624e44a992c7042612fc15583251e123ac42bb8ece8b2b00d427d85cb1dca23d448b8103102a3cb424f80ab023e171c2e28cf90b7a168c2d78da9182e361427984f50b2a335240ac4cb0b963b9447a8917020624142868f790b963b9447c88931f8214a4732460d8b961724aba45958d0a02bc58a4333812a172c2e396e9066513ee08f84fb1e6e12dc7b78095023e13ec79b80350b96171c25388f5120a245c2868f830a5239bc19985211f1d13ee08f80350c32125c5ec8f991ede12b62458f5516da12646ff44a58a2a35f20ecc4ad1e49047e0ec811f099a135401a85ed09a2129430c8bd91c6a125c71d86dd020e28aa252c5ed0b8e171470f8e531e5a5bc447c88f51126245c2ca87a300721834799849d092213ec6ef84a51de204444ab460d8dba42c434f44a59e422f6c71241d9899a12ec26a80351c563c9440a85ed092e3da436e9694823f133425d84d5006a171c2e281d917ba00d426a84bb099a047c30681d917b22f7a199c5c70b8a5bb20ecc5cb0b8e171470f8e2b09a24a8471a88e111ca22b493f8917095a129c25285971c22023c33281d90582386c1e483d70666385208fcbe71c3e38ac71d861f0dba13449508e35020f2384472927f122e12b40838e110f46047a5f3c5c70b8a2f9c5eecf2509a24a847b18bdd11c92f9e5ed8bdf8b8e171426896f12e023cb25eec1d72dfd2f6e30c8bd9ac3e5bc240ac61900764b04470927f2de2122c7a0448f9022522223cc893123505660ed83ca820f171c2e28594806b00d47d184cd1e76041c7ba84d51c865bc493f8814820f00d425d8fa2806b041c23c8f3b006a123c7ac403582b2390c1698107006a172c5ec8f751dca4a4447c80792e0d))) (q (ReplayFast.packedGroup 6 0xa32075c0eb097a08dc21380eb267e1c1c214832100460c7445987d90d1e273c11384eb036e0dec4b340eb846e10a421387cd0f8603ac4bc83010e0e09847d240eb8e0e08dc2148427063a0c840bd801d004609140f782bb036e0e1417682ef09e603aa15dc237084e1c1c214832100460c740bd824503de095413082858e6e376a12ac2e70575091611b842711661c1c21487d90642005400e826113a611c400c42378e6e0c0441885bf157a08dcb4c9514846f16fc1808831157a22cc56a97470e0e0984a1987c10e5e091451c8251078e08da122c347046f1b8c1c242338f7e1f2c10f84c50fae005c4bf8df4843f5d3c3ea87d709aa082c38080170f7e1cbc10f86910a6604441e8422985b200ac4b7422185d2574210ac3bd050a0ec2109cabd0e5900060009346840f000494141df800208820eec001125d0766000892c83ab000444341b78f9a1f0c26241af84a2028416b41758f2a0c3209bc05f26c9030e1cd80c3026e07741038c2d071630a209bcc2719320e6c061839303ba325208fca3310210456575802916a9041e1508fc28207031c06085ff15f614dc96c813507ca28a201ac3e7153500060ba8001023e040c08380350b92171430e81151bf218840d78dd7031e1bac39282151b921d7409b890b0ad106be08a8175000200d42f18df882eb125c0834001823e39e4000411f836e04546f293ab036e047c77a81151bca000408384971e9e08ec7468103027217242e2891d289205d44c682930352096463a411f836e041c24b8f4f0bc600d208ac499020f06dc0008107099e3c82083c1d50002041c73c8dde820f07540818001006a00cc24e8f330c72041c3bb8ef1066e0a7426a823705b63cdc7589631111249fc11981d8820f00d437582148207000408a8103022a00d4083852b04263ca40ef88f5120a047c0d7421389a6000208ac035022a14ac000810d045206dc72c8bd5000104560db8001022a396410982450436095424b8e6a84ab06dc72c863916da5c4472f96c700820f0c9b98e6e848b0454114c4991b85086e0319606842b188431c8658822b126410a81150082000425e84d51bd60f0c6ff411585b60004024855f036e00042e585c70b9212f451588e124fe2404287800b022a129c01680631e8108560008049036e3d146f7811100c6157c16d8975010906de0ea80010916077c47888eb0c1a06dc7434213821a00020efc00109aa12f479b96f51e4907562678000836f124c11d8dde835f0b7c7674103899e394a000c2130972084c0d780010206125c24584991cd639645b68dc2820706dc0ef851d035e06dc0ef825509fa13c400081030fee172c2e48c071ac607546bf41df836e13f427882150426000408187f70b96171c40b8d651b0e077c0eac1d509f5077e0008103265a239448b85c70b8a165c0ef8ebc842b084c10a84bb066508561098001097612b2109c10304265bc493f88e114560002109c213035e000408185c70b8a3d8c72f81d70b2e245c4728a2a842716bc0dbc5c70b8a084c0db8c170b96361408184f5161e02bc66a42138b46084c28081b70206172c2e284f30dbd084e0008463006a085410993d3095e13d426f82db0c4a281c1b3944f0b0208bc6e387050d6613bc10f85150fe6086c2e485c51aaa5bf45848d9901d2510c679421f8c4a1f2c34a863d0c0d084e10a81b70206172c2e28c091b1608a425d8213059a129410f8d6684530004231803509be281c2528580842b08542e585c509ea332210fc5cb0b8a06dc60487f329821fbc6a942158002118c01a85c90b8a141425784df199a281c9f34213835e040c73781d71f1d06de0d78035036e13cc10984d1041608549fe8306842b00d410981af09a2082c3eb83f50d0606dc27987150fee1fcc2e387ed0b8a36946d487b512d625147c08cd4842716f40db84f509e6000423187f70b8e085410f87ed0b8a137c25784be836f06dc2e385c50b9636146be81af0002118c25c85150a6d06de2e385c50b9636140e08d7d0b56580a0d7c213035e06dc01a85310a5616042c18805045a51bc6be84f3140e08a2109c1af036e040c01a85cb0b8e17242e28ab10a5636446c284f50452189410996c702ba4cbc27295a50e7e203423e8442842700d431285c70b8a2c3c29585c91b22172c6c28ba500ee159c6d387272e4611ec23e89b719aa4d941638dcc835f00d42e585c70b92084c27881af0a5635ec99787fd2ac906be10981b7006a14c42958a4b035d084e27880350a6214ac109851d09fa0fea109c0350a56172c2e385c9172635ec6b2929904260e5469d42138b96171c01a8d65036e1fdc10a822909fa1a0cb158d86836f084c01a85c70b8a14ac0db84b3048a13dc274972309ca152c2a68805045a16146d38567174913de10980350a5606dc25982450b9617146c592991a7a00042828d670b9617140148b95072a1fdc10a84970c0509162e585c709ee13a428e8d8709fe2c1412285db2aca08945c996ad0ace3622122c7f70b96171c10f87fd106e4cbc6c482451725147641187fd0b4113de2a58c5d0a9912ce25983fb80021fdc2e585c70b9213c46bd8d7f1ac653046a884f7295a301c1fd84fb892e4ef227bc5c90b96171c6bd94c11aa21fdc3fd8833106e4d546c18d81180e0ff432544b38b8e17242e28d7d095e36420dbc1b709ee) (q (ReplayFast.packedGroup 6 0x227441e85e90d861b0402b80590dfa1be400042458a5a0444122808a869b185c1698718848b02ac4f282d3073d051609f811110fe039c08384cb096e00ec0a2803b006e02ac08e86f505a60cfc7b38b3103ae26fc318888523c505160558a8905a611e209fc03b027e041c26691ed099612dc8f891e7067e051209fc03b099a47b408e80370a5a47c425b81d723ce15b447b8867122604fc2b1859682f749fc53f84730a82150c27095092119056601b81d70489041e5679009099600ec8f98159099a47e430b80e7022221fc1b3810682b312dc8f44107899e426408381d70e31041e84c844b05a60a648fc403b820e00ec26590e08077041c01d84d121d500ee083834d02f643a424d839b020e05647e1811102f643a4333848d21c6022c01d8ee509c21914a84878d145e3dfc44e403b80762f2a0bdc6eb0b723f0c231838482b312e4872410782f6041c1c590e307820f0c7e1815916da137a1e1c10707090f0608390e121d20f0424d8fc287830e2c871817b209e041c870839b078205640bd810709bd0f06aec878d18210e2e083848b21c1041e0bd904f21ce13348758107088a12dc8724107820e1bac1e04107a1d20e2c08343c18c461c9407389a887370b4c1cd90ea81074afc041893082f7043426790e10932122c7e18bd521c505660ac817b01ce438414c83c12195056656c81588783187425d84d51bea439482782d9012a19b416382af22e2226a0bdc78d099a0f020acc38f2196056426a904e82b343a430884d121ce0b1c049806104ba1334870815921be0f0c34e86950fa21f1c2fd82ed02f50f0e16380931cd20f2c19284d687831354827844107370b1c14c90ca871743ac26590e7096e4394088887f0f1a11121c2c49921c10d36269904e85731b1c21a421f8bfa08b411a884d12d20ae41f8420985b61cac39e86aa82eb07044d340f181e22f448cf40f181e217043978389105e200c10485012d5605d2104c82f0fba200c16d8997060103c61c4838501e2170421496bb043e08244be80c12c21087ea19821f06990826008801b0cae174205ec253286e005c05e820904150e161c4843716b90df641380cf179d034e11180d286cf44c48fb4313a2360a5c8c5429981465d3a113c8332751086e1a18a66835f00a41e383bd0e9e0dd44bb8a3682cb247c49188c310c253141ea40ff89fe03fa05ac0ed160602d207fd6470a021af49b080ff021a04040898635100e1ffc40681110052589ca2481ff21625a141138019196a34b414c8b510e4656c428a818308da059207fc1af021a140436894490eee37d4b42964705d203fc10d829996e600a45a8953d062605962cf81648437044422f84991c6d03fe28086bd26c206bc0808113100e00a407f872303fe204c1b8822d27662dec50241af8c6a1404b1341658d42203432480290a0213fc9b081af19822d5c66e8f89282a0e841c4885317ea059465041af873e566449d8cbf16aa4ef4ae58603072a0e844cd838919523cd464f401f843608ec36d8043003e14040d78087186106be28081fd013a010c16d808b010e2e8442d8299035e284c551401f89a6133c00f88350a020b6c36d821b0086022c50c891d0192216c4c6805d04a21b3c4d38a1d0a79086e375801f099e0f42081c79d06b9007e27984d3099e140416d8103003e086c397836707762f5459c85ee86e71b6c2624367a9c65cc400c421b8eee53dc00c401f89e60b6c744865529ee3df4b8c95e10032004400e874d077614fc59c801f09b9040e27981030dd63a22081c735099e13cc3228501043600643b7883509a61ddc39786db098a0b6c6fa85ef02060ef2199c4352bf10c8624b849d0a8d0c7618e8499092e410a18ed22f093a408a18bca5b19c10c365f290af09263eea177cb3707810b7e7de82d11f610b5e02e84ee85774c2c09b936500ba1b3a146c5390a750a1630b8a870f5a22a212ac88f0bce211a11bc03d046d091647b88510401035e51080d71626163c58c4237950e2244436888912020cfc2ee92970b224a72110c2210efa008c12a8a2483fb0274a3841758cc21cbc3f28301022213d4089810d00523dac41787dd02ea42c411b83190a2e0ec40fe801b1efa3d4cb6c42378602044c08890b115220ec453980e30031083e95c8808836f00a41a3820e81ff1ddc1e340158fb21f5c3e18ecb0e0e0d2c0db94d12ac21f643eb8b43002a00a41e080fe836f1cdc14281b706fa0dcc383834b2ac21f5c11b80ff002908de1428707069606dc1be83732ac208dc07fc0ff003108de3eb82370fb20d2cad483d7050a06dc1bd837d06e6278432f80192e72091488b42859bea09844bf424589da030a09ac4f3060104b66b585611ad900561a5801501d610aa00ac34b048a0c5c39783bf046e091400a8135025a0f5c3e687c30e5e0074375801908e216d4279848511463344074cb530922299200ac24507ae18a413080152d5612dc282851901d22752122c6290e0e098414288430e0e0d2c18f83d70c52098412242858e0e0d2c18f83d70c5209843558245836e12dc6ed4237846e1c1c1a580eb0ff20c7c12283d705fa1f343e18bed04c2136c4bf84bd0d01091611b87cd04c209140db85cd0d5a136a122c0eb046e1fe4130870706960c7c1eb84bd050908de383834b01d61fe419042278c421c2c32e417b9386) (ReplayFast.packedGroup 6 0x259cb65809d0b7e084c17a8ecb178503be431829501dd084ea198ad50426259a1b4d6ab06d11106af68d0c86d3316caee8c46860f1cec0b1842906b90b5e19b8335147905260608aa304a207a40a487da858b010c0fe8dab0a1a00b2155d0bb058e45fa130c5f50bd62cf46f642258e9619548b24197905e280c2624137832e04da10fd05324a2039c01e803920a6494482b8491127a41520c0c1a7086a00d2085c74f0ba1006e00d8011124e0414a9586cc80db087c34c8e7b0dca089410f82c5099a3b4c163915900da112c183852b097619948ab9155025623bc6f9406d9cf60b142668ed3043e0894163915900da125c2ab406d8976455404a970911ca24fc470927f0dca01b48ab8df31cfa19948a5851304c21f1c3e8810a80db12ec8aa927f055619942fe84ab095206042b584e10dee5484036914a8557187c28987a30f8e1f44155870b2b5a452a0c0c4bb22aa49fc30e84530dca12ac25485e90ad6138431681810eba196a0c0c61d14361c6c19887a3229641cca8b806d869206043a8957300da3df2162ce7b099a39ec112821f1da6187401d82c722b250f4474885903ae00e437284bb060203b458180b2844b134473d421f9cf6134473d906d099a087c84984bb211e025c336853f044a2384472893f24fe12ac25482d71e2a15ac27090910e22545c1629089069206044d6875085af422c84c861908a641f437b85e90c5a27a484590990c32539c3ae9373024d0896515908a843f12ec84786e509a21334849908b058a187402090890fae41ccb0b92c111c249fc78a90910a5600ec10f907d0696558452887510d260c0210fc0410c3a4b04474886f065e046c0a18187275633da027c0c7009d02de4109713216d0216b3d82c5059e41da02fc1390b16075c5d9403580be011c95884cd05ae00d426780850116068c3668527127a139450c887f010e18a429685330416295c25b821f002e141436d86ed0e06191c05b88050ede1604250847a816f1b643cb81cc806b017c0048035010b00a49d5403580be24f416b8a57099a011c00b93ab148621fc50c808710b6068c02e86cd043e141435f86db0dda119c4de828d099e132c01a95bd044a02ecb5e8359016e19941ae8947107631a4042909e844b133416b821f099e0a3423385050dda1b6c25b887f127a295c00b85150f2e089431b8440844b017c49e82d7043e141436d887f14ae1bb400b84670f2e132c25b93d1051a145426684cf2b7a1c24521805d2756068c01a89bd0d7e1b341528e270bea11bc1b482252d02298424890a288df08ac506875a844b0da4b40967118d2293c52a421f89fa16e205bd67f1861017e08882d714ae017c3c08533000207dc0c7852d043e21943a18f1b1e5e11c4b008d97099e082c05b843d03ae2c8210fc2d714ae017c3c0852d0c5214cc267820b000207dc78d84cd002e141435f94e3132a199443f8f01016e02140eb83371775021644e921880bf133402f852f0a661f9416b8a5715ba14a402380171486006c031806114f23c046388c8f18f211bc90592090f5a481202fc2d714ae011c02f806308f2044429389890109017e02384cd05ae295c23c86290a4e14b410f92b100be0184780952909fe5c94045421f802e29e400d80171d4e12142a58aa1044a2014a198e9d043e0d5a16bc0472c8e12dc16b447b98d254a2092c9890e8500b600b935b013a07a40f98ab5005a237c173812488f30d7c56e878116d1050653a8a86816f288c8509089053e184405b85330a4e07dc516909d031e050205bd0a121121da485287811c7a428405b8473893a3ec205bc71506be011485084912136018c05b8a9888870ee49d54081810215844cd4441996a334221ec1f7066e582221dd1a108730b448d142d7a562018c16b41718356005c0b88043154510de0fb8f23092e46920e2c1c528e90fee0c78ac287e3010423243e79a2e27cc69341f583d607d44d343c384b253221e0c59d0a390e6e128815729910e2e0bc92f4870b4c949a7436b905e140a18fcba30aaa2ec218dcaaf04150a065ad8a47058e4332122c5011f0d08de73a8a8683bf04143f0414f829e08120eec31b0e1e0c7a0e9c375076100d61928035157d07467df82a1217d06ce16487aa83030d24a814081810232f20bdd0d90a0905164d195a70ee23afa09fcb61298e30aa08bcf891985041e0d981df11960f5202cc43d087210ec6984021845e1aba00ac54f0a9606047be400d8e821b2a001c5091bc5000626584cf000600ec01e8001022221fc07384cd1162425c5599093212208dc08384b7211e0084444954d04de29ec73d8325065e41f400a8707001a0f5cab089ed08e100862b6817a800700ec000811110fe039c2668527020e0cfc0018021111e24fc26790930f5a049c2ac4021867e00f496b8a0f0d52294c7804003899a133c84b4001807601642938107067e186c29080ab022221fc07384cd00060b4c7e088891122223c445889510da24fc4208021151a075c0e989bf1dfa44ac2f98c590c6233bc3dd85590ca6045c37986f10f4e1b0400081dd00ae22fc1b5828080070cfc01b91f513d647c44b081d71122124443691e10006061c3a14059807600dc055811110fe039c09f81450a5a12dc1228a8903ae07440e989bf0c2e0b4c22c811d1dfa44ac2f991e30c62553433380951112))))) (q (q (q (ReplayFast.packedGroup 6 0x32841c8814e82eb01dc5ab82db2b3e14543aa8f4d0a6a12c426d416f80ee2d5c06582db02ca0e7c2c78cd72b3e28cca9e875509b505962dc839a819701dc5ab8ce502ca162c2c9858d073e032c66b416582ca3304200941482cb05941c4814e82cb01dc5ab8251030901de34480772976059203bc39f00ee3394660840102de32ac1ca87b319ba05d497688d512a2236c468887d0b2216dc5f588790e2a141c09c828c82df01dc672839f19824bb446d88d10306066467185b102dd066603b8ce5073e33042b283af19ba0f0494c8c0f19ad05d61e08cd682df4a645d48cd680ef0e7c03b816519823284398882f02de337413a89e719ae0e24204416f84b60c020b2c56719c5053e7c48cc080ef01dc66e839f19820e847c4858f19ae09d42b28ce280ef0e7c11e825b19822bb41d0840b088e01dc46d846f10c6514a09fc527039104d69d58018825b00a40cf819905f104563e993b281e722dc65a40cd821a03040fd80170bfe133c55681f303d2055c0ef83d0815b1b9431b4021854240da007c3b507760e240ab8251005204545c880710336021c0f88021001e158412780ad1a9a56947c493290646162c46d8307019624946b094af1ab502b601483bb049e09440ab81f1010e01c41da80ad1602569419183071af2101c3c585bd019635c4a57947b1246059443082cd01e502b60ab83b504a24b2401481f1010e0eec1c48f890b1602b4ad28323060e2c6c2c68b11019707041c540ad87124ca446988c311b6218c7c4858b07f20eec014815700e21fd407980ab0416568c2148df501960c044b386b1054a05d49fb947c801f055c128802903e220e400782f5162e35d46af824b07f2111c46d8863099204d46c6400f82ae0944038802903e200842a08059010e20e40668c671a9234d432895a506460c1ca9f8d77001e06c40dc8d6f0b4e0e2a007c839151600a457f81cf0f16101c0568897001e0a8a056c85f118e4f54079400f84ee0994133878b080e1d1445d895b0ed61c5c09682a907aa232c46188c510c623444b181d901e602b4169800f1c7e533c483891b0cd6165c2888574825b0c240b79366819b055c1288071005207c401092c9104e00a4128815703e2021c03888392b4a0c8c183812d027e32245728e2118b6112404489ff11a608640668c6f11860f5461e82a5062904b61838827143207c403882db0ca204b44c98af50d2e2be458c874508921e2c46b88d3042e225c4ad88c306120c2c151876b04ce099438a835d04460aa41ea93f703622c3c36685a7029d05d6065821925b60bca096c827049623fc4ff8e130196086446d88d311b2269c43188c3128a070407982d3058e0b3c364812d1aba13cc6a9412d87aa4fdc3c58da880430c9441c8251005204b40ba80210ab60b246b58d5511b6234c47f83f910c6230c06580f3134e0b1c0e093f71b21008641c80291b3635d46a28d5f04960fe422388d711b6234c45d8863118600841b680f71b6609cc06582190f164b6c4b3412d8aaa15840968d3f1aae093c586932907f21fd446d80cb0432087449289a707a607041818d95060e2e0a164c55b1ad6092c7094175962e156c584411582ae20e4128802919a256941cd92c9010e07c41918307107233441cd807102f20944014818702ea04546708cbf196602242d683fd0f16086406780cd11a6332464988c325b60c520bac81f0ac2330c5778ce7196e50549e3858d019605d466c41f1804e07c4a4242ab85560b241699074895f17e419a84a2849f093c1268b0087d75ccc1f5441785a2428a02fc0ab00bd0ffe20b83fe8837106c4d842f19caa0bc2256c22d103912ae3a5878288a708b42294247884e091a1b5c72f06d503ae11980ea8953041455d41c7845e071a253c5eb0bed12965528854893f1a54564447d88c6229223dc2cd0c4d11e659189ea88df0e844394453837a26ca225c82f10050fb614b8ac486ff05dc1bf439d8d7224aa111c10514a5071e11181c686cf0d9c14f8ed8852700ec14f829321890d0688a966685eb0d0417a96a9190d0d061ce82f5986e0bd42ea834116e2323c5e383ed19161404573840592e6519c10c89df12410fb61a08c8f05ea2f1c1218c36868330dc20285d50682322c17a8bc70896162c1f693d114624f4c24f8c7108a62b9c014958c88a702bc9df88fb15e5112e17a8bc7138231aa202c2f5178e317c61b840518d6112c57380292c81112e2ea834105ea4db42c583ed0f26114c257844b0b01114e07685d50a090d062808ae705ea2f1c61b80af0682320433c8c6a8683140457382f5178e30dc05784f318e22bcc43088d90d3620c43c985a90fc60fd444f8c6a85eb0d0417a8c8a86831afc1a0830088971454a944441805258fa1a0c0292c850bd62808ae705ea0d045a3439d89fa321a1b4c69b0a050d0627e8563190d0bd66358a091192055c12881a907122ce4038882d13fe13cc63842df80722fba121c41d0486164c3428b5f0fe24e5a13ac74d0b49091e68c850101d63ce207ac6a5048e0d0430188db092203d212cc45f1cf6062c1404213878e0efc12c860481df0b7c16982cf202d00861ce945106060c1c681836d04e6055c2df80ed05b620c41b4827519d61ac42208c9f04960fe422388db11a6230c07780212b46259c69182a527ed03be13980ed0a820d8405580ef0196) (ReplayFast.packedGroup 6 0x99c26784b7099a044428080ed0136528405890431f7a40d404a817d06520c94144836f0e4505f645b845e809b01340bdc34f0f9102c626684cf0506026c0af80310222528413384b701da0a8492692450c3602540bd81cf0166214493e838f16a646040588d3926320c9419882d907922d648dc417b899a026c15084cf0222528427f80292b3237d41728b530539057e15090bc8137133c26681110a022a4404d8fbd052a41a204dc2670506004c28082871f0e2a445b586e701fe132c26784b7099a13fc088802901da057c81f9047206a40b47ed95690c36115c04a805b0202044c0bd822d034a25547e58b2901360cfc6fe938902fa405c08d821b1fe906960268529098e40ec1a284d91fe905ee2668111099640fc26784ff00525af4aff8b2912aa076c0268849069e405a0afc2830026140454884cb099a069414a91448027188c280865d050e07fc5b5877115221b9c07f84cb099e12dc27f811102be08c40bd820b002609d652483b08463094c0b180dd08da1c8a0afc253045a4c9492e815f009a038c3698722834b03fc1418b6b0ba61e1c26684ff0052069413a807b164a2e240ac858f04622e1a13ac0290a0259b20d2c02909fe56643248a7109fe00a4280807b165e2eb40eb81db272e06942aa8bb5174e09d45cf429d8052140403b86c9129617647854283899a0444280828323ea2a44b1c8501099a0a0c8fa8f870cc213fc014829d0a525c8c0f1429d8222133426584b7099e425c14191f50a02401c23486230cba03fc8f884ff005200ec0bd81d7031a2c72141c4cd04ce19240ba8111099a11da133c4cd0222099c8038151093a47d2133c50115d2044426684f504ce5284322828320861244816428389ea133408894a10c8a0a84249923a84cf00a427f82f503c6149c133427785a6117c1c7965684e707dc0c680ee84cf4a644e4426580520bec1e3425d80da096e1ee933e8247048c187424f820a0b12125cc890ac615545a496c718f5034662a96970c460342119c3ef017908761a7804e842b29ec3b4843a82772ffc09d8d0c83db10bc3218afc817b10bc05e41e58a46153a087c10f23b9054e1a4860e816f02dc0a941af888a079207dc82f01f5065e0438753143207320b0c10d196905665c78b4f04862c920a8ca230bc600620a6d4330d89051e08e815881a3097431d878f0d4e1c944fb95c901a1047e0fa81ec8207040c1df40fb9c021dfc81c819718a9033618f856314c502f63218034809f033409680fa80972bf4a5b95f88057492c82084952471005eba785010146012c1d886bb0052005c1e284ff2be9005e00b85010146012c1d8802927560edc936802b151e13341e8402b8a02028c02583b100562844853402b940e21aa00bc5010146012c6fa802b002e00a41e3821512e2013a054c14d0f2a069a027c029009e14040518df500960854b1383b1077a0ddc1e3802b27563d442668160809f1404051804b076237d4015802909a2013c1de82830179013e01584d1018a5842025c02b00961404268804f0bda5702027c23308b9012e01595371bea0bb401493ab00965924051810d09a20b2c50b8982809754dc350802b00524eac051850107121a0c27f959900960434042849d0621012e06f962b185900ae28084d10056028c1d88101035e0d441a78868805708746fa82ed05b200ac6a583c90a021ffc4068a012a6e1a841fa80292756028c1c48683099a012c03b8147185a3c2c32786b71306408482282ad11325c22025c501099a08746fa82ed2c8e1ffc4068a012a6e201c01493ab0146012c3b088831d7500ae280866f005617b434f402b8a02087401493ab04a637d416c802b05da040426884cd0ffe203450080a3084e10a41de83c7097602a408f801102a2013a08fc02b00523bcc3698afb023e2dba10ec0c5101a54dc6a5821d1bea0bb433187230e8e5574595421d9a96201c05180291bd20fcc5b98b7907790866180872f0dd61b942df90a725a1085e2de820527c256f20fdc10503f905ee31c8453040a36d40bd41f19f4e127482b41df996a53b20ecc0cd26b507262c9840481bf072418040dd84a608bc06e80df02a208120e4c4ff129e158c64241b98e921c4a0d8c4a928e1066633e89ee830b06640c2419f86fe536a0ccc2d318c1059e2389365154e059a0c2c18501ce4934248893d247d06169198a23092e49320bad4a302df1e0417a41658c2e3f620a7c3251a9d047e0fa832a819700a42808dd8816f0a7c14e8fba80ef0eb45ab80770aba333a03bc07716ae02dc0658157073e14a4297932f2d8e4a643fe8ce319564ea466e811f02ea3302065c07716ae0594660839f019601dc5ab85b519ba047c7c48389029e52fc2b08ce2823f02dc03b8b5705b6163c66b8467023e567a065c0b700ee2d5c0658cdd14da24f41e140b780ee2d5c0148aed02de337441c839f047e16d41e08ce519ae06d42c88cc10802208405b85d70e2a04e45b14175872e3e220b7c07716ae059406585bb073e05bc065817519ae06d40cc871d0272061434e87e507ea55dc43b88d5113e33020c2c07716ae05e40a78551019617540148aed05b6061416d85f50d2a2aa43f2881907ea175c660419982de032c397873b19c6328466083a31f1106164558504829f032c16d87fd100a20343ac874d0eaa127c6558ce32b8e)) (q (ReplayFast.packedGroup 6 0x133c27f811100522e740f88563031a263c21a8fb0809b005400980250162013426784cd09ea13fc0888029051a015c03e80dd0a8227e44c186450619015e267801502221b44928828d0162034400980250eba11a402684b7099a14042e98771048a1de40ff90b101661544ad393890a2a368c0b4808f0e460a9419281910f46070c3ca82bd07ea016416c80572c62223c49f85592166124c7df4057816614542a085d30f0e04442808245152219243ae8389099e13d40148acd0ab2254c49f89091232015c2b480b50b1e2e1c5be87ef174d02d60148501165e2c9445c8b2680af158c2e987870a022a4401484ff2b32133c25b811101da166c227807b020e3ed47d48fb700ae138c06d40b3822214040ff87790ee22a4402684cf099a13fc01481e3159a1eb4066836b0386147c0118274802b004c01280b108d21b4402684cb099e12dc26684f509fe044401485010a6614a40598a910ee200540f18acd0f5a03340e18153069e302c57d8722816701f485380dd0b0204645ce89830ac61f7c1254013804a02c4368804d099e133427f8111005202cc05a85330a52058c3918013253201f406e40b581661b4408880250162013426584cf099a13d427f80290a024c944e680b5002601f406e874d0aa219144c180df17c21a146448563167d037606681e30f5a074205ac4cf04a602c439a80b481671b4401284cb0222133c7dc80130137127485c40258162119c23486d10712132c26784cd09ea13fc08880290136094c06e80b301c614cc29481630e46004c94c807d004a15e406681e31df64d047c4840f22e9038e267809b0996082c1fa86d101660e2402684ff002603d407182d305ed03d626584cf099a13fc088802903c63f5c1c782ab16a102ce02684ff005202cc05dc2d316a102d63978216804b429c0fa837511424ce41b88261037200946fa40b381361b44059852902c64a6439140b381621d3427a81550222026c2338469009a132c26784b7099a13fc076932513ae2734b56855108fe149c32282450c0e2aac332831b064a0b4c20c93dd17c21eb40108b4a813702c423486d10996133c25b84cd09ea13fc0888029016614cc2f1876f0eea149c39a872f016a026c78297232b623e6c59a863d027e461c5ce859f015209ca04dcb290136076c0eb93d10b9d02d605880b30e5e1c9c39a85270da21dd43b780290bc614cc38a846708d20e2402684cb099e12dc27a84ff0a0202ec05a85791652208420a955f0f6623544a890b70f6e1e1c4358581045236145d28da501ea33d205ac0ed016902ee05880b30e5e1c9c39a85270da21dd43b780290bc614cc234804d0996133c25b84f509fe03b406680b59e0a5c8cad882dd166a18f48c380a91332106490740b3816211a436884cd09fe00a406880b3016a1de40be8145019a0dac0e18101022602ec0bd41458da214041228467028905f63688501216207fc0588779048a1dc406885d308ce11a426784b709ea1e8c0be8015091e368c9c4852903221c8a0bec7a30da2044428090b103fe2a4401484ff08d2132c2bc8b2903c610549e48101022605f40bdc17b051905f60898101099612dc29480bb27a2371205ac0b101a202cc36881110712013426584cf096e133427f8029214e05f4283852924a2069410d85791652078c4878fd7071e0aac58180b510a249fcb719031093a490a10dc1a501621b441c484cb09fe00a43a6845101c6086c2b18b1d0f662cea10dcbc52312319a0d2c0b1099a01f427f8029019a1fa4071c6d1016211a426584cf096e13d40888fd702261914071417d8162429c266807d022211a426584ff00520a340be80cd1222092a0bec6d1099613fc08880290202044c3e48345069e05f408c96ad1fae08b41f78bbd0d6905f62bc8b2903c6105477d40d181fe220a059c6d1022202c42338469009a132c26784b7099a13d427f80290202044c06880b30ba61de40be8b2903c6076c0eb821b051a1f241a781c3034a25b210dc52901760a6c3c981a58f5a03320bec4670da214040598245028b013423480ed028a4e240be41918f42027c1ef835c816713fc26684b709960134058811100521404076807d214e02cc2a0874d08a22e7416181910a9e14a44fc864f00f640cc4c0841883231b44234804d01da060c426817d8e46023c192823881a300a428086450e4a034485380b301c75af46d182e5095902ce594809b019a075c2c087ad0a520a6a058c6d1016213fc014948b25321d1a058c4cd022214a4293826481372ca40668b9d0b2616442ae8d90809b2f4426684f509fe04440148501009a1d7404d866101620f14a50836f166d02c6280804d0eba026c33084cd0ca247d204dc04d0eba13fc220404d809a1274059804d0a02026c06f8267099e12dc266802901da493485e92450c3629f421c86c90162252c46e8d6903222cea059c09b050613fc014864900265664058c50101be13fc0148a71152e2cea026c5010136037c14182670996133c25b84cd09fe044401480ed208e3ef481a861b1d023fa453e80ef1bea013417486490026038cacc895514e22efa026c4cd0222410c26780ed1f7a12dc81a90470c3629f40778e811fd20254ab484cb00520404089838f1fb618c46fa82d9016202cc0e7804d12a902c64288857112a224413e8a0f06c20c94391409b8506) (q (ReplayFast.packedGroup 6 0x28e172836480eb13cc03a409b82ae0e1203fc305245a126c910407d8c223a52037c43d066a0cec01d4059a42e487490890a12c92111202bc61b0281013630d81648097119c65c402980263b94a3292c48027012c02c84ff005213d43688057009601f49a280130136013403786d107123e242c580c509be4cfc02c850116ee3dac62a8f510dce0ec434580a480fb013403786d107123e242c5804b0136016405986d109ea012c02c84ff0052015e0db82ef0e5e012a026c4f500de012c04d80130a0201f403b804d0b7601fc0588075021a044c02b8cf914f6028c12d8bb88163026c0098111175604343f5407f809616ec04d8059002601fc417872f1d961c8c0528f6b0f221e546fa823506ea0c6417940a58136012c27a805900261bbc3ee8253018a040426f811f150901f627a804b0136016400985bb00fa01fc417872f1d963dac39186ef0f221e546fa8253018a0c6407084df0a2e0bcc1ba89b880fb012c2dd84f50136016400984ff00523f8403e860129160434051c4df00da028c518933e8147137c5cb806c80fb00a427f80590136012c7f085bb09ea004c417872f1d96112c37787910f2a031418c806d109601f45aa406f8096026c02c801309fe00a403780a309ea16ec05280fd1816137c05a8fe10b7632fc058806d0be22e5c99f8d751462156c6b540b589fe012c2dd80a30136016401480b101671f942528b7681631cbc67d40a589fe01bc0148b8900b2028c09d8d0d191a026c0fb84a507522ddc01d40a3809604342df802901e2094c27f806f197e026c02c801309ea4d1426f933f014601b4058820480df0294014856309ea2d3c025809b00b2004c2dd806f01e256fc0628cf91b6a0974058c57f1d960f1a052c0290ac62d3c025809b00b2004c07e8cf9014601be2b0806f1719028e02c80fd09ea012c04d80130222094c9a2933f014a09040b081eb16fd01be25281c2809b016427f80290a02282a025cbd1009601bc0268501005202c42b18b8a809b13fc280804d1ae501be051858b00b2012c0d384ff0a024dd4037804d183901be01484ff0096566402c81a7088e236c43e80a30b164dd4037804d09fe00a42808bad1b62106c2d18da4814713d402c804b034e10d4086809b002613fc01484df014602cc1cf8cbf198a164c06d40b382260404086809b00b200a453d83bd02c2029c5cb879b267e10442be857b07dd028e009809b021a137c27a8059009610d40518a7b00b210d404d8161016a4202051c02909fe012c2808077073e01343d983168097043404d80132a961b4425c84f50166004c28080a3298615fc0e081bd2e6613ac2fa8a8f0095028e01484ff0196040402c8a3701462d42065c10d00de026c00985bd09be032c92e86d1045a13d4089810d013601640098111005237d41e383bd016a060c5dc80a5230e0ba4094886b017d032e02c81130202026c51b880f267e0582059c113021a01641fa81930b7a4d02037c10d0da20164280802901be01bc37084f5013613fc08880e316d61dc407f8a8f0e4602d473f80cb01661a2c0f1807b01c9038e03780df00260444169851a81bb069c0df819280df037402c84ff0052092428084f501da038c0378f89275e1a8c68440ed87ce3432071c0590052026c00981110ac60c745b294f50bc654f206fc05909fe00a43e740dd8026026c8eb81110932401a06dc5632bdd03461598a488197040404d80590a0228dc0798386816b044c080809b00b200a41de8371082228dc0b040b3820201642808a37230e074a051c183077901fe5bb805980b21cec03f409b8222005c00c407f8da2016403f8013069e1c7203fc6d1002e26f402cc501013601dc03f84ff1b62016460e841d00522eb411e8d73104249a446d88d111ae21c406f83ab0026044403d855d1b32028c0598d43076e56442188ff8816708f40b5819502721cd429d85070a2a2fac6d240a389fe032a04dc07f00b2013627f80290a02266c27a809b009a1a8c051864f233a278c9de8b2c814730cc3428c88809b0134664409b89ea13fc4cd80292b32026c41592692cce236435189452afe31ba04dc4ff13360444014850118ce2ffc65f8b890c9e01ec04d80a32c2e1344b139015207a10c426a80d12d1d026e27f8c6700522e2403d84f51ace1a8c3278d77197e2ffc4cd81110a02405c821843101fe198409487870f3e5a3c405407f8136016406d80b3048601fa059c501016a02cc60040b5805213fcacc84f5016a01fe2b1807e816b1a1405a409b8136016406e80290ac6095c5c7889f11b213d44a28a411731037601487e681b7036c0148a5a81b701641cf850100ee519c2c9892911ba4bb461684f51976193c1e640d1a7a253c425d85871d66096205ac0d1016a0e7c20989bb0ac62c9a068ca5b01a2158c2d940d19376158c5cc40b58b2610541a040b3805202c62b18158813700a42808563176901fe27f80290a02095c5978bad28122e2a03ec6490ac6151465f4059822200640b180132b7e16f4783405789fe140403b89fb00d901366c586851b1d00961ad81e71c6201fa00ac56b2d1609e42c78bc880270b6c26584cf022200940098fb9002a091424990ac802b00942658111099e004c04d8fb88027004c01280b10da2132c26784b70222005402685e30e6a1cbc02b93d10c8610bc23990a080af) (ReplayFast.packedGroup 6 0x3b2460840538a66014a027c0c907123c7426a84cd23fa187403290a104da2244473804e819300d40228454816b068c55c83e31471028605091c7002e1c540fb803523fa516c21d84d3011502861c481f7006a47f4009945b2ea2487421d808581423b22027c61d287a4282004c04f0012098c19280c3238d013e7348a1f0132021421d8017009d0266082809880cb0a64042405395ba05ba016d0a10272487421d802d096e2f4c8fe402d8522223449b889110ae222493f86170072484422280950cce3cc41008ee5258a1a34b71823f036a1a8c0f0887b24f100161278013099e4d6c01681f303d200142fc404f871e3c02024c417013a0c940298049009e471c19383392332487c55a81c724be05fc084935b0d9e03ac9c1806502163a72029c325082e07dc7918337067e071c8e3921f0e0e014ca6e810880a70cdc8e380b522720cfc90f8263064a133c02991fc816b0dbc20140538d06134c90b83f111c2225448080b505b212f4908808d202a014c13f827b0bca0d84705820d242902d6535809d117a0afc17e886b1ebe3a72016c049005902ce78e9649002e48741c78ec8811f005c90e84cf23fa010425e9211182253acb2486bf116d023609c801303fa0284046808f1cd102860fe91c700221c849428f00811b004c0fe81cf008604e421f808d143e023e1928f23038e267c9d5408d808628ac474886f11c249fc020861504c602345c096e3023604742b59199242a545c1a387508117487490b801308c6487c3d680410116459c0ec853e811b002c04792c30191022e107846480fb59242948119147d015e280807c804b093469492ea8023022c16d801100860522008c5bd13c900360458011004a023437586e516a603d441a80a1001a02cc05a8057066e03840c380f081431bac012808d0dca2d4c07a84f30022022c2808157008a04dc0ce87812e3a028407e82b5085503b684282d3237100960458011004a04040798501010e286407f80b501da041a079c501010e28643728157008a06743a983dd01e60732083c06b06b6079c61f410181fe02d4375808d02021d94372826b05e90406012808d0dca061207fc0252381028605080fd2706312c16040fd814226144ac40258022022c280802501ea03f450c82db008e2a8c55240fd8a0203b4043802501ea1cd4b0086eb01be022c4c680b509fa0a7c1d28a5881eb0034076806b0169009600880ed016a0d5403585010a620114b4f8533011a038416d86e5044a269426f867f004901f610c86c6804b023437286eb0a0203a4058852709e60492006c011001a0d5403e400d816a03d414f800d01da0234372850101fa0a6c140835b004a079c3b286b1010e0bd441a879c81fb057404540f5801a0234375808b0dca057402b40f3886220c42814057a0ae0b4c887400d81c21bac3728139001a0b4c23c807d0dca05d2006c13901da023407086eb016a1b9456d80f320ce003403e8139064a41ac1e7876500ae4192079c6e50dd6023455980b501c22b6c66d888b10821afc07986310ed2194a079c6e50dd6023455980b501c22b6c66d889110da00f407683250022022c0c38b5301e63a8484240f382720c941a583cf070642d203ec01106960c9404680e10dd602d4045818701e21b9435f829300fa2acc824904d20ae18c41b187690766194c460893280fb1b9435f82d30072431c03e910e81e31b9401e80f105a611e40798ced0236451c1fd814306c6178498340f38dca1afc88f807d237103c601e86e50d7e2b6c55994ff0236417c842807d8c621da403e40ed8116038400886e527e603b49b5834b069220143fe80f104a2571c0ad40f1811605dc070801101da4dac1a481a881db038404593f30ffa4dac00880b30dd61b94070808b116a023416d84ed008e119c25b8b1e81670f5c95a83d70441004604680e10dd6022c3728011116a02cc06540e38582259a008c08d0dd603b4023801101be03c2008c08d0dca03b465a86ed008a011c00886eb016a01ac07180ca81e31b9406540ed8a025a7c372808d01661bac06540e386ae097c27988a2819710ec24b849113ba0b4c91240b3806a022c37584fd0dca02cc0ab85330a5e1e043f280808167023437286ed0db600d407086eb09fa140416d84cb09e6082c05986290a4e1c0c092864703023c6c04040b386be02ca046c4cf0446032c04680e101161b9437588b5179a2bf2065c50101962864a3840cb8446022c128808d0a02026405a84fd0196038c037801f128603962b0894681c707740dd82028197022c128808d0a0202641ab835f0e0e032c402947f12d208bc10140cb8a0202641af83570116094410486ed098a2b04101408d80861404046809d01950386030891d0a0221fc28080e100c20b9450c8f3e81c31b9437580b0816b02d406dc5010132010c0458a19044605c406440b580da1b9453d8501143251ac53486ed098a036c6fa82e701c602d47258a15176d02d637580b501c2022a071c6eb016a036c045843107ba038638f8001222d037eb9894e281b701b404581570dca29ec06f800101b5037e0458e4b2ab5036e372806d0cfe552a065c08b018b055c16d8aa2816b140450c86e51cf629eca35806309e61bb445140b38dde0602045c50101150096012835e816338dc24b8b52814b0d4c02740998576055c09b809928e1)))) (q (q (ReplayFast.packedGroup 6 0x2114022852b033e02448e882d90dfe3fba041c889111a49f449b8082817b12e48e940918c5e10fc8e6406d8002006401491d70f6200e400d8edb23aa09b4aab8891111e223442b88cf126e02e452e80910d864f1c210841f06761e6419683c9007622cc8c2401b80361354036401b9db6475c526858905a2010c127809d03f646fc01d81cf002207e400d838f01c20fa403482e7025e28948e89185065e565a045c8b103ae17ca000c0e50032039c0458781000214bc26784b7017a0bd408f81af023902f60738b0b0002133c297808b127a4eac25b81150cce0d9c2f987ad116206740858a4300ba269c0239447018a14a40ae84e527ba04fc19e8331044e00d418983d9017904fe073808b0f020ada08ad127052e4792072c019099a000429980e716161e04a51847905e900de0eb80370ebd036627e80e51a260364686811517c6072464c40e58b6a343409f80e4822b00cc08a8157002206aa046c2d30639005e09e813f002e1cbc38e834f0119005e03b872f0f02005c7a884cb18a904fe2dd8113011a005c397882f0ddd04f601481c282771b94716408d8b76023209cd71507d504de3728800825b055c096412b80522762001c2cd000504a61928bd6824f055c4e841258dca20a2090c617258e09549ee4115801e00ca06ec42d1bea0bac3e9405789e61212007c5bd001d00fe37584cb15f9003e00781570416013c3758114804f1bb41b9400f82ae09443758839001e0374027820500ae0efc0138df510621ac495484f31cfe0ada013c1570052094401f80270dd6037208ac00f01bb04541fa80dd133d0456090815704a210b40df820510ea07bc02b83bf085a1bb436d8df517420f6c17581148243055c1058121008600d422a412182ae4cac4cf406d853201b208fc9af024d047662c87690ece492a071c01522660712046c2db0119004e00980e280cb004c032405f85b6017a01fc013007d012e16d804a8233004c0cb411380260862088c01302cd043616d846a8107004c04140d78026035a085c013026d042616d8bae820f004c4b3410580261822043c013010d040616d86d881ff0b6c40840fd802611d207dc2db06b103e616d8dec81eb0b6c07c40f380262b2a078c2db134903ae009875281c3004c17e40d980262bc2064c01315bd031e0098ae08183004c57540b580262bba059c01315c902ae0098ad08153004c56940a5834e02a43f140a180120a84002408f9e56337a00ac015190609e463e408d8e5e03ea045c53300010216453848b092e4412005c8e9001604f203ec03515f901962418a2f0a0900a63728032801300248058029099a405a014c009201612dc807807d1f6201948098077000a182c341801301de00e42229649010a07dc7e38029130e0b9495b40858012402c25b900f00ca404c03e8fb1088a01dc78e96490d0603bc3338529202237cc47a927f120a24d42e1927b1fda048480c40658012132c805400980fa002403280ee801301f47d8807718223c74b248073002e002203ec4cf2bf201de375803280e7004c9cd406585320c4202fc80502da1e3a02cc83106d1014e37289bc809f16ec372804f0fca088c00c86e5009e133c3f2821d0e39013e6fa86e50a021ac400f804f014a014c0638059078e09444e887530476088c0a6848680b3007c02980c7009e140416d86e501823b0407582471062029435884cf0e0610a439c8f5f029a50cc56a87c106324be41ce8ab70789014e0a8804f0d62133c00f84f30e7614040d887f908ea20c41e383bf02ee0f4432288a3089a1e44253404f81b60062024c1770022253201fcd19084e03ac3f2403380260c02018c15f1f7900be3978c14805b08dc2f38284805332d402f4009800a126c05580ef00ee118c2798b9a800b00cc00291c7002e4874017803123fa0024050921f0156105c7348f230e0e4cb4471893711c249fc192802d242e185400993ab010e142c1e484b9107e48448b38029016a0b9c17f4009800a00248e3402d805a00ce01895f8805b00148e3803303ee002601891fd005e02ac00b8009005900ce00291c7002e487401780ab082e017a018c02f015600148e38017243a00d480a8031099612dc90b803316ea00fc90f86130f5a11ec8b384c12e06016201fc005238e005c01784cb242e12dc908803303ee00fc2939214807f02ac21d8146806700d401780ab000a471c00b807d005900be85084bd005e133c8fe402f800a471c00b921d2422004c01784d3011607640fb808d011e00148e38017243a00bc02484d30116484404680b3143d00be269802f03ee00148e38017014a022a017d21722ce00148e38017243a484478b803f08ca2384471927f126e391c13485710ade3b2493e80970c2a199ca7594390562257435187a901b249e41038949128223f497b88c3281a0b8ca5986fb005d00160278053006647f400281f7082e18ca027c00503ee0cdc029803323fa0e240098e69010a013a029c03323fa00140fb818f243a134426a90a1121a014c5c288e90255014e002803305ae47f2027c03323fa00140fb83891e3a1c82019c00503ee00d480a818b00660e2400981ab099a487426790a1099612dcade9217121a48444ce8ac70cce01cc02792150a4e487c3f287ad1665013e04a811d287637ca002c0c90712013c90e8f1d005a3c7402991fd000a) (q (ReplayFast.packedGroup 6 0x1bac27980df2e625424744886b2b3e297a017c6e50dd6162c04f801d003e137c00b80a709e620d401786451d120064435867b182a592405284f9068e04e2017c6eb07a2007637588350dca12dc2658067003a429c3bd87dd0e921d2c23380f90276381c6fa401d80ce00bc00e406780ce1bac00b80a1008a1cd409e8067003a1bac26584fd096e005c41a86e5214e1decb7d87490e9602b41dd8467027602cc54180cc81670b9498040ad8dd6005c03380450141019e00e822b00ce04f40c040678dd6029c521801d2756068c366805d106a08ac0cd84b7176e02a4033877a81531cbc3b783e0803b1bac053883513161e049998533110200649d5808708c2034cb0084350465005e37584fd003a12dc26580a9002e02b43c093330a4e1604058840d086a005401a86b48163004400c406580220192056c0ad0152005c00e86eb014e13cc41a84fd0162003c20680350013002424e80048163025c1de90a703c61c0c29382dd1cfd02b6054801d09fa02b429380b3002e02a415c40ad802e02a437580a7106a429c04b800f0869027e39787c480cf119c0564023803e00444e5401d803a1bac058801d0dd613cc1e887351d110076011801d00a31bac1e84023803a1bac9d58011008a005c15c8afc803b20d405384f30c8a01449d58019077a025c00b874f003a563c0098067201a1b52009c09f07ca19f4933929f0046004a033c4fd003e1b940ef401d8c8a120c741801d00ce1df41f2810680a313cc32286eb285e02e4a84933900a2005c206833281731bac27e96c72df62714106800f0a565bec397840d0a825b1c4fc8dbf057210da059c3bd2532078a058c22b1e3502a637584fd1e360eec4d581e2814f1ac46fa409d812a0274637837d18cd02764128f89152a033c631409ba04253ac81940998932127403c8c57245100860109246808b0fd4022405b87723d4a021c05b008648da04bcee3078d02560638f890165024e00f86e51ce1024600f86e5016101ce00f8073267d007e00f94472896007c008d3ab001e004200fc6eb003d013e0488014805b01ec03c80a8803f007c267802d0032134c27983c5078e0f445a08e7f1d0500b64fa80930032003c01683bb009e0202049c4f3099e0064007802d076a57e41e8834f24da4fd408380fd0dda0274a3588a2805b007c26980950032084c0938093030e013c29f84c3012e10d40fb8009000a0a8467686b503ee1b9435f80e302662a6c016919a812f263c2b08b4c812b04b400c4093803e049c0278019182a45a4267804f034e11342fc409180f2035a045c40d1b7d020e7a380d880e7072c25c812480db12740774065801e014443a809a80b71274248902880a3003c4a64045827a069a021c493207900ee32295e105e500a60228bc08037006c0038463003200a4022843f222d00a600d80290016001c23186e52ca200ec23e88e90086022c6084043807600649d58187288e001c01480410036010c4da95090bea1904acf84b4808721644378573150250a2005c00708c61b94b2880192756061c02080610c8a4ac4022803b021e15cc0eb847d00160f2a01ec4f30036001c02886450dca1afc020803d29d6010a028c0070082006c01b800680872b8c8fa403da3ca12348ed40378dca1afc608847929d60452014c01901b600ca003c0070037288c00c400780020064003908b0086006c8ea8099087e00ec8e6803d0476449402d87b907d9001e00080190052475c00d8edb000e0e3c8a880371be9001e0038019000200a48eb91cf0cce006c76d912500d209b41a680c9113a222411f889524fe37d477282d9294a139a003c0010032001c8a88df50052475c25e908b00363b6c01bc66901260b64157927d126a01cc95f4007800212f48458007144e3db403491bf0972474c0ed806c800f000400c802923ae006c76d91d5230a020c25e908b00720144022803b065e4b1c4488857006e454451394d5224a01a416c86310422001c25c92ad23a500de25e908b0052475c8c28051008a00ec19792c71122215c01b4051897a422c8c2802923ae006c76d91d5012a2224448888d24fa24dc04b805100d2289c4e391512c16067a028c09110ae225425e908b017200ec0289151006f00dc05e4051897a422c01c8a2729aa029c89282d90422529402891cd07d213a41cc975700c902e645684bd211602e416c94d522a219a406284591b4103168e8852b23b249ec05e40b9807225948a88a27267e029c89283c90422048c02880f523a1025e25e908b012a22248ea8091230a00a48eb8edb064a0cb41978381237e00ec29591d108b21bfc2f48b670cca45449c18e4b0e3e044204ac02923ae0a445e08068810700048c2801900363b6c8e78083211602548a8809701c200f40624097812e000484580190052475c00d8edb1112223493f80b9126e134c1cf91d31b825b8a070c271065e031604c803a8173000400c801b002249f44c8895c812b461476d824f03f600ec0e7801101c2046c19782e500d2372a041c001003200a48eb91cf0cce115c8c2801b1db647547778039012a020c8a880c511122244446927f10ae24dc772838d01723cc4962868d019e1e2411f80f70d861b04273885d03aa18bc37d85e8818b0a441c78068810700048c280190052475c00d8edb23aa020c14892c700d20cbc1c080610076) (ReplayFast.packedGroup 6 0x2cda000c00300020f1c09a40018016003c00183bf000a0ddc0008df50d622912005c0050002000c27e8019002218fc0068435085620c43ca87850d0e1d64668400780e2001c231801f0dca13cc00d84de800b0014000800309fa1b9435f86eb001601c4a238011001a004c23c8cd12ae62a7c0038041006e377446686650f4610cc51882e08027000c27e828e80170064002c07700060efc00084fd000a10d42158795004e1d6466880050002002c21a883109e6000c1df842b0f2a37d45f680270eb212040bb801f0dca03a49e18d588017000c1e340058006003c1e3400189e6002c3758001000613f400f86e5000a32d421d8df505ce005400980170eae1d64240802300fa01545374023800a007c372801d8dd601b421d40178dca007c65a802703324fcc55c806c802b007c37286eb08764eac03640058dd6000c27e8105018618041478013000a15846658cc3016a01e4012400599be323432880048027055c009400b8006002c4a384f30c8a000427e9389149d002e36d86ed00161c0c279864500021bac00184fd003e005c00a8377004e00741e886290a66132c39f9389008626843c98795098228d4651401d80021bac27986450016005c00a8377004e000c27e801f2756511c008806116165494244843702960e9a00ac06f0a66005200bc4f30c8a0004375836f06f60de401380170032007c3729447010e2c2ca31914e802f132c257807d066a445a005c4f30c8a000437580170996002c015836f157e005601484ae80171b943758017099618ac25c84f30c8a000400184fd0016014c00e92b3002a522c0cf82e502110076001894709fa0f1c2b0803f001e1b5a005c4f30c8a005c36d86ed00020dec00a808700161e143be401589960142005c00106f6009c1bc836f09e61bac00184fd00e24eac0088087001a002ca3180830029005e279864500021b6c37686eb003e1b943f2802306de0dec1bc80270072005c26f801d0cee511c0439463096900e637486e50fca13f400f8c65029e0f9496e8cb50162167a011c6e50fca13cc32286eb004600ae9298a9b2a4a02fa011c4f30006007c372801709be289c65a8104803b007c37286bf1d1627c42fc809315ee01fc3de92d6802f13f42798b0b0006251c32286eb003a005c20684c0802f005c2b0898e802b0054045401d8002000c27e801f0416055c29483c70f4a206a00bcb0b0141004e00f95bc80031bac00183bf09fa007c372800100d629ec147800300d620c427983bf09fa007c3728a7b1bea1ac45f480130252008c381839f002e002c172807102620ffc78e4017803e1b9453d912d1e0200f425c80a48003000c1df84fd003e1b9400082f5042a0622000c4f300060efc0098023034e01ac0008f008027000c1df81348007000c00e80110226073c00b86eb09e613f400f86e5002632d4015800f0076016c3228039062d00ae058801c80270074008801900261bac172806509e6191400e80110dca00ac57b4065906a029c14584c500060074375801f0996082c29990a68057005c001801d00221bac05084f30026191400f80650f5e1ec41e884cb041614cc0154065803a003c00982e5022613f401d83bd06de27f40664013800600740088113039e005c37580a7106a13f47e8800f007200ec04b83bd100a004cac780cc8077000c00e801f2c1d00e637294a12c92007c4c182d50d7e2a0c25c84cb2ca23a2c4c38099064240ca018c45f05422d4a001c6eb003a37d416c8011039e005c279801f0dca000ca5080310c8a0e3c57b884f096e132c03280f3206a3fa433682de8007007401d8011002e1bac27e801f00063f444c183bb06a25bec05d40038dd6007401d8011039e005c279801f0dca19141c78067109e12dc265806501e601a405b86bf0c2e00e4001808880d3007c372884f06a20d0c1a7821f00d1000e35f80390c2e000a034c01f0d7e185c03495710113261c7f24069803e1afc0018fad0365019e00f86e50d7e59447458af71a16000c22d403b803a004408980170dd6029c41a84f30572019c03482b900ce37d4322817300763f44083874d12be0ef411a80dc80d3007400886eb003e1b94427805a80cf0e3c8c380971fa1016e00e801109fa006402d83bc808b03046648ca919c232fc03c80cf07260222017c29f00090006322801f0dca29ec00580710002128a005c01f007a12e4005401d802e1bac00f86e50d7e007401780452ca23a2c0338fd71306528425c832105a6026404d40678dd6007402284f30c8a0f42022c01d0dd620d49d58087008a1e043bd96fb03421d2415340458dd6029c02284b900e2007400b8835003e1b9435f80672666003401e888109561a1c591806915b5019e05388350e5e01149d5801d0dd613cc3b7822b0886066c0d181e52a121ccc0f6810129b60bac0d380a915f90116a23802f003a005c37580a709e620d400f86e509be027c0338045015a4ccc52f822b0f3e07b2056c88110d61a1c2f94045a756007400f86e509be1bac033898d010e20d4056402f803a1bac41a801f0dca162c26f802f2756021c033898d008a02b6326810c808b00bc00e801f0dca1bac00b8835014e1afc0229333001a2204255868708f222c4034c0690e5219940784045803a007c372858b09be1bac04f802f00ce3054115804515f9019ea2393ab014e))) (q (ReplayFast.packedGroup 5 0x442dd8011000a004c00086e5026e37d4abc805e8023001400880490027001409a400f83061d64007855080230014000800b001a004c1cf80112b220bc4218802e80230014005800d000613f4668400f800a01d2005c005003100260028071001a13cc01e84b9003500160018005078a003c00480011bea0044a2380871616068c521804700ba041c075801506a2002c6258059039900560018005078a0044007800909fa00540408034802b16ec7a5800080230044372801f003a000c00283c5001e00041a8801500b210c4002801500020d3c00183c5265600243cf9558802b00446fa8003000a0f140048001002a109437586ed0996008420180d1056a005c3aa804a8043000c00283c5001e13f400f86e508be013c1554017800600141e2800f09fa005c2508fd6802f000c27e9528802b000c00283c5001e004421887a30002007c1a7925106860d440c383250dca1bac00a82f5009a09bc447893f002e0a6c7638132802f007c372964d0ec603b200ac6eb000a004400f86e5002a52840518030802b007c372827705a60a844c180a316a500460018005078a003c0048001064a13f400f86e5002a0d441a7828f00221bb426584b70dd61e8c212850318aa005c9288a9324da260ca5080d50242008200bc1a3008e046200ac00900021b942659699002313cc27e800307120a3c00283c5001e0e7c02285611986023c7c44009800613f400482f5002a1bac0088188802b002400980150dd6024200ac0090026000c00283c505ea37d4007838909fa0b9c55c801f0dca13cc03984df0b16025404e80af178a3e245df4011803e1b94046851a8017312c2184009800600141e280010012002c21140099bea1ac40018005078a003c00086eb0dda00240bc800b00220f442a994592dc2021c402801701f6008c1a38c1512f60052011c6b10a7e12e409d82b50862040a00bc6e52af1005627c8afc8023000c00283c5001637d437586ed001205e4279800f003e1b949368011288e068c03194b700ae228c2fa80150a92454a00ac4f300060014000838909fa007c372812b14be137c2918fa1012201142b081168023007c8298df500020c9400184fd0dca1afc9fa851b2942041c04082d307ee028433284312af203fc068400b82ba0002004c4f30d62000c00283c5001e13f400583d10342000c00283c5115e0022005d50909061d842408b45010257e2004c00f0002007c37283d1010a277404381a303360a9cb8e8afd01962b5a002c001076a283400184fd003e1b9400283f5001203bc3004009ac7e01ec03c802d0ac202aa002c6eb000228340048001000613cc1da84fd0686) (q (ReplayFast.packedGroup 1 0x1bac0028001001a0062000c00b000200140018009035a001a004c0710002000c0d68005097200f2000c011000a000400184fd001e522c004963c8023) (ReplayFast.packedGroup 0 0x66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37916 : (runProg 6 (evenMask 217) (s37916,get4 s37916 0) p37916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h44 h82 h84 h86 h88 h96 h102 h104 h106
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37916 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3251 127),Z6823,(R u1 Z4 1)⟩,⟨Z717,(R Z4234 u84 84),Z7697,Z717⟩,⟨Z1506,(R Z5145 u96 96),Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6024,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z178,Z3460,Z6961,Z178⟩,⟨(R Z941 u17 17),(R Z4524 u96 96),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R Z1812 u100 100),(R Z5305 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,Z6250,Z2750,Z2750⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3697,Z7134,(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4857 u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5521 u96 96),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2940 113),Z6484,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z556 79),(R Z3986 u86 86),Z7486,(R u79 Z556 79)⟩,⟨Z1389,Z5000,Z1389,Z1389⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨(R Z3121 u108 108),Z6666,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3268 63),Z6845,(R u65 Z27 65)⟩,⟨(R u15 Z741 15),(R Z4294 u86 86),Z7737,(R u15 Z741 15)⟩,⟨Z1526,Z5189,Z1526,Z1526⟩,⟨(R u113 Z2569 113),Z6064,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3531,Z6989,(R u65 Z232 65)⟩,⟨(R u18 Z986 18),Z4638,(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1885,(R Z5337 u86 86),Z1885,Z1885⟩,⟨Z2806,Z6286,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z3759,Z7331,(R u1 Z424 1)⟩,⟨Z1286,Z4907,Z1286,Z1286⟩,⟨(R u106 Z2167 106),Z5576,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2990 u42 42),Z6535,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z605,(R Z4058 u86 86),Z7591,Z605⟩,⟨Z1406,Z5045,Z1406,Z1406⟩,⟨Z2378,Z5861,Z2378,Z2378⟩,⟨Z3175,Z6708,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3320,Z6880,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z761 15),Z4362,Z7807,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5223 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6095,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3585,Z7056,(R u102 Z282 102)⟩,⟨(R Z1074 u86 86),Z4720,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1956 102),(R (R Z5370 u86 86) u96 96),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2860,Z6338,Z2860,Z2860⟩⟩,⟨⟨(R Z482 u42 42),Z3826,Z7359,(R Z482 u42 42)⟩,⟨Z1311,(R Z4932 u84 84),Z1311,Z1311⟩,⟨Z2189,Z5645,Z2189,Z2189⟩,⟨Z3018,Z6571,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4110,Z7635,(R u79 Z648 79)⟩,⟨(R Z1443 u96 96),(R Z5067 u84 84),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u102 Z2394 102),Z5958,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3209,Z6735,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z6920,(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4454,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5257 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6140,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3632,Z7108,(R u79 Z334 79)⟩,⟨(R Z1153 u24 24),(R (R Z4773 u84 84) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1977,(R Z5414 u86 86),Z1977,Z1977⟩,⟨(R u104 Z2899 104),Z6438,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u106 Z503 106),Z3868,Z7434,(R u106 Z503 106)⟩,⟨Z1341,(R Z4968 u96 96),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2259 36) 44),Z5707,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3084,Z6614,Z3084,Z3084⟩⟩,⟨⟨Z694,Z4170,Z7658,Z694⟩,⟨Z1483,Z5103,Z1483,Z1483⟩,⟨(R u49 Z2511 49),Z5992,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3226,Z6783,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3255 127),Z6828,(R u1 Z9 1)⟩,⟨Z721,(R Z4246 u84 84),Z7703,Z721⟩,⟨Z1510,Z5168,Z1510,Z1510⟩,⟨Z2541,Z6031,Z2541,Z2541⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3488,Z6971,(R (R Z191 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R Z4538 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1817,(R Z5309 u84 84),Z1817,Z1817⟩,⟨(R Z2776 u38 38),Z6256,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u88 Z393 88),Z3730,Z7151,(R u88 Z393 88)⟩,⟨Z1247,Z4890,Z1247,Z1247⟩,⟨Z2095,(R Z5534 u96 96),Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6495,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4008 u96 96),Z7572,(R u44 Z569 44)⟩,⟨Z1394,(R Z5008 u96 96),Z1394,Z1394⟩,⟨Z2347,Z5830,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6690,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3272 63),Z6852,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),(R Z4306 u86 86),Z7745,(R u79 Z745 79)⟩,⟨Z1545,(R (R Z5195 u84 84) u86 86),Z1545,Z1545⟩,⟨(R u113 Z2575 113),Z6070,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z244,Z3542,Z6998,Z244⟩,⟨Z1031,Z4680,Z1031,Z1031⟩,⟨(R Z1894 u38 38),(R Z5348 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2826 63),Z6291,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,Z7337,(R u65 Z440 65)⟩,⟨Z1291,Z4915,Z1291,Z1291⟩,⟨(R u106 Z2171 106),Z5582,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),Z6547,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z614 u108 108),Z4068,Z7599,(R Z614 u108 108)⟩,⟨Z1410,Z5049,Z1410,Z1410⟩,⟨(R u102 Z2382 102),Z5865,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3191,Z6715,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,Z6885,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R Z4378 u96 96),Z7849,(R u15 Z765 15)⟩,⟨(R Z1628 u24 24),(R Z5232 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,Z6108,Z2647,Z2647⟩⟩,⟨⟨(R Z294 u86 86),Z3594,Z7067,(R Z294 u86 86)⟩,⟨(R u18 Z1083 18),(R Z4734 u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u102 Z1960 102),(R Z5393 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6348,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z486,Z3831,Z7396,Z486⟩,⟨Z1320,(R Z4936 u84 84),Z1320,Z1320⟩,⟨Z2229,(R Z5659 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3045 127),Z6586,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4120,Z7641,(R u79 Z659 79)⟩,⟨Z1447,(R Z5072 u84 84),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5967,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3213,Z6745,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3415,Z6930,(R u65 Z128 65)⟩,⟨(R u18 (R Z885 u17 17) 18),Z4468,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5265 u84 84) u96 96),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u49 Z2707 49),Z6158,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3641,Z7115,(R u79 Z346 79)⟩,⟨(R u88 Z1159 88),(R Z4785 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 Z2004 104),Z5418,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2903 88),Z6446,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z512,Z3876,Z7442,Z512⟩,⟨Z1363,Z4975,Z1363,Z1363⟩,⟨(R u44 (R Z2265 u42 42) 44),(R Z5738 u96 96),(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R u44 Z3091 44),Z6619,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z702,Z4178,Z7666,Z702⟩,⟨Z1493,Z5111,Z1493,Z1493⟩,⟨(R u49 (R Z2524 u17 17) 49),Z5998,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3232 63),Z6791,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),Z6833,(R u65 Z19 65)⟩,⟨(R u15 Z727 15),(R Z4262 u86 86),Z7709,(R u15 Z727 15)⟩,⟨Z1514,Z5180,Z1514,Z1514⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6043,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3495,Z6976,(R u1 Z195 1)⟩,⟨Z969,(R Z4544 u96 96),Z969,Z969⟩,⟨(R u44 (R u36 Z1826 36) 44),(R (R Z5316 u86 86) u96 96),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2781,Z6262,Z2781,Z2781⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3739,Z7171,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1262,Z4896,Z1262,Z1262⟩,⟨(R Z2107 u42 42),(R Z5540 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6512,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u44 Z583 44),Z4034,Z7578,(R u44 Z583 44)⟩,⟨Z1398,Z5030,Z1398,Z1398⟩,⟨Z2358,Z5853,Z2358,Z2358⟩,⟨(R u127 Z3152 127),Z6696,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3292 127),Z6859,(R u1 Z36 1)⟩,⟨(R u79 Z749 79),Z4322,Z7767,(R u79 Z749 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5203 u84 84) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6080,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z268,Z3563,Z7007,Z268⟩,⟨(R Z1048 u17 17),Z4694,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u102 Z1905 102),(R Z5355 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2841 127),Z6311,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3794,Z7342,(R u65 Z449 65)⟩,⟨(R u18 Z1297 18),Z4919,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2181 106),(R Z5587 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3004,Z6558,Z3004,Z3004⟩⟩,⟨⟨Z618,(R Z4078 u96 96),Z7620,Z618⟩,⟨Z1414,Z5053,Z1414,Z1414⟩,⟨(R u106 Z2386 106),Z5870,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3197,Z6720,Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z88,Z3372,Z6890,Z88⟩,⟨(R u79 Z785 79),Z4410,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1659,(R Z5243 u84 84),Z1659,Z1659⟩,⟨(R u36 Z2667 36),Z6128,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3613,Z7095,(R u15 Z314 15)⟩,⟨(R u18 Z1094 18),Z4747,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5406 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2886,Z6412,Z2886,Z2886⟩⟩,⟨⟨(R u106 Z492 106),Z3847,Z7424,(R u106 Z492 106)⟩,⟨Z1327,(R Z4946 u86 86),Z1327,Z1327⟩,⟨(R Z2240 u108 108),Z5681,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z6592,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z676,Z4136,Z7646,Z676⟩,⟨Z1469,(R (R Z5077 u86 86) u96 96),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5978,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3218,Z6767,Z3218,Z3218⟩⟩⟩,⟨⟨⟨Z141,Z3434,Z6936,Z141⟩,⟨(R u18 (R Z889 u17 17) 18),Z4494,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u36 Z1774 36),(R Z5290 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2731 113),Z6164,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3663,Z7119,(R Z375 u40 40)⟩,⟨Z1171,(R Z4815 u96 96),Z1171,Z1171⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5463 u96 96),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2914 49),Z6455,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,Z7451,(R u15 Z531 15)⟩,⟨Z1370,(R Z4980 u96 96),Z1370,Z1370⟩,⟨Z2304,(R Z5745 u96 96),Z2304,Z2304⟩,⟨Z3106,Z6624,Z3106,Z3106⟩⟩,⟨⟨Z706,(R (R Z4190 u84 84) u86 86),Z7683,Z706⟩,⟨Z1497,Z5130,Z1497,Z1497⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z6809,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,Z6838,(R u65 Z23 65)⟩,⟨(R u15 Z732 15),(R (R Z4272 u86 86) u96 96),Z7728,(R u15 Z732 15)⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R u49 Z2549 49),Z6056,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,Z6981,(R u65 Z221 65)⟩,⟨Z978,(R Z4551 u96 96),Z978,Z978⟩,⟨(R u44 (R u36 Z1833 36) 44),(R (R Z5329 u86 86) u96 96),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u102 Z2791 102),Z6278,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,Z7305,(R u1 Z411 1)⟩,⟨Z1274,Z4900,Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z5564,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2978,Z6524,Z2978,Z2978⟩⟩,⟨⟨Z594,Z4042,Z7585,Z594⟩,⟨Z1402,Z5035,Z1402,Z1402⟩,⟨(R Z2372 u38 38),Z5857,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3163 127),Z6703,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R u127 Z3298 127),Z6871,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z753 79),Z4350,Z7793,(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5207 u84 84) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6090,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3574,Z7031,(R Z272 u38 38)⟩,⟨Z1069,Z4710,Z1069,Z1069⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5362 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2850 127),Z6320,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z459,Z3814,Z7350,Z459⟩,⟨(R u18 Z1303 18),(R Z4924 u84 84),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5607 u96 96),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3009,Z6564,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z634 15),Z4100,Z7630,(R u15 Z634 15)⟩,⟨Z1430,(R (R Z5057 u84 84) u86 86),Z1430,Z1430⟩,⟨Z2390,Z5942,Z2390,Z2390⟩,⟨Z3201,Z6727,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3380,Z6899,(R u1 Z102 1)⟩,⟨(R u79 Z791 79),(R Z4428 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5253 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),Z6135,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3617,Z7101,(R u15 Z320 15)⟩,⟨Z1129,Z4763,Z1129,Z1129⟩,⟨(R u102 Z1968 102),(R Z5410 u86 86),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u88 Z2892 88),Z6428,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z499,Z3858,Z7430,Z499⟩,⟨(R Z1336 u82 82),(R Z4950 u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u44 Z2249 44),Z5699,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,(R Z4146 u96 96),Z7651,Z690⟩,⟨Z1479,(R Z5084 u86 86),Z1479,Z1479⟩,⟨(R u104 Z2495 104),Z5984,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3222,Z6776,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3454,Z6944,(R u36 Z160 36)⟩,⟨Z926,Z4506,Z926,Z926⟩,⟨Z1791,(R Z5301 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2739 113),Z6242,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3670,Z7125,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z4845,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2065 104),(R Z5510 u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2926 49),Z6464,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3885,Z7460,(R u79 Z545 79)⟩,⟨Z1381,Z4990,Z1381,Z1381⟩,⟨Z2328,(R Z5752 u96 96),Z2328,Z2328⟩,⟨Z3115,Z6659,Z3115,Z3115⟩⟩,⟨⟨Z711,(R (R Z4212 u84 84) u96 96),Z7687,Z711⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R u113 Z2532 113),Z6019,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6818,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3252 127),Z6825,(R u1 Z5 1)⟩,⟨Z718,(R Z4238 u84 84),Z7699,Z718⟩,⟨Z1507,(R Z5146 u96 96),Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6026,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3462,Z6962,(R Z188 u84 84)⟩,⟨Z960,(R Z4532 u96 96),Z960,Z960⟩,⟨(R Z1813 u100 100),(R Z5306 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,Z6252,Z2753,Z2753⟩⟩,⟨⟨Z390,Z3701,Z7136,Z390⟩,⟨Z1235,(R Z4858 u96 96),Z1235,Z1235⟩,⟨(R u104 Z2076 104),Z5528,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2943 113),Z6487,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3990,Z7567,(R u79 Z557 79)⟩,⟨Z1390,Z5001,Z1390,Z1390⟩,⟨Z2343,Z5827,Z2343,Z2343⟩,⟨(R Z3122 u108 108),Z6667,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3269 63),Z6846,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),(R Z4298 u86 86),Z7738,(R u79 Z742 79)⟩,⟨Z1532,Z5191,Z1532,Z1532⟩,⟨(R u113 Z2570 113),Z6066,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3536,Z6990,(R u65 Z237 65)⟩,⟨(R Z995 u24 24),Z4644,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1886,(R Z5338 u86 86),Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6287,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3761,Z7332,(R u1 Z426 1)⟩,⟨Z1287,Z4909,Z1287,Z1287⟩,⟨(R u106 Z2168 106),Z5577,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2991 u42 42),Z6536,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z608,(R Z4060 u86 86),Z7594,Z608⟩,⟨Z1407,Z5046,Z1407,Z1407⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5862,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3177,Z6711,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3321,Z6881,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4364,Z7812,(R u15 Z762 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5224 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z284,Z3589,Z7057,Z284⟩,⟨Z1075,Z4726,Z1075,Z1075⟩,⟨(R u102 Z1957 102),(R (R Z5371 u86 86) u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2870,Z6340,Z2870,Z2870⟩⟩,⟨⟨(R Z483 u42 42),Z3827,Z7392,(R Z483 u42 42)⟩,⟨Z1315,(R Z4933 u84 84),Z1315,Z1315⟩,⟨(R u44 Z2191 44),Z5647,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3024 63),Z6572,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4114,Z7637,(R u79 Z656 79)⟩,⟨(R Z1444 u84 84),(R Z5068 u84 84),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨Z3210,Z6736,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3397,Z6921,(R u65 Z118 65)⟩,⟨(R u18 Z875 18),Z4456,(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1712,(R (R Z5260 u84 84) u96 96),Z1712,Z1712⟩,⟨(R (R Z2699 u84 84) u100 100),Z6148,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3635,Z7109,(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),(R Z4778 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1990,(R Z5415 u86 86),Z1990,Z1990⟩,⟨(R u88 Z2900 88),Z6440,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u106 Z504 106),Z3873,Z7435,(R u106 Z504 106)⟩,⟨Z1343,Z4971,Z1343,Z1343⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5726 u96 96),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u44 Z3085 44),Z6615,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z695,Z4172,Z7663,Z695⟩,⟨Z1490,(R Z5104 u96 96),Z1490,Z1490⟩,⟨(R u49 Z2514 49),Z5994,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3227,Z6784,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3256 127),Z6829,(R u1 Z12 1)⟩,⟨Z722,(R Z4250 u84 84),Z7704,Z722⟩,⟨Z1511,Z5170,Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3489,Z6972,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z965 u84 84),(R Z4539 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5310 u84 84),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2777 u38 38),Z6258,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u104 Z394 104),Z3732,Z7167,(R u104 Z394 104)⟩,⟨Z1248,Z4891,Z1248,Z1248⟩,⟨Z2096,(R Z5536 u96 96),Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z6496,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z579,Z4018,Z7575,Z579⟩,⟨Z1395,(R Z5009 u96 96),Z1395,Z1395⟩,⟨Z2348,Z5832,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6692,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3273 63),Z6853,(R u65 Z32 65)⟩,⟨(R u79 Z746 79),(R Z4310 u86 86),Z7758,(R u79 Z746 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5196 u84 84) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2593 u82 82),Z6071,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z247,Z3543,Z6999,Z247⟩,⟨Z1032,Z4688,Z1032,Z1032⟩,⟨(R Z1896 u38 38),(R Z5349 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2834 127),Z6292,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,Z7339,(R u65 Z441 65)⟩,⟨Z1292,Z4916,Z1292,Z1292⟩,⟨(R u106 Z2172 106),Z5583,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3001 106),Z6548,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z615 u108 108),Z4070,Z7602,(R Z615 u108 108)⟩,⟨Z1411,Z5050,Z1411,Z1411⟩,⟨(R u102 Z2383 102),Z5867,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3192,Z6716,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3326,Z6886,(R u65 Z68 65)⟩,⟨(R u15 Z766 15),(R Z4380 u96 96),Z7850,(R u15 Z766 15)⟩,⟨Z1629,(R Z5233 u84 84),Z1629,Z1629⟩,⟨(R u36 Z2664 36),Z6112,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z300,Z3595,Z7070,Z300⟩,⟨Z1084,(R Z4735 u86 86),Z1084,Z1084⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5395 u86 86),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6404,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z488,Z3832,Z7411,Z488⟩,⟨Z1321,(R Z4938 u86 86),Z1321,Z1321⟩,⟨(R Z2236 u108 108),(R Z5660 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z6588,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4122 u84 84),Z7642,(R u79 Z660 79)⟩,⟨Z1452,(R Z5074 u86 86),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5968,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,Z6746,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,Z6931,(R u65 Z129 65)⟩,⟨(R u18 (R Z886 u17 17) 18),(R Z4470 u96 96),(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R u106 Z1758 106),(R (R Z5266 u84 84) u96 96),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2712 49),Z6159,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z349,Z3644,Z7116,Z349⟩,⟨(R u88 Z1161 88),(R Z4795 u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 Z2006 104),Z5427,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6448,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3877,Z7444,(R u15 Z518 15)⟩,⟨Z1364,Z4976,Z1364,Z1364⟩,⟨Z2295,(R Z5739 u96 96),Z2295,Z2295⟩,⟨Z3093,Z6620,Z3093,Z3093⟩⟩,⟨⟨Z703,Z4184,Z7674,Z703⟩,⟨Z1494,Z5113,Z1494,Z1494⟩,⟨(R u113 Z2525 113),Z5999,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),Z6806,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3260 127),Z6835,(R u65 Z20 65)⟩,⟨(R u15 Z728 15),(R Z4266 u86 86),Z7711,(R u15 Z728 15)⟩,⟨Z1515,Z5181,Z1515,Z1515⟩,⟨(R u49 Z2546 49),Z6050,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3496,Z6978,(R u1 Z200 1)⟩,⟨(R u18 Z972 18),(R Z4546 u96 96),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5323 u86 86),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u102 Z2782 102),Z6264,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3742,Z7172,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1264,Z4897,Z1264,Z1264⟩,⟨(R Z2108 u42 42),(R Z5541 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,Z6519,Z2961,Z2961⟩⟩,⟨⟨(R u44 Z585 44),Z4035,Z7579,(R u44 Z585 44)⟩,⟨Z1399,Z5031,Z1399,Z1399⟩,⟨Z2364,Z5854,Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6699,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3293 127),Z6860,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),(R Z4326 u96 96),Z7768,(R u79 Z750 79)⟩,⟨(R Z1551 u86 86),(R (R Z5204 u84 84) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2610 49),Z6086,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3564,Z7008,(R Z269 u38 38)⟩,⟨Z1063,Z4696,Z1063,Z1063⟩,⟨(R u102 Z1906 102),(R Z5359 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),Z6312,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3797,Z7343,(R u65 Z450 65)⟩,⟨Z1298,Z4920,Z1298,Z1298⟩,⟨(R u106 Z2182 106),Z5594,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3005 106),Z6559,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4080 u96 96),Z7622,(R u15 Z621 15)⟩,⟨Z1418,Z5054,Z1418,Z1418⟩,⟨(R u106 Z2387 106),Z5871,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3198,Z6721,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3375,Z6891,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z4420,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6131,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z315 15),Z3614,Z7096,(R u15 Z315 15)⟩,⟨(R u18 Z1095 18),Z4749,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5407 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2888 104),Z6416,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u106 Z495 106),Z3848,Z7425,(R u106 Z495 106)⟩,⟨Z1330,(R Z4947 u86 86),Z1330,Z1330⟩,⟨Z2241,Z5683,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6594,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z682,Z4138,Z7648,Z682⟩,⟨Z1470,(R Z5080 u86 86),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5980,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,Z6768,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3437,Z6937,(R u36 Z148 36)⟩,⟨Z917,Z4498,Z917,Z917⟩,⟨Z1782,(R Z5298 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2732 113),Z6168,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3665,Z7120,(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,Z4824,Z1181,Z1181⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5495,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2917 49),Z6456,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3881,Z7453,(R u79 Z539 79)⟩,⟨Z1371,Z4986,Z1371,Z1371⟩,⟨Z2318,(R Z5747 u96 96),Z2318,Z2318⟩,⟨Z3108,Z6626,Z3108,Z3108⟩⟩,⟨⟨Z708,(R Z4194 u84 84),Z7684,Z708⟩,⟨Z1499,Z5134,Z1499,Z1499⟩,⟨(R u113 Z2529 113),Z6014,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),Z6815,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3265 63),Z6839,(R u65 Z24 65)⟩,⟨(R u15 Z734 15),(R Z4282 u86 86),Z7729,(R u15 Z734 15)⟩,⟨Z1519,Z5185,Z1519,Z1519⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6059,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3524,Z6983,(R u65 Z225 65)⟩,⟨Z980,(R Z4552 u96 96),Z980,Z980⟩,⟨(R u36 Z1834 36),(R Z5332 u86 86),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2793 102),Z6280,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3749,Z7320,(R u1 Z414 1)⟩,⟨Z1282,Z4903,Z1282,Z1282⟩,⟨(R u106 Z2116 106),Z5565,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2986 u42 42),Z6528,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z599,Z4046,Z7586,Z599⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R (R Z2374 u38 38) u42 42),Z5858,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3316 u96 96),Z6872,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4354,Z7794,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5211 u84 84) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6091,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3575,Z7032,(R Z273 u38 38)⟩,⟨(R Z1070 u86 86),Z4712,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5365 u86 86) u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2852 127),Z6328,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z471,Z3816,Z7351,Z471⟩,⟨(R u18 Z1305 18),(R (R Z4926 u84 84) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5627,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u106 Z3010 106),Z6567,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z645 79),Z4104,Z7631,(R u79 Z645 79)⟩,⟨Z1436,(R Z5059 u84 84),Z1436,Z1436⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5954,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3202,Z6728,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3386,Z6900,(R u1 Z104 1)⟩,⟨(R u79 Z793 79),Z4448,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),Z6136,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z323,Z3618,Z7104,Z323⟩,⟨Z1141,Z4764,Z1141,Z1141⟩,⟨(R u102 Z1969 102),(R Z5411 u86 86),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6434,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u106 Z500 106),Z3860,Z7431,(R u106 Z500 106)⟩,⟨(R Z1338 u82 82),(R Z4951 u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5700,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3068,Z6600,Z3068,Z3068⟩⟩,⟨⟨Z691,(R Z4148 u96 96),Z7652,Z691⟩,⟨Z1480,(R Z5085 u86 86),Z1480,Z1480⟩,⟨(R Z2503 u108 108),Z5988,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3223,Z6777,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3455,Z6945,(R u36 Z161 36)⟩,⟨(R Z938 u17 17),Z4508,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1808,(R Z5302 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6244,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3680,Z7126,(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4848,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u104 Z2066 104),Z5515,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2927 49),Z6472,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3886,Z7465,(R u79 Z550 79)⟩,⟨Z1382,(R Z4991 u96 96),Z1382,Z1382⟩,⟨Z2338,Z5823,Z2338,Z2338⟩,⟨(R Z3118 u108 108),Z6660,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z714,(R Z4222 u84 84),Z7688,Z714⟩,⟨Z1503,(R Z5140 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2533 113),Z6020,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),Z6819,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3253 127),Z6826,(R u1 Z7 1)⟩,⟨Z719,(R Z4240 u84 84),Z7701,Z719⟩,⟨Z1508,(R Z5147 u96 96),Z1508,Z1508⟩,⟨(R u113 Z2538 113),Z6027,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3464,Z6968,(R Z189 u100 100)⟩,⟨Z961,(R Z4534 u96 96),Z961,Z961⟩,⟨(R Z1814 u100 100),(R Z5307 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2768,Z6254,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z391 88),Z3703,Z7142,(R u88 Z391 88)⟩,⟨Z1236,Z4878,Z1236,Z1236⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5530,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u113 Z2946 113),Z6488,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z562,Z4002,Z7568,Z562⟩,⟨Z1392,(R Z5006 u96 96),Z1392,Z1392⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨(R Z3123 u108 108),Z6668,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3270 63),Z6847,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R Z4300 u86 86),Z7739,(R u79 Z743 79)⟩,⟨Z1533,Z5192,Z1533,Z1533⟩,⟨(R u113 Z2572 113),Z6067,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3538,Z6991,(R u65 Z238 65)⟩,⟨Z1023,Z4675,Z1023,Z1023⟩,⟨(R Z1892 u38 38),(R Z5339 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2815 63),Z6288,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7333,(R u65 Z434 65)⟩,⟨Z1288,(R Z4910 u96 96),Z1288,Z1288⟩,⟨(R u106 Z2169 106),Z5579,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2992,Z6539,Z2992,Z2992⟩⟩,⟨⟨Z612,Z4062,Z7595,Z612⟩,⟨Z1408,Z5047,Z1408,Z1408⟩,⟨(R u106 Z2380 106),Z5863,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3186,Z6712,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3323,Z6882,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),Z4366,Z7815,(R u15 Z763 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5229 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3591,Z7065,(R u102 Z288 102)⟩,⟨(R u18 Z1081 18),Z4732,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u102 Z1958 102),(R (R Z5372 u86 86) u96 96),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2880 u40 40),Z6342,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z484 u42 42),Z3829,Z7393,(R Z484 u42 42)⟩,⟨Z1317,(R Z4934 u84 84),Z1317,Z1317⟩,⟨(R u44 Z2193 44),Z5648,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3025 63),Z6579,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4116,Z7639,(R u79 Z657 79)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5069 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3211,Z6737,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3399,Z6926,(R u65 Z126 65)⟩,⟨(R u18 Z876 18),Z4464,(R u18 Z876 18),(R u18 Z876 18)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5262 u84 84) u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2700,Z6155,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3637,Z7110,(R u79 Z343 79)⟩,⟨(R u88 Z1156 88),(R Z4780 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2001 u40 40),(R Z5416 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6442,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u106 Z505 106),Z3874,Z7440,(R u106 Z505 106)⟩,⟨Z1345,Z4973,Z1345,Z1345⟩,⟨(R u44 Z2261 44),(R Z5727 u96 96),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3086,Z6616,Z3086,Z3086⟩⟩,⟨⟨Z696,Z4174,Z7664,Z696⟩,⟨Z1491,Z5109,Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z5995,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3228,Z6785,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3257 127),Z6830,(R u1 Z16 1)⟩,⟨Z723,(R Z4254 u86 86),Z7706,Z723⟩,⟨Z1512,Z5178,Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z6040,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3491,Z6973,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z966 u84 84),(R Z4540 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u36 Z1821 36),(R Z5311 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2778 u38 38),Z6259,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3733,Z7169,(R u104 (R u88 Z395 88) 104)⟩,⟨(R Z1259 u17 17),Z4892,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2104 u42 42),(R Z5538 u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),Z6500,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4026,Z7576,(R u44 Z580 44)⟩,⟨Z1396,(R Z5010 u96 96),Z1396,Z1396⟩,⟨Z2351,Z5833,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6694,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3274 63),Z6854,(R u65 Z34 65)⟩,⟨(R u79 Z747 79),Z4314,Z7763,(R u79 Z747 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2594,Z6078,Z2594,Z2594⟩⟩,⟨⟨Z250,Z3553,Z7005,Z250⟩,⟨(R Z1044 u17 17),Z4691,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1897,(R Z5350 u86 86),Z1897,Z1897⟩,⟨(R u127 Z2837 127),Z6300,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3773,Z7340,(R u65 Z446 65)⟩,⟨(R u18 Z1293 18),Z4917,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u106 Z2179 106),Z5584,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3002,Z6555,Z3002,Z3002⟩⟩,⟨⟨(R Z616 u108 108),Z4072,Z7604,(R Z616 u108 108)⟩,⟨Z1412,Z5051,Z1412,Z1412⟩,⟨Z2384,Z5868,Z2384,Z2384⟩,⟨Z3194,Z6718,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3327,Z6888,(R u65 Z70 65)⟩,⟨(R u15 Z767 15),Z4400,Z7852,(R u15 Z767 15)⟩,⟨(R Z1630 u24 24),(R Z5234 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2665,Z6120,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z308 15),Z3596,Z7080,(R u15 Z308 15)⟩,⟨Z1086,Z4737,Z1086,Z1086⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5404 u86 86),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6408,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z489 106),Z3842,Z7422,(R u106 Z489 106)⟩,⟨Z1324,(R Z4939 u86 86),Z1324,Z1324⟩,⟨(R Z2237 u108 108),(R Z5661 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z6590,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R Z4126 u86 86),Z7643,Z669⟩,⟨Z1464,(R Z5075 u86 86),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5971,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z6747,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,Z6934,(R u65 Z130 65)⟩,⟨(R u18 (R Z887 u17 17) 18),Z4482,(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨Z1765,(R (R Z5267 u84 84) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6160,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3651,Z7117,Z353⟩,⟨(R u88 Z1162 88),(R Z4796 u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 Z2009 104),(R Z5443 u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6452,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,Z7445,(R u15 Z519 15)⟩,⟨Z1366,Z4977,Z1366,Z1366⟩,⟨Z2300,(R Z5741 u96 96),Z2300,Z2300⟩,⟨Z3099,Z6622,Z3099,Z3099⟩⟩,⟨⟨Z704,Z4186,Z7676,Z704⟩,⟨Z1495,Z5114,Z1495,Z1495⟩,⟨(R u113 Z2526 113),Z6000,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),Z6807,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3261 127),Z6836,(R u65 Z21 65)⟩,⟨(R u15 Z730 15),(R (R Z4270 u86 86) u96 96),Z7720,(R u15 Z730 15)⟩,⟨Z1516,Z5182,Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6051,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3498,Z6979,(R u1 Z201 1)⟩,⟨(R u18 Z973 18),(R Z4548 u96 96),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u36 Z1828 36),(R Z5327 u86 86),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2787 102),Z6270,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z406,Z3745,Z7296,Z406⟩,⟨Z1265,Z4898,Z1265,Z1265⟩,⟨(R u106 Z2110 106),Z5560,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,Z6520,Z2965,Z2965⟩⟩,⟨⟨Z586,Z4036,Z7580,Z586⟩,⟨Z1400,Z5032,Z1400,Z1400⟩,⟨(R (R Z2369 u38 38) u42 42),Z5855,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6700,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R u127 Z3295 127),Z6861,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z751 79),Z4338,Z7775,(R u79 Z751 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5205 u84 84) u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),Z6087,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3566,Z7024,(R Z270 u38 38)⟩,⟨Z1064,Z4704,Z1064,Z1064⟩,⟨Z1923,(R Z5360 u86 86),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6316,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3810,Z7344,(R u65 Z452 65)⟩,⟨(R u18 Z1299 18),(R (R Z4921 u84 84) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5604 u96 96),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u106 Z3007 106),Z6560,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4092,Z7627,(R u15 Z622 15)⟩,⟨Z1423,Z5055,Z1423,Z1423⟩,⟨(R u102 Z2388 102),Z5891,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3199,Z6722,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3376,Z6892,(R u1 Z92 1)⟩,⟨(R u79 Z788 79),Z4424,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,Z6132,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z317 15),Z3615,Z7097,(R u15 Z317 15)⟩,⟨Z1096,Z4750,Z1096,Z1096⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2889 88),Z6418,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z497,Z3849,Z7426,Z497⟩,⟨Z1333,(R Z4948 u86 86),Z1333,Z1333⟩,⟨(R u44 (R u36 Z2247 36) 44),Z5694,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3061 127),Z6595,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4140,Z7649,Z688⟩,⟨Z1471,(R Z5082 u86 86),Z1471,Z1471⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨Z3220,Z6769,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z158,Z3451,Z6942,Z158⟩,⟨Z922,Z4500,Z922,Z922⟩,⟨Z1783,(R Z5299 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6234,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3666,Z7122,(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),Z4834,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5499,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),Z6459,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3882,Z7458,(R u79 Z543 79)⟩,⟨Z1375,Z4987,Z1375,Z1375⟩,⟨Z2321,(R Z5748 u96 96),Z2321,Z2321⟩,⟨Z3110,Z6627,Z3110,Z3110⟩⟩,⟨⟨Z709,(R Z4206 u84 84),Z7685,Z709⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3240 63),Z6816,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3266 63),Z6840,(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R Z4290 u86 86),Z7730,(R u15 Z735 15)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6060,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3525,Z6986,(R u65 Z226 65)⟩,⟨(R u18 Z984 18),Z4634,(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5334 u86 86),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u102 Z2796 102),Z6282,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,Z7321,(R u1 Z415 1)⟩,⟨Z1283,(R Z4904 u84 84),Z1283,Z1283⟩,⟨Z2121,Z5572,Z2121,Z2121⟩,⟨(R Z2988 u42 42),Z6532,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z602,Z4051,Z7587,Z602⟩,⟨Z1404,Z5043,Z1404,Z1404⟩,⟨(R u106 Z2375 106),Z5859,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3165 127),Z6706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3317,Z6878,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u15 Z759 15),Z4356,Z7795,(R u15 Z759 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5218 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6092,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z275,Z3578,Z7034,Z275⟩,⟨(R Z1071 u86 86),Z4716,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5367 u86 86) u96 96),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2855,Z6335,Z2855,Z2855⟩⟩,⟨⟨Z480,Z3817,Z7352,Z480⟩,⟨(R u18 Z1306 18),(R Z4929 u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u106 Z2187 106),Z5628,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3011 106),Z6568,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z646 79),Z4106,Z7632,(R u79 Z646 79)⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5061 u84 84),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5955,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3203,Z6729,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3392,Z6917,(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4450,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6138,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z328 79),Z3619,Z7106,(R u79 Z328 79)⟩,⟨Z1142,Z4767,Z1142,Z1142⟩,⟨(R u102 Z1970 102),(R Z5412 u86 86),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u104 Z2897 104),Z6435,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u106 Z501 106),Z3861,Z7432,(R u106 Z501 106)⟩,⟨(R Z1339 u82 82),Z4966,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 (R u36 Z2251 36) 44),Z5702,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3071,Z6607,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4158,Z7656,Z692⟩,⟨Z1481,(R Z5086 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z5990,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,Z6781,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z162,Z3456,Z6959,Z162⟩,⟨(R Z939 u17 17),Z4510,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1809,(R Z5303 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2744 113),Z6246,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 Z383 104),Z3686,Z7127,(R u104 Z383 104)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4853 u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5517,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2929 49),Z6477,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3978,Z7478,(R u79 Z551 79)⟩,⟨Z1383,Z4997,Z1383,Z1383⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨Z3119,Z6662,Z3119,Z3119⟩⟩,⟨⟨Z715,(R Z4230 u84 84),Z7694,Z715⟩,⟨Z1504,(R Z5142 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2534 113),Z6022,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),Z6820,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3254 127),Z6827,(R u1 Z8 1)⟩,⟨Z720,(R Z4242 u84 84),Z7702,Z720⟩,⟨Z1509,Z5166,Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z6028,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3465,Z6970,(R (R Z190 u84 84) u100 100)⟩,⟨Z962,(R Z4536 u96 96),Z962,Z962⟩,⟨(R Z1815 u100 100),(R Z5308 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2774 u38 38),Z6255,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z392 104),Z3706,Z7144,(R u104 Z392 104)⟩,⟨Z1242,Z4879,Z1242,Z1242⟩,⟨Z2083,Z5531,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z6492,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z565,(R Z4006 u96 96),Z7569,Z565⟩,⟨Z1393,(R Z5007 u96 96),Z1393,Z1393⟩,⟨Z2345,Z5829,Z2345,Z2345⟩,⟨Z3124,Z6672,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3271 63),Z6848,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),(R Z4302 u86 86),Z7740,(R u79 Z744 79)⟩,⟨Z1536,(R (R Z5194 u84 84) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6068,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3540,Z6992,(R u65 Z239 65)⟩,⟨Z1025,Z4676,Z1025,Z1025⟩,⟨(R Z1893 u38 38),(R (R Z5341 u86 86) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2824 63),Z6290,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,Z7335,(R u65 Z437 65)⟩,⟨(R u18 Z1290 18),Z4913,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2170 106),Z5581,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2994 106),Z6540,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R Z613 u108 108),Z4064,Z7596,(R Z613 u108 108)⟩,⟨Z1409,Z5048,Z1409,Z1409⟩,⟨(R u106 Z2381 106),Z5864,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3188,Z6713,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,Z6883,(R u65 Z65 65)⟩,⟨(R u15 Z764 15),Z4374,Z7816,(R u15 Z764 15)⟩,⟨(R Z1627 u24 24),(R Z5231 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6106,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z291 102),Z3593,Z7066,(R u102 Z291 102)⟩,⟨(R u18 Z1082 18),Z4733,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u102 Z1959 102),(R Z5391 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2881 u24 24),Z6344,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z485 u42 42),Z3830,Z7395,(R Z485 u42 42)⟩,⟨Z1318,(R Z4935 u84 84),Z1318,Z1318⟩,⟨(R u44 Z2198 44),(R Z5655 u96 96),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 Z3037 63),Z6580,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4119,Z7640,(R u79 Z658 79)⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5071 u84 84),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5966,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3212,Z6744,Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3412,Z6929,(R u65 Z127 65)⟩,⟨(R u18 Z877 18),Z4466,(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5264 u84 84) u96 96),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u49 Z2706 49),Z6156,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3639,Z7114,(R u79 Z344 79)⟩,⟨(R u88 Z1158 88),(R Z4782 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2002 u40 40),(R Z5417 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 Z2902 104),Z6444,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z506,Z3875,Z7441,Z506⟩,⟨Z1355,Z4974,Z1355,Z1355⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5728 u96 96),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨(R u44 Z3087 44),Z6618,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z697,Z4176,Z7665,Z697⟩,⟨Z1492,Z5110,Z1492,Z1492⟩,⟨(R u49 Z2518 49),Z5996,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3229,Z6790,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R u127 Z3258 127),Z6831,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z726 15),(R Z4258 u86 86),Z7708,(R u15 Z726 15)⟩,⟨Z1513,Z5179,Z1513,Z1513⟩,⟨(R u49 Z2544 49),Z6042,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z194,Z3493,Z6974,Z194⟩,⟨(R Z967 u84 84),(R Z4542 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u36 Z1822 36),(R Z5312 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),Z6260,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u104 Z397 104),Z3735,Z7170,(R u104 Z397 104)⟩,⟨(R Z1260 u17 17),Z4894,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2105 u42 42),(R Z5539 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),Z6504,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u44 Z581 44),Z4030,Z7577,(R u44 Z581 44)⟩,⟨Z1397,(R Z5011 u96 96),Z1397,Z1397⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6695,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3291 127),Z6855,Z35⟩,⟨(R u79 Z748 79),Z4318,Z7766,(R u79 Z748 79)⟩,⟨(R Z1549 u96 96),(R (R Z5202 u84 84) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2597 49),Z6079,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z261,Z3560,Z7006,Z261⟩,⟨(R Z1046 u17 17),Z4692,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u102 Z1899 102),(R (R Z5352 u86 86) u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2840 127),Z6304,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3774,Z7341,(R u65 Z447 65)⟩,⟨(R u18 Z1296 18),Z4918,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2180 106),Z5586,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3003 106),Z6556,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z617 u108 108),Z4074,Z7611,(R Z617 u108 108)⟩,⟨Z1413,Z5052,Z1413,Z1413⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5869,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3195,Z6719,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3352,Z6889,(R Z87 u82 82)⟩,⟨(R u15 Z768 15),Z4408,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1631 u24 24),(R (R Z5236 u84 84) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2666 36),Z6124,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u15 Z309 15),Z3602,Z7081,(R u15 Z309 15)⟩,⟨(R u18 Z1093 18),Z4745,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5405 u86 86),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6411,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z491,Z3845,Z7423,Z491⟩,⟨Z1326,(R (R Z4941 u86 86) u96 96),Z1326,Z1326⟩,⟨(R Z2238 u108 108),(R Z5662 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,Z4130,Z7644,Z671⟩,⟨Z1465,(R Z5076 u86 86),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5972,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,Z6764,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z139,Z3420,Z6935,Z139⟩,⟨(R u18 (R Z888 u17 17) 18),Z4492,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R u36 Z1770 36),(R Z5288 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2727 113),Z6163,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3661,Z7118,(R Z374 u24 24)⟩,⟨(R u88 Z1165 88),(R Z4797 u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2029,(R Z5462 u96 96),Z2029,Z2029⟩,⟨Z2912,Z6453,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z524 15),Z3879,Z7450,(R u15 Z524 15)⟩,⟨Z1369,Z4978,Z1369,Z1369⟩,⟨Z2303,(R Z5743 u96 96),Z2303,Z2303⟩,⟨Z3101,Z6623,Z3101,Z3101⟩⟩,⟨⟨Z705,Z4188,Z7682,Z705⟩,⟨Z1496,(R Z5127 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z6808,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3263 127),Z6837,(R u65 Z22 65)⟩,⟨(R u15 Z731 15),(R (R Z4271 u86 86) u96 96),Z7727,(R u15 Z731 15)⟩,⟨Z1517,Z5183,Z1517,Z1517⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6052,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3510,Z6980,(R u1 Z213 1)⟩,⟨(R u18 Z974 18),(R Z4550 u96 96),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5328 u86 86),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2790,Z6272,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z408 1),Z3746,Z7304,(R u1 Z408 1)⟩,⟨Z1273,Z4899,Z1273,Z1273⟩,⟨(R u106 Z2112 106),Z5562,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2966,Z6521,Z2966,Z2966⟩⟩,⟨⟨Z593,Z4038,Z7584,Z593⟩,⟨Z1401,Z5034,Z1401,Z1401⟩,⟨(R (R Z2370 u38 38) u42 42),Z5856,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z6702,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3296 127),Z6862,(R u1 Z40 1)⟩,⟨(R u79 Z752 79),Z4346,Z7791,(R u79 Z752 79)⟩,⟨Z1553,(R (R Z5206 u84 84) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6088,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3572,Z7026,(R Z271 u38 38)⟩,⟨Z1065,Z4708,Z1065,Z1065⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5361 u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u127 Z2849 127),Z6318,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z455,Z3813,Z7349,Z455⟩,⟨(R u18 Z1302 18),(R Z4923 u84 84),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5606 u96 96),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u106 Z3008 106),Z6563,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z630 15),Z4098,Z7629,(R u15 Z630 15)⟩,⟨Z1424,Z5056,Z1424,Z1424⟩,⟨(R u102 Z2389 102),Z5910,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3200,Z6723,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3378,Z6898,(R u1 Z100 1)⟩,⟨(R u79 Z789 79),(R Z4426 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5247 u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,Z6134,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z318 15),Z3616,Z7098,(R u15 Z318 15)⟩,⟨(R Z1100 u24 24),(R Z4752 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u102 Z1967 102),(R Z5409 u86 86),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u104 Z2891 104),Z6420,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u106 Z498 106),Z3854,Z7428,(R u106 Z498 106)⟩,⟨(R Z1335 u82 82),(R Z4949 u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u44 Z2248 44),Z5696,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3062 127),Z6596,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4142,Z7650,Z689⟩,⟨Z1478,(R Z5083 u86 86),Z1478,Z1478⟩,⟨(R Z2478 u40 40),Z5983,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3221,Z6775,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3452,Z6943,(R u36 Z159 36)⟩,⟨Z925,Z4502,Z925,Z925⟩,⟨Z1785,(R Z5300 u84 84),Z1785,Z1785⟩,⟨(R u113 Z2738 113),Z6236,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3668,Z7124,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4838 u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u104 Z2064 104),Z5509,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2921 49),Z6460,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3884,Z7459,(R u79 Z544 79)⟩,⟨Z1376,Z4989,Z1376,Z1376⟩,⟨Z2327,(R Z5749 u96 96),Z2327,Z2327⟩,⟨Z3112,Z6628,Z3112,Z3112⟩⟩,⟨⟨Z710,(R (R Z4210 u84 84) u96 96),Z7686,Z710⟩,⟨Z1501,Z5136,Z1501,Z1501⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6817,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3267 63),Z6844,(R u65 Z26 65)⟩,⟨(R u15 Z739 15),(R Z4292 u86 86),Z7731,(R u15 Z739 15)⟩,⟨Z1524,Z5188,Z1524,Z1524⟩,⟨(R u113 Z2568 113),Z6063,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3527,Z6988,(R u65 Z227 65)⟩,⟨(R u18 Z985 18),Z4636,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1871,(R Z5336 u86 86),Z1871,Z1871⟩,⟨(R Z2801 u86 86),Z6284,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z421 1),Z3758,Z7330,(R u1 Z421 1)⟩,⟨Z1285,(R Z4905 u86 86),Z1285,Z1285⟩,⟨Z2135,Z5573,Z2135,Z2135⟩,⟨(R Z2989 u42 42),Z6534,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z603,Z4052,Z7588,Z603⟩,⟨Z1405,Z5044,Z1405,Z1405⟩,⟨Z2377,Z5860,Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,Z6879,(R u1 Z44 1)⟩,⟨(R u15 Z760 15),Z4358,Z7796,(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5222 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6094,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3579,Z7035,(R u102 Z277 102)⟩,⟨(R Z1072 u86 86),Z4719,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1955 102),(R (R Z5369 u86 86) u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2859,Z6336,Z2859,Z2859⟩⟩,⟨⟨(R Z481 u42 42),Z3823,Z7353,(R Z481 u42 42)⟩,⟨(R u18 Z1308 18),(R Z4931 u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5641,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3013,Z6570,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z647 79),Z4108,Z7633,(R u79 Z647 79)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5062 u84 84) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u106 Z2393 106),Z5956,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,Z6730,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3394,Z6919,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4452,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6139,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3620,Z7107,(R u79 Z331 79)⟩,⟨(R Z1151 u24 24),(R (R Z4768 u84 84) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u102 Z1975 102),(R Z5413 u86 86),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u88 Z2898 88),Z6436,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z502,Z3866,Z7433,Z502⟩,⟨(R Z1340 u82 82),Z4967,(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 Z2252 44),Z5703,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3075,Z6608,Z3075,Z3075⟩⟩,⟨⟨Z693,Z4168,Z7657,Z693⟩,⟨Z1482,(R Z5087 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z5991,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3225,Z6782,Z3225,Z3225⟩⟩⟩,⟨⟨⟨Z172,Z3458,Z6960,Z172⟩,⟨(R Z940 u17 17),(R Z4522 u96 96),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1811,(R Z5304 u84 84),Z1811,Z1811⟩,⟨(R u113 Z2745 113),Z6248,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3688,Z7128,(R u88 Z385 88)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4855 u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5519,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2932 49),Z6480,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z555 79),(R Z3982 u84 84),Z7484,(R u79 Z555 79)⟩,⟨Z1388,Z4998,Z1388,Z1388⟩,⟨Z2341,Z5825,Z2341,Z2341⟩,⟨(R Z3120 u108 108),Z6664,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z716,(R Z4232 u84 84),Z7696,Z716⟩,⟨Z1505,(R Z5144 u96 96),Z1505,Z1505⟩,⟨(R u113 Z2535 113),Z6023,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6821,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37916 ok37916)
