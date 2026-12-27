import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s26946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 1117002666804314156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970471896088716) (lf 1044957722250641476) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846332147) (lf 7453367404769078444074) (lf 16846332147) (lf 16846332147))) (node (node (lf 1138699) (lf 9664036880) (lf 1138699) (lf 1138699)) (node (lf 1089973376486105234) (lf 8265006136212335362102) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1794139) (lf 6789167505832317108232) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 8560280149878373056580) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013707411) (lf 7084387479601361141788) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 136353267253326) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 6789167508031340363788) (lf 1876163) (lf 1876163)) (lf 2023647)) (node (node (lf 8043618171440365453450) (lf 12482723880) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47834057990151) (lf 1004396185324437524) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742763) (lf 9002812830075578630164) (lf 7315742763) (lf 7315742763)) (lf 3424553))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 1333122668064743432) (lf 1135026961187029036) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1843401) (lf 1099000918181838922) (lf 1843401) (lf 1843401)) (node (lf 13724936103172250566708) (lf 9002893911361545863218) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 9887580933094851559428) (lf 109960827043856) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12148170901) (lf 123157785346106) (lf 12148170901) (lf 12148170901)) (node (lf 68725987057755) (lf 7748461248061741924360) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854496202495295672) (lf 9003056061838852423768) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99516339626131) (lf 8855337961075482624028) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857181) (lf 138553498501216) (lf 3959857181) (lf 3959857181)) (node (lf 16443613413) (lf 7969822179145682452492) (lf 16443613413) (lf 16443613413)) (lf 17249050865)) (node (node (lf 121506572181645) (lf 1008919572671741992) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745221) (lf 860285396503117862) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930661) (lf 8560181044298291658772) (lf 68727060930661) (lf 68727060930661)) (lf 3326265))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 7315234829) (lf 7379517383576880857140) (lf 7315234829) (lf 7315234829)) (node (lf 1761367) (lf 5460866824533992112136) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 8707746009480191049784) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 810733698323644444) (lf 5301985295) (lf 5301985295)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 8707754990291166740488) (lf 778331) (lf 778331)) (lf 8389615733)) (node (node (lf 10134659209) (lf 9298239962830412316700) (lf 10134659209) (lf 10134659209)) (node (lf 11658900732827557789724) (lf 127558314950719) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 16040911015) (lf 8560235083095773691916) (lf 16040911015) (lf 16040911015)) (lf 3293443)) (node (node (lf 1269911) (lf 1135043453861691432) (lf 1269911) (lf 1269911)) (node (lf 13490495625) (lf 1004403883382341674) (lf 13490495625) (lf 13490495625)) (node (lf 7584210991) (lf 9003074038853966594068) (lf 7584210991) (lf 7584210991)) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 7379400270195359711248) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131954281660560) (lf 8265042163909842763828) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798002144061571222) (lf 6567707497755597504520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393817) (lf 9003074058645175894072) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1224996691971768328) (lf 10469343260) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 35737953542185) (lf 123158724870216) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272225) (lf 6567707499954620760076) (lf 15101272225) (lf 15101272225)) (lf 1153060609204256988)) (node (node (lf 972865490509791368) (lf 837768490630152232) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 581699) (lf 860278797688422412) (lf 581699) (lf 581699)) (node (lf 108807751488355205353373736) (lf 9002758786880050085908) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3490065)) (node (node (lf 12953329821) (lf 1135007169977434156) (lf 12953329821) (lf 12953329821)) (node (lf 8634058124478159274122) (lf 1099000916571226162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 8560262118987189125158) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359063)))) (node (node (node (node (lf 548869) (lf 3309923) (lf 548869) (lf 548869)) (node (lf 100617059360903) (lf 1117005965339246636) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339945998) (lf 1004413780866187334) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 9002893906963499352106) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 1134986279256424464) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 136351656640566) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357895706) (lf 8707628889501600137224) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238745) (lf 9003056050843736145988) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 9298167932724164952142) (lf 138001260109995) (lf 138001260109995)) (node (lf 1089999768121016514) (lf 9002776796880513089548) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2105473)) (node (node (lf 51129505521677) (lf 963875879145439272) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489772093634) (lf 1004411578487455764) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266859) (lf 7969822183543728963604) (lf 8255266859) (lf 8255266859)) (lf 3260715))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1117024657037197356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843345) (lf 1062972121699680338) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 8560262125584258891826) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652997286160605188) (lf 9150485859658302554128) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16443187381) (lf 9298140900131284402234) (lf 16443187381) (lf 16443187381)) (node (lf 1567305453124927516) (lf 8707691939896383438856) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8389615675) (lf 9003074078436385194076) (lf 8389615675) (lf 8389615675))) (node (node (lf 810733704834072708) (lf 9298086840443081441308) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389091357) (lf 9150566962934502342742) (lf 8389091357) (lf 8389091357)) (node (lf 1876165) (lf 9002839847275296391180) (lf 1876165) (lf 1876165)) (lf 17249018081)) (node (node (lf 990879889489084556) (lf 16107044904) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12101460469257547055112) (lf 882810541465698342) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824881924623630630956) (lf 8560199058696801173524) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473729))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 11745452199) (lf 7084387492795500675124) (lf 11745452199) (lf 11745452199)) (node (lf 65426781003847) (lf 6789032397843495747592) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130803) (lf 7969903268128231079992) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 900805692213231644) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 8265123235300205346880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 8707809033486695284744) (lf 1827035) (lf 1827035)) (lf 8389566573)) (node (node (lf 14563860617) (lf 102258474057768) (lf 14563860617) (lf 14563860617)) (node (lf 516151) (lf 1004393985495842824) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 8707836057283482812428) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178761)) (node (node (lf 1237135) (lf 11677319212) (lf 1237135) (lf 1237135)) (node (lf 14564270217) (lf 1004423674591936554) (lf 14564270217) (lf 14564270217)) (node (lf 16175194343) (lf 7231925408891845099558) (lf 16175194343) (lf 16175194343)) (lf 3195211))) (node (node (node (lf 40134926016521) (lf 819734300642836496) (lf 40134926016521) (lf 40134926016521)) (node (lf 92487031319406406334308386) (lf 9298086853637220974644) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332287348809) (lf 7453151213295266594824) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 8707755023276515573828) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731940489) (lf 1134992876326191132) (lf 9731940489) (lf 9731940489)) (node (lf 11511308765289750364200) (lf 8043744296414825070664) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 942181) (lf 7969660049559096819724) (lf 942181) (lf 942181)) (lf 974959)) (node (node (lf 972878685320413320) (lf 12080021544) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1630403) (lf 1004400582834143244) (lf 1630403) (lf 1630403)) (node (lf 136905372803301) (lf 7453250299084138692628) (lf 136905372803301) (lf 136905372803301)) (lf 3277077)) (node (node (lf 12953329809) (lf 1116994970222805036) (lf 12953329809) (lf 12953329809)) (node (lf 1663117) (lf 1004418177973239864) (lf 1663117) (lf 1663117)) (node (lf 16175177961) (lf 6789203553321033809962) (lf 16175177961) (lf 16175177961)) (lf 3539287)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 126456052433063) (lf 15033172012) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714439) (lf 1044957722384859206) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 9003074050948594499626) (lf 2007157) (lf 2007157))) (node (node (lf 11476787339) (lf 98965710602256) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 105565599039546) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 7748434226463977652232) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956185273) (lf 8560280150977884684358) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 8043645193033766928412) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004372998078634) (lf 136353804124246) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047258181) (lf 8117369110137863028748) (lf 7047258181) (lf 7047258181)) (lf 8658067521)) (node (node (lf 6241361933) (lf 1135012667535654952) (lf 6241361933) (lf 6241361933)) (node (lf 8486466157489704943750) (lf 1004423673115541524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 9002839851673342902292) (lf 15906726059) (lf 15906726059)) (lf 3162419))) (node (node (node (lf 4630683653) (lf 3228021) (lf 4630683653) (lf 4630683653)) (node (lf 102266259726474) (lf 105564793733166) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618214931) (lf 1062972122102333528) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 9003001997752602951730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537279629) (lf 131951059927056) (lf 10537279629) (lf 10537279629)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 7969876220142187741192) (lf 16980353243) (lf 16980353243)) (lf 16980598971)) (node (node (lf 1237127) (lf 131951865233436) (lf 1237127) (lf 1237127)) (node (lf 4362444829) (lf 9150666047623862812768) (lf 4362444829) (lf 4362444829)) (node (lf 7047274567) (lf 7969876222341210996748) (lf 7047274567) (lf 7047274567)) (lf 9482761497348356702400)) (node (node (lf 270351) (lf 1117010363385823272) (lf 270351) (lf 270351)) (node (lf 110514274869385) (lf 1004421475300212774) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594314358828) (lf 8560262109091584475156) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 9297996781644673400884) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215052822) (lf 7748263089678137262088) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 8560262128882793775160) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 1116978477548240924) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 9298276011418640646208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 70925010313249) (lf 8560280116893024223240) (lf 70925010313249) (lf 70925010313249)) (lf 139105067245789)) (node (node (lf 12416360585) (lf 360488) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 1004411577682149384) (lf 1564855) (lf 1564855)) (node (lf 66528037642313) (lf 8707908114877520871436) (lf 66528037642313) (lf 66528037642313)) (lf 3326217)) (node (node (lf 1318945) (lf 900818886352863276) (lf 1318945) (lf 1318945)) (node (lf 58829979639883) (lf 1004410480989077554) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911023) (lf 7453313359374526644262) (lf 16040911023) (lf 16040911023)) (lf 3342667))) (node (node (node (lf 9740205152082650513412) (lf 1008885487810969616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617462112403) (lf 131953475846196) (lf 100617462112403) (lf 100617462112403)) (node (lf 1549304248486510664) (lf 8707529810309797806088) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 113643749955258445950943288) (lf 8560199085085080240196) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 7084360458003596869660) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 9150566955237920948296) (lf 12953526455) (lf 12953526455)) (node (lf 876611) (lf 9002677717688710758412) (lf 876611) (lf 876611)) (lf 2105583)) (node (node (lf 10537361547) (lf 864791188308672552) (lf 10537361547) (lf 10537361547)) (node (lf 1459221259681833026) (lf 1004418175020449804) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9150666052579048063176) (lf 9002776801278559600660) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473695)) (node (node (lf 417827) (lf 1008911876090232876) (lf 417827) (lf 417827)) (node (lf 1810629) (lf 1044957721445335096) (lf 1810629) (lf 1810629)) (node (lf 2105585) (lf 9002812842170206535722) (lf 2105585) (lf 2105585)) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 1008923970718318636) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974479) (lf 1004421477716131914) (lf 1974479) (lf 1974479)) (node (lf 112434676557187077582389300) (lf 7748515314347014651954) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7453250302387237781643) (lf 9150404794865009737744) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 109963645616186) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029675162) (lf 9002812823478508863496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360888) (lf 8707854105766852788298) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10182836931262867980292) (lf 109961632350236) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362559533) (lf 136354072559706) (lf 4362559533) (lf 4362559533)) (node (lf 15906709733) (lf 7231952416195958210572) (lf 15906709733) (lf 15906709733)) (lf 8657969249)) (node (node (lf 121506572230797) (lf 1080973869248479272) (lf 121506572230797) (lf 121506572230797)) (node (lf 40136939708425) (lf 1062972117538930708) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 8117450179329202356244) (lf 15772246187) (lf 15772246187)) (lf 3326259))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422538) (lf 131953073193006) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 981902380672499858) (lf 1099000919389798492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135041812513980596) (lf 7305793459875714990136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973579) (lf 9298167898639304491024) (lf 1140973579) (lf 1140973579)) (node (lf 93696104730989123407855638) (lf 9150485886046581620800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 9002893888271801679880) (lf 16980353181) (lf 16980353181)) (lf 16846250171)) (node (node (lf 14429642899) (lf 9150566931048665137180) (lf 14429642899) (lf 14429642899)) (node (lf 8389042221) (lf 122605479125012) (lf 8389042221) (lf 8389042221)) (node (lf 16577798375) (lf 9002893890470824935436) (lf 16577798375) (lf 16577798375)) (lf 3227907)) (node (node (lf 1319063) (lf 1117015860944044072) (lf 1319063) (lf 1319063)) (node (lf 119310502125705) (lf 1062954526560845862) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399416036) (lf 8707854076080038838292) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (node (lf 12886327440) (lf 7600959377255090946100) (lf 12886327440) (lf 12886327440)) (node (lf 135804250415303) (lf 8707493781512778776584) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577650871) (lf 8707854095871248138296) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 819740897712635932) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 8265069196502723313736) (lf 66524279136309) (lf 66524279136309)) (node (lf 12987084341976450695200) (lf 9003056017858387312648) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1153060609606975724)) (node (node (lf 14563942537) (lf 136347495268392) (lf 14563942537) (lf 14563942537)) (node (lf 12953526433) (lf 1044957718224109576) (lf 12953526433) (lf 12953526433)) (node (lf 108807751488355205487820872) (lf 6567788569145960087572) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3293453)) (node (node (lf 6509830161) (lf 900819985864507436) (lf 6509830161) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 1004423675128807474) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856946281) (lf 8560172046994641551398) (lf 62129856946281) (lf 62129856946281)) (lf 3162451))) (node (node (node (lf 9731907717) (lf 819734300642869264) (lf 9731907717) (lf 9731907717)) (node (lf 133603213631667) (lf 8855401024664405458996) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272265) (lf 7969741112153366380552) (lf 15101272265) (lf 15101272265)) (node (lf 136905775554793) (lf 8707809066472044118084) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570256915) (lf 9297969746852769595420) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184565) (lf 9298276015816687157320) (lf 136902151184565) (lf 136902151184565)) (node (lf 106994141370981130044981282) (lf 7969741114352389636108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056431)) (node (node (lf 14698111123) (lf 1116992771199516712) (lf 14698111123) (lf 14698111123)) (node (lf 1459221259480481796) (lf 1098955282677751820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1117024664621465800) (lf 7748434233061047418900) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211559)) (node (node (lf 1867908) (lf 13422362668) (lf 1867908) (lf 1867908)) (node (lf 1810573) (lf 1004413780731969604) (lf 1810573) (lf 1810573)) (node (lf 7852679251) (lf 8560118005998136262698) (lf 7852679251) (lf 7852679251)) (lf 3408225))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 1135017065582231596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1062972120760156228) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 8117450191423830261802) (lf 16443662547) (lf 16443662547))) (node (node (lf 2885787659) (lf 963849490866208784) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376620322962) (lf 9150449851752004452406) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 7231889363602151653384) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775325369) (lf 8707854102468317904964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 7379535384781250838556) (lf 14161191059) (lf 14161191059)) (node (lf 3959840811) (lf 138552290541646) (lf 3959840811) (lf 3959840811)) (node (lf 1925351) (lf 7231889365801174908940) (lf 1925351) (lf 1925351)) (lf 2023615)) (node (node (lf 1286173) (lf 1135009369000722472) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 1004400583371014164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960523) (lf 7231952420594004721684) (lf 7449960523) (lf 7449960523)) (lf 3457321))) (node (node (node (lf 873778601320824964) (lf 3441009) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 58827831894059) (lf 1080987063388209196) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974473) (lf 1004421478253002834) (lf 1974473) (lf 1974473)) (node (lf 139104933028083) (lf 9002902918560800620594) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9887652990688889487364) (lf 7896107262643771342864) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443154611) (lf 131953878499386) (lf 16443154611) (lf 16443154611)) (node (lf 53332555816989) (lf 7969822176946659196936) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615731) (lf 9003074076237361938520) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312389) (lf 9150485866255372320796) (lf 10537312389) (lf 10537312389)) (node (lf 8389091381) (lf 136355548954736) (lf 8389091381) (lf 8389091381)) (node (lf 1941733) (lf 8117396131735627300876) (lf 1941733) (lf 1941733)) (lf 17249050849)) (node (node (lf 720662262378037388) (lf 14362001448) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166948361) (lf 1004400584578973734) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129722662957) (lf 8707754996888236507156) (lf 62129722662957) (lf 62129722662957)) (lf 3326269))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 7600878312461798129716) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 6124949611188743929864) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 7969885253729721565240) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 819740897712603164) (lf 9731956875) (lf 9731956875)) (node (lf 101717107859607) (lf 131954281152576) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 9002902895471056437256) (lf 778327) (lf 778327)) (lf 68727732019293)) (node (node (lf 12416376981) (lf 9298275991627431346204) (lf 12416376981) (lf 12416376981)) (node (lf 11658900736126092673052) (lf 1004379691844468744) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 16577781959) (lf 8707809035685718540300) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 1269903) (lf 810743593928343596) (lf 1269903) (lf 1269903)) (node (lf 119310502109321) (lf 1004410480452206634) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960527) (lf 6789167522324991524902) (lf 7449960527) (lf 7449960527)) (lf 3424585))) (node (node (node (lf 1122313) (lf 85771570872336) (lf 1122313) (lf 1122313)) (node (lf 16107700368) (lf 8855337974269622157364) (lf 16107700368) (lf 16107700368)) (node (lf 9076798002144061472918) (lf 6789068426640514777096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 7969885260326791331908) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187983) (lf 981870486713892892) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 131954818023496) (lf 66524816023605) (lf 66524816023605)) (node (lf 9445746397716005191840) (lf 6789068428839538032652) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1056887)) (node (node (lf 972878685320429716) (lf 864790088797028392) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 614467) (lf 1004393985764278284) (lf 614467) (lf 614467)) (node (lf 136905372803303) (lf 6567806583544469602324) (lf 136905372803303) (lf 136905372803303)) (lf 3522833)) (node (node (lf 1319057) (lf 900822184887795756) (lf 1319057) (lf 1319057)) (node (lf 1663173) (lf 1004410481391730744) (lf 1663173) (lf 1663173)) (node (lf 1657395039200706664) (lf 8707836071577133973542) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424599)))) (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 1135020364117164076) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322920488879339913230) (lf 1004418178912763974) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 8560181056392919564330) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 95667175669776) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864371) (lf 9150593966940080570422) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 6789203534629336137736) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238713) (lf 9003074065242245660740) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 9297996768450533867548) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 119861129461846) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 6789203536828359393292) (lf 1876069) (lf 1876069)) (lf 8658067577)) (node (node (lf 1946329101) (lf 1008911876090232872) (lf 1946329101) (lf 1946329101)) (node (lf 7896134315035445444742) (lf 1004413777510744084) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7181262891) (lf 8117396136133673811988) (lf 7181262891) (lf 7181262891)) (lf 3309867))) (node (node (node (lf 4630585349) (lf 3539313) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532266470469812234) (lf 1135043453861691436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1974417) (lf 1099000918718709842) (lf 1974417) (lf 1974417)) (node (lf 139104933028021) (lf 9002983983354093436978) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (node (lf 134702591025301) (lf 9298167921729048674362) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567320846287716380) (lf 9002839845076273135624) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16980599027) (lf 9003074085033454960744) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 117658213859356) (lf 5838659603) (lf 5838659603)) (node (lf 4362510381) (lf 9150593986731289870426) (lf 4362510381) (lf 4362510381)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455)) (lf 17249018049)) (node (node (lf 990878240020267148) (lf 16643981352) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12101532535098123534344) (lf 1004410480183771174) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13429734148749317144620) (lf 8707773011286746021908) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506497))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 11745452175) (lf 7379535397975390371892) (lf 11745452175) (lf 11745452175)) (node (lf 47834326425623) (lf 7231754255613330292744) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 8560199078488010473528) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 10469310492) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 9150593972437638709312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 9002956938666584981512) (lf 1827031) (lf 1827031)) (lf 8389566557)) (node (node (lf 14564139159) (lf 105557411594280) (lf 14564139159) (lf 14564139159)) (node (lf 516143) (lf 1004400582565707784) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 8560280119092047478796) (lf 1908841) (lf 1908841)) (lf 3211529)) (node (node (lf 1564823) (lf 819754091852234796) (lf 1564823) (lf 1564823)) (node (lf 15638012041) (lf 1044957720505810986) (lf 15638012041) (lf 15638012041)) (node (lf 16175194319) (lf 8560090982201348735014) (lf 16175194319) (lf 16175194319)) (lf 3244363))) (node (node (node (lf 9740061023700435124228) (lf 864770297587630096) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 117659824472116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 7748299118475156291592) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 9002902928456405270596) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187981) (lf 95667980976156) (lf 1187981) (lf 1187981)) (node (lf 106115288719541) (lf 9298122893429356281928) (lf 106115288719541) (lf 106115288719541)) (node (lf 876647) (lf 8117234002149041668108) (lf 876647) (lf 876647)) (lf 115457138689183988937637950)) (node (node (lf 1269787) (lf 981883680853491752) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 1004403881369075724) (lf 1663171) (lf 1663171)) (node (lf 132506789388489) (lf 8117333085738890510356) (lf 132506789388489) (lf 132506789388489)) (lf 3293461)) (node (node (lf 15101075617) (lf 900825483422728236) (lf 15101075617) (lf 15101075617)) (node (lf 14832722117) (lf 972882535221231672) (lf 14832722117) (lf 14832722117)) (node (lf 1974509) (lf 7231925411090868355114) (lf 1974509) (lf 1974509)) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504774) (lf 16107044908) (lf 126455515504774) (lf 126455515504774)) (node (lf 8781650092016033906830) (lf 1062972120894373958) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 7969822200036403380274) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476885643) (lf 7896017190651223769104) (lf 11476885643) (lf 11476885643)) (node (lf 3825639445) (lf 8265006138411358617658) (lf 3825639445) (lf 3825639445)) (node (lf 120410684874907) (lf 8117369107938839773192) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956054201) (lf 8707854103567829532742) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1243008891726479364) (lf 8265006121918684200988) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1126004372998078618) (lf 138552827412566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852630117) (lf 8560090967907697573900) (lf 7852630117) (lf 7852630117)) (lf 8658034801)) (node (node (lf 85837127537679366701088780) (lf 927851479636181032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1646665) (lf 1044957719029415956) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 7305793440084505690132) (lf 16040943819) (lf 16040943819)) (lf 3227955))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 128655344124075) (lf 109962840309806) (lf 128655344124075) (lf 128655344124075)) (node (lf 12470512451469747699730) (lf 1099000919121363032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 9298276040563618513076) (lf 8707908135768241799218) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537246853) (lf 136349106503696) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796967) (lf 7896107289032050409536) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 8117450172732132589576) (lf 14832853149) (lf 14832853149)) (lf 16846315739)) (node (node (lf 1499287) (lf 136349911810076) (lf 1499287) (lf 1499287)) (node (lf 8389140525) (lf 9298240000213807661152) (lf 8389140525) (lf 8389140525)) (node (lf 7047274535) (lf 8117450174931155845132) (lf 7047274535) (lf 7047274535)) (lf 3162371)) (node (node (lf 188431) (lf 1135024762163740712) (lf 188431) (lf 188431)) (node (lf 14564270279) (lf 1004423674323501094) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091627) (lf 8707836061681529323540) (lf 139104396091627) (lf 139104396091627)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 138546787147820) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 7379562419573154644020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 7969624018563054534664) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880247) (lf 8707836081472738623544) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1134992876326158364) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 113263120072776) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695256) (lf 8707854069482969071624) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 141304224719085)) (node (node (lf 14563844233) (lf 117653515894824) (lf 14563844233) (lf 14563844233)) (node (lf 1564847) (lf 1004413776705437704) (lf 1564847) (lf 1564847)) (node (lf 66528037642281) (lf 9003056020057410568204) (lf 66528037642281) (lf 66528037642281)) (lf 3178765)) (node (node (lf 2214830097) (lf 12080021548) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 1004411580500721714) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 7969822193439333613606) (lf 16040714415) (lf 16040714415)) (lf 3359055))) (node (node (node (lf 9740205152083120300036) (lf 1116971880478474256) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 133602945179827) (lf 136351522422836) (lf 133602945179827) (lf 133602945179827)) (node (lf 15101272279) (lf 9002677715489687502856) (lf 15101272279) (lf 15101272279)) (node (lf 113643491687329514818043960) (lf 8707773037675025088580) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570207763) (lf 7379508363183486566428) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 8855446071655795523656) (lf 136902151184567) (lf 136902151184567)) (node (lf 876579) (lf 6272640659568023879692) (lf 876579) (lf 876579)) (lf 2105567)) (node (node (lf 12550643867) (lf 900819985864507432) (lf 12550643867) (lf 12550643867)) (node (lf 1459205866317692932) (lf 1004421473555382284) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1117024664621465828) (lf 6789203541226405904404) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490079)) (node (node (lf 15369412741) (lf 1080969471201902636) (lf 15369412741) (lf 15369412741)) (node (lf 1941701) (lf 1062972119954849848) (lf 1941701) (lf 1941701)) (node (lf 1990771) (lf 7231952432688632627242) (lf 1990771) (lf 1990771)) (lf 3293533)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1117010363385823276) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695889) (lf 1004423676739420234) (lf 1695889) (lf 1695889)) (node (lf 13724936103172250681396) (lf 8117450195821876772914) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1155085) (lf 7379562399781945344016) (lf 1155085) (lf 1155085)) (node (lf 12416622771) (lf 9150485882748046737466) (lf 12416622771) (lf 12416622771)) (node (lf 9224371956933029609626) (lf 7231952413996934955016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812229816) (lf 8707908153360427843666) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243022086335799300) (lf 7896107269240841109532) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 4362559517) (lf 138553095848026) (lf 4362559517) (lf 4362559517)) (node (lf 16443580645) (lf 7305739392490930634764) (lf 16443580645) (lf 16443580645)) (lf 8657969217)) (node (node (lf 88521223348365) (lf 1117002666804314152) (lf 88521223348365) (lf 88521223348365)) (node (lf 57730333745223) (lf 1098983322371915796) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234301610) (lf 8560172037099036901396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 3020251149) (lf 136351119769646) (lf 3020251149) (lf 3020251149)) (node (lf 1089988771729391762) (lf 1062977070374420584) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982748852) (lf 7453367412465659838520) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1140973575) (lf 9150666003643397701648) (lf 1140973575) (lf 1140973575)) (node (lf 93696104730989123407757334) (lf 9298059838636526469184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 7969885227341442498568) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 16846119099)) (node (node (lf 12282159239) (lf 9150593952646429409308) (lf 12282159239) (lf 12282159239)) (node (lf 8389042205) (lf 122606687084582) (lf 8389042205) (lf 8389042205)) (node (lf 15638257863) (lf 7969885229540465754124) (lf 15638257863) (lf 15638257863)) (lf 3252619)) (node (node (lf 1319055) (lf 1135030259721961512) (lf 1319055) (lf 1319055)) (node (lf 128106595147913) (lf 1062972118746890278) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 9003001981259928535060) (lf 7584211051) (lf 7584211051)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (node (lf 16107700398) (lf 109963242962996) (lf 16107700398) (lf 16107700398)) (node (lf 119311441649815) (lf 9002641686692668473352) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 9003002001051137835064) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 837755296490553372) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 35737953558569) (lf 9150512912042392404040) (lf 35737953558569) (lf 35737953558569)) (node (lf 12987084341976450662432) (lf 9003074032256896827400) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1153060609606975708)) (node (node (lf 14564139169) (lf 138546786959400) (lf 14564139169) (lf 14564139169)) (node (lf 17248559289) (lf 1062972116733624328) (lf 17248559289) (lf 17248559289)) (node (lf 108807456308923179341512744) (lf 6789149498030877360148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326221)) (node (node (lf 6510092321) (lf 12214255660) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 1044957721042681906) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 70926084186217) (lf 8707745999584586399782) (lf 70926084186217) (lf 70926084186217)) (lf 3227987))) (node (node (node (lf 13490004101) (lf 837748699420786704) (lf 13490004101) (lf 13490004101)) (node (lf 837769598330101906) (lf 8265123228703135580212) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16711950553) (lf 8117315064743311228936) (lf 16711950553) (lf 16711950553)) (node (lf 136905775554777) (lf 8117540277710028996676) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5570453523) (lf 7084369465202851627036) (lf 5570453523) (lf 5570453523)) (node (lf 16711622837) (lf 117661569302606) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 8560036924712169029644) (lf 1892581) (lf 1892581)) (lf 2056415)) (node (node (lf 12550627467) (lf 1135007169977434152) (lf 12550627467) (lf 12550627467)) (node (lf 1026930679425286276) (lf 1099000914021089292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1117024664621449416) (lf 8117369114535909539860) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260711)) (node (node (lf 15302295684) (lf 963880277192015916) (lf 15302295684) (lf 15302295684)) (node (lf 1941645) (lf 1004418178778546244) (lf 1941645) (lf 1941645)) (node (lf 7852679219) (lf 8707691958588081111082) (lf 7852679219) (lf 7852679219)) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 13825065004) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 1098986074036666436) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 8560172049193664806954) (lf 16443662515) (lf 16443662515))) (node (node (lf 5033271307) (lf 1008885487811002384) (lf 5033271307) (lf 5033271307)) (node (lf 1482805) (lf 9150485880549023481910) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 7305676339897124077576) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 9003002007648207601732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (node (lf 3959775259) (lf 8265105228598277226574) (lf 3959775259) (lf 3959775259)) (node (lf 1990887) (lf 7969759128750899150860) (lf 1990887) (lf 1990887)) (lf 1958079)) (node (node (lf 1946378261) (lf 900825483422728232) (lf 1946378261) (lf 1946378261)) (node (lf 98531217821732469624815622) (lf 1004403881905946644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960491) (lf 7305739396888977145876) (lf 7449960491) (lf 7449960491)) (lf 3162411))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1117015860944044076) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646737) (lf 1004423677276291154) (lf 1646737) (lf 1646737)) (node (lf 136905641320629) (lf 8117477217419641045042) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9887652997286160605194) (lf 8265042144118633463824) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 134702322573461) (lf 138550948364346) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 8117396129536604045320) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615723) (lf 8707908158857985982556) (lf 8389615723) (lf 8389615723))) (node (node (lf 12147990677) (lf 9298059818845317169180) (lf 12147990677) (lf 12147990677)) (node (lf 3959791645) (lf 138554572243056) (lf 3959791645) (lf 3959791645)) (node (lf 16443547845) (lf 8560117989505461846028) (lf 16443547845) (lf 16443547845)) (lf 17249050817)) (node (node (lf 8117288054694580748428) (lf 14630469672) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 860288695038050342) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 9002902902068126203924) (lf 68727060930605) (lf 68727060930605)) (lf 3350935))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 100067638165556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 6272523563778688778248) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 8117459206319666413624) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731956871) (lf 837755296490520604) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 136352327729216) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 8560199052099731406856) (lf 778319) (lf 778319)) (lf 70926889492573)) (node (node (lf 14563860629) (lf 98959536521256) (lf 14563860629) (lf 14563860629)) (node (lf 532543) (lf 1004384089891045384) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 8117540246923703418892) (lf 16577781927) (lf 16577781927)) (lf 3326211)) (node (node (lf 1564827) (lf 864786790262095916) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 1004418177033715754) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 7231889380094826070054) (lf 7449731119) (lf 7449731119)) (lf 3457353))) (node (node (node (lf 22541129293829) (lf 9297861653864642740240) (lf 22541129293829) (lf 22541129293829)) (node (lf 1466419) (lf 9298059832039456702516) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 7231790284410349322248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122649) (lf 8117459212916736180292) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 88520417976457) (lf 1008892084880769052) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279119913) (lf 136352864600136) (lf 66524279119913) (lf 66524279119913)) (node (lf 843877) (lf 7231790286609372577804) (lf 843877) (lf 843877)) (lf 1056879)) (node (node (lf 972878684649324680) (lf 900818886352863272) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 680003) (lf 801717703714160652) (lf 680003) (lf 680003)) (node (lf 132506789404873) (lf 6789167512429386874900) (lf 132506789404873) (lf 132506789404873)) (lf 3178773)) (node (node (lf 1581217) (lf 12482723884) (lf 1581217) (lf 1581217)) (node (lf 1810635) (lf 1004411580903374904) (lf 1810635) (lf 1810635)) (node (lf 16175194345) (lf 8560280133385698639910) (lf 16175194345) (lf 16175194345)) (lf 3473751)))) (node (node (node (node (lf 155655) (lf 3178857) (lf 155655) (lf 155655)) (node (lf 127005338427527) (lf 14362001452) (lf 127005338427527) (lf 127005338427527)) (node (lf 13893198023) (lf 1004421477447696454) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 8707836073776157229098) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 6862999522521609830416) (lf 11476770955) (lf 11476770955)) (node (lf 3557187605) (lf 9298276005921082507318) (lf 3557187605) (lf 3557187605)) (node (lf 138003542139091) (lf 7231925392399170682888) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641107641) (lf 8117540278809540624454) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14161436819) (lf 7379562406379015110684) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 123159664394326) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 7231925394598193938444) (lf 7315726437) (lf 7315726437)) (lf 8658067569)) (node (node (lf 51129237020685) (lf 1080969471201902632) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486430125394151096454) (lf 1004418175557320724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 8560117993903508357140) (lf 16040960235) (lf 16040960235)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3178869) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 7379508373079091216430) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069697294480) (lf 1004423677678944344) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 136905641205941) (lf 8560280139982768406578) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537246859) (lf 119856431841296) (lf 10537246859) (lf 10537246859)) (node (lf 16443154581) (lf 9298276008120105762874) (lf 16443154581) (lf 16443154581)) (node (lf 1567320846489067548) (lf 7305793433487435923464) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 16980599019)) (node (node (lf 5838921751) (lf 119857237147676) (lf 5838921751) (lf 5838921751)) (node (lf 4362510365) (lf 9298167939321234718810) (lf 4362510365) (lf 4362510365)) (node (lf 7449944167) (lf 7453367388276404027404) (lf 7449944167) (lf 7449944167)) (lf 17248952513)) (node (node (lf 990879889489035404) (lf 16912449576) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12101532535098123517960) (lf 1004411579695415334) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314407980) (lf 9002920916466635718676) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 7600896326860307644468) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 7305541231908302716936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 7969939296925250109496) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 1008892084880736284) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 9298167925027583557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 8560262102494514708488) (lf 1827023) (lf 1827023)) (lf 8389501021)) (node (node (lf 10805747849) (lf 109955994976296) (lf 10805747849) (lf 10805747849)) (node (lf 1581247) (lf 1004403881100640264) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 8707854071681992327180) (lf 66528037642343) (lf 66528037642343)) (lf 3260681)) (node (node (lf 1826967) (lf 837768490630152236) (lf 1826967) (lf 1826967)) (node (lf 8560262138234951729288) (lf 1062972119015325738) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175194287) (lf 9002812839971183280166) (lf 16175194287) (lf 16175194287)) (lf 3260747))) (node (node (node (lf 9740205138888510980100) (lf 900799095143464976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 92487031319405306755432466) (lf 119858847760436) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526426882121) (lf 8117233999950018412552) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 7969903274725300846660) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187977) (lf 9297942725255005323292) (lf 1187977) (lf 1187977)) (node (lf 12416639157) (lf 8265123239698251857992) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 8559955859918876213260) (lf 942183) (lf 942183)) (lf 2105595)) (node (node (lf 6107144219) (lf 1080962874132037672) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 1004410478438940684) (lf 1728707) (lf 1728707)) (node (lf 136904835899593) (lf 8560054943508725055508) (lf 136904835899593) (lf 136904835899593)) (lf 3326229)) (node (node (lf 319523) (lf 927847081589604396) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 1004421476508172344) (lf 15906463941) (lf 15906463941)) (node (lf 17248952553) (lf 8117369126630537445418) (lf 17248952553) (lf 17248952553)) (lf 3359067)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 16643981356) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695945) (lf 1099000917913403462) (lf 1695945) (lf 1695945)) (node (lf 68727597867061) (lf 9002839868166017318962) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624369291) (lf 9297969740255699828752) (lf 13624369291) (lf 13624369291)) (node (lf 7852204085) (lf 9150449853951027707962) (lf 7852204085) (lf 7852204085)) (node (lf 138003407855771) (lf 8560090965708674318344) (lf 138003407855771) (lf 138003407855771)) (node (lf 136904835801273) (lf 8707908146763358076998) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1243022086335799314) (lf 9150449837458353291292) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1126004372998013082) (lf 123159932829786) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693637) (lf 8707664920497642422284) (lf 7315693637) (lf 7315693637)) (lf 8658034785)) (node (node (lf 86322065875085) (lf 13422362664) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 1062930883168165908) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250187) (lf 7453367392674450538516) (lf 16846250187) (lf 16846250187)) (lf 3277107))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 128654538793098) (lf 113261375242286) (lf 128654538793098) (lf 128654538793098)) (node (lf 12470512453668770955282) (lf 1044957723861254236) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1135043461982863540) (lf 9003056040948131495986) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 702640716170477700) (lf 138548129792016) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 30239992635415) (lf 8265042170506912530496) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980386013) (lf 8560172030501967134728) (lf 16980386013) (lf 16980386013)) (lf 16846315707)) (node (node (lf 1761431) (lf 138548935098396) (lf 1761431) (lf 1761431)) (node (lf 8389140509) (lf 9298276029010826690656) (lf 8389140509) (lf 8389140509)) (node (lf 6912794663) (lf 8560172032700990390284) (lf 6912794663) (lf 6912794663)) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 1008926169741606952) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 1044940128051331110) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091621) (lf 9002983966861419020308) (lf 139104396091621) (lf 139104396091621)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 11677319203) (lf 13355786375) (lf 13355786375)) (node (lf 12953444497) (lf 105565196386356) (lf 12953444497) (lf 12953444497)) (node (lf 135804250415315) (lf 8117197971152999383048) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781975) (lf 9002983986652628320312) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 783712100156801052) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 7896134315027861192776) (lf 35737953558581) (lf 35737953558581)) (node (lf 12986944728738600517664) (lf 9003001974662858768392) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 141304224719069)) (node (node (lf 14564139157) (lf 123151745122344) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 1004418174752014344) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 9003074034455920082956) (lf 62129453998121) (lf 62129453998121)) (lf 3244301)) (node (node (lf 6509830173) (lf 1135006070465789996) (lf 6509830173) (lf 6509830173)) (node (lf 58829174300683) (lf 1004418177570586674) (lf 58829174300683) (lf 58829174300683)) (node (lf 8855513644349823500462) (lf 8707691956389057855526) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457359))) (node (node (node (lf 9731907719) (lf 1134986279256391696) (lf 9731907719) (lf 9731907719)) (node (lf 102816485367955) (lf 138550545711156) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564384969) (lf 6789149491433807593480) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445145505848) (lf 9002920942854914785348) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3422740499) (lf 7600869292068403839004) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 9150593976835685220424) (lf 16711622839) (lf 16711622839)) (node (lf 942147) (lf 6789149493632830849036) (lf 942147) (lf 942147)) (lf 2105535)) (node (node (lf 14698127515) (lf 1008906378532012072) (lf 14698127515) (lf 14698127515)) (node (lf 11953940559313576148996) (lf 1004423672578670604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461640) (lf 7231925398996240449556) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3522847)) (node (node (lf 1474692) (lf 1116998268757737516) (lf 1474692) (lf 1474692)) (node (lf 1613965) (lf 1099000916973879352) (lf 1613965) (lf 1613965)) (node (lf 7986913395) (lf 7453313361573549899818) (lf 7986913395) (lf 7986913395)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1008926169741606956) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174932169) (lf 1044957722653294666) (lf 16174932169) (lf 16174932169)) (node (lf 13724918087124272316468) (lf 8560172053591711318066) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 24740957921293) (lf 9150449830861283524624) (lf 24740957921293) (lf 24740957921293)) (node (lf 101716973740181) (lf 9298059835337991585850) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 7305739390291907379208) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9187586568371679461560) (lf 8560280160873489334360) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10537312403) (lf 8043681221830785957916) (lf 10537312403) (lf 10537312403)) (node (lf 8389140539) (lf 131956428636256) (lf 8389140539) (lf 8389140539)) (node (lf 15638241477) (lf 7453313345080875483148) (lf 15638241477) (lf 15638241477)) (lf 8657838145)) (node (node (lf 121506840682645) (lf 1135017065582231592) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933166964745) (lf 1099000914557960212) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 8707745989688981749780) (lf 1941613) (lf 1941613)) (lf 3424567))) (node (node (node (lf 1155205) (lf 3424633) (lf 1155205) (lf 1155205)) (node (lf 7315234859) (lf 138550143057966) (lf 7315234859) (lf 7315234859)) (node (lf 1089990970752647314) (lf 1099005867393450088) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 7969876246530466807864) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 9298275985030361579536) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 8117459179931387346952) (lf 1826911) (lf 1826911)) (lf 9298289549712696230074)) (node (node (lf 14429642887) (lf 9298167905236374257692) (lf 14429642887) (lf 14429642887)) (node (lf 8388976669) (lf 122608834625599) (lf 8388976669) (lf 8388976669)) (node (lf 15638257831) (lf 8560181039900245147660) (lf 15638257831) (lf 15638257831)) (lf 3260675)) (node (node (lf 1564833) (lf 1117024657037197352) (lf 1564833) (lf 1564833)) (node (lf 14564270277) (lf 1098983323579875366) (lf 14564270277) (lf 14564270277)) (node (lf 7584211047) (lf 8707908119275567382548) (lf 7584211047) (lf 7584211047)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 6641530507245635469328) (lf 13355901063) (lf 13355901063)) (node (lf 16107552912) (lf 7896107282434980642868) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 6124985639985762959368) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 8707908139066776682552) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 864776894657429532) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 117661166649416) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101305049) (lf 6124985642184786214924) (lf 15101305049) (lf 15101305049)) (lf 1153060609606910172)) (node (node (lf 14564139145) (lf 11677319208) (lf 14564139145) (lf 14564139145)) (node (lf 1153027620231119008) (lf 1099000913752653832) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751456828358694338600) (lf 7231871355800711905300) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375377)) (node (node (lf 1319069) (lf 1008906378532012076) (lf 1319069) (lf 1319069)) (node (lf 14698537163) (lf 1062972119552196658) (lf 14698537163) (lf 14698537163)) (node (lf 1657386792662171752) (lf 9002893904764476096550) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277139))) (node (node (node (lf 13490069641) (lf 864770297587662864) (lf 13490069641) (lf 13490069641)) (node (lf 1089973376620331187) (lf 7379562420672666271798) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16711885001) (lf 8560036922513145774088) (lf 16711885001) (lf 16711885001)) (node (lf 136905775554745) (lf 8560262135479863541828) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659219) (lf 100066027552796) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 119860592590926) (lf 16711688377) (lf 16711688377)) (node (lf 1925349) (lf 8707610877302113878028) (lf 1925349) (lf 1925349)) (lf 2056383)) (node (node (lf 14698111115) (lf 864793387331960872) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 860278798225293332) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8560090972305744085012) (lf 1925227) (lf 1925227)) (lf 3309863)) (node (node (lf 15302295684) (lf 1008916274136809516) (lf 15302295684) (lf 15302295684)) (node (lf 15906611397) (lf 1004421477313478724) (lf 15906611397) (lf 15906611397)) (node (lf 7718199347) (lf 9002839863767970807850) (lf 7718199347) (lf 7718199347)) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3260771) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1008919572671741996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 1099000917779185732) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 8707746001783609655338) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 1116971880478507024) (lf 5033517067) (lf 5033517067)) (node (lf 3825639475) (lf 119858981978166) (lf 3825639475) (lf 3825639475)) (node (lf 104576584825608357357961242) (lf 8560054936911655288840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283609) (lf 8707908145663846449220) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 8264979100320919928860) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 8265123242996786741326) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 8560054939110678544396) (lf 1990891) (lf 1990891)) (lf 9445859000902036996286)) (node (node (lf 2214830101) (lf 12885426216) (lf 2214830101) (lf 2214830101)) (node (lf 118211393167559) (lf 1004410478975811604) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255266891) (lf 7453313349478921994260) (lf 8255266891) (lf 8255266891)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622626) (lf 1135030259721961516) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1974497) (lf 1044957723190165586) (lf 1974497) (lf 1974497)) (node (lf 139104664576181) (lf 9002920932959310135346) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9887652997285959254020) (lf 8855337954478412857360) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416622741) (lf 8265123232001670463546) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057693) (lf 8560117987306438590472) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 9003056064037875679324) (lf 8389615707) (lf 8389615707))) (node (node (lf 12147925125) (lf 7896134290838605381660) (lf 12147925125) (lf 12147925125)) (node (lf 8389091373) (lf 138555109113976) (lf 8389091373) (lf 8389091373)) (node (lf 2007269) (lf 8707691942095406694412) (lf 2007269) (lf 2007269)) (lf 17249018097)) (node (node (lf 990879889489084564) (lf 15033172008) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 57730333745161) (lf 1004403883113906214) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314408036) (lf 8117477200926966628372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440961))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 8855256909476329340980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106488855) (lf 6567671468958578475016) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 8560181064089500958776) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 864776894657396764) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 9002920909869565952008) (lf 1843423) (lf 1843423)) (lf 68727329366109)) (node (node (lf 12416376969) (lf 100059182366760) (lf 12416376969) (lf 12416376969)) (node (lf 516155) (lf 860278797419986952) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 8560262104693537964044) (lf 15503777959) (lf 15503777959)) (lf 3350935)) (node (node (lf 1826971) (lf 900815587817930796) (lf 1826971) (lf 1826971)) (node (lf 15638143177) (lf 1004421475568648234) (lf 15638143177) (lf 15638143177)) (node (lf 16175194347) (lf 8707628905994274553894) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 40133315338245) (lf 79167790317584) (lf 40133315338245) (lf 40133315338245)) (node (lf 32439284441139) (lf 113261777895476) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777753) (lf 7305577260705321746440) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 8560181070686570725444) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731940489) (lf 1116978477548273692) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 7453151215494289850380) (lf 876645) (lf 876645)) (lf 1007727)) (node (node (lf 972878685320429704) (lf 927840484519739432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1614019) (lf 801717705861644300) (lf 1614019) (lf 1614019)) (node (lf 136904835915977) (lf 7231889370199221420052) (lf 136904835915977) (lf 136904835915977)) (lf 3227925)) (node (node (lf 1843361) (lf 1008908577555300396) (lf 1843361) (lf 1843361)) (node (lf 1941707) (lf 1004413779926663224) (lf 1941707) (lf 1941707)) (node (lf 1974511) (lf 8707908129171172032550) (lf 1974511) (lf 1974511)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3211625) (lf 155659) (lf 155659)) (node (lf 100067236438150) (lf 14630469676) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893197967) (lf 1004423676470984774) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 8707908131370195288106) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 7379508356586416799760) (lf 13624254603) (lf 13624254603)) (node (lf 7852171315) (lf 7379562422871689527354) (lf 7852171315) (lf 7852171315)) (node (lf 138003542139035) (lf 7453286321284087955464) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956185305) (lf 8560262136579375169606) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 131955757547606) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852597349) (lf 7453286323483111211020) (lf 7852597349) (lf 7852597349)) (lf 8658067553)) (node (node (lf 6241361941) (lf 1116998268757737512) (lf 6241361941) (lf 6241361941)) (node (lf 8486466154191170060422) (lf 1004421474092253204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846266603) (lf 8707691946493453205524) (lf 16846266603) (lf 16846266603)) (lf 3522863))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 98967723868206) (lf 102816082649227) (lf 102816082649227)) (node (lf 1728595) (lf 1044957723592818776) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 8707854092572713254962) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 86321394720901) (lf 123154966773776) (lf 86321394720901) (lf 86321394720901)) (node (lf 1098979476296319124) (lf 7600959383852160712768) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101305051) (lf 7453367386077380771848) (lf 15101305051) (lf 15101305051)) (lf 16980599003)) (node (node (lf 1237139) (lf 123155772080156) (lf 1237139) (lf 1237139)) (node (lf 8389140533) (lf 9298276025712291807322) (lf 8389140533) (lf 8389140533)) (node (lf 7986815079) (lf 7748515293456293724172) (lf 7986815079) (lf 7986815079)) (lf 17248821441)) (node (node (lf 270359) (lf 1008923970718318632) (lf 270359) (lf 270359)) (node (lf 13490512069) (lf 1004418176765280294) (lf 13490512069) (lf 13490512069)) (node (lf 13429788191944845590572) (lf 9002956945263654748180) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 102266661453876) (lf 11745419407) (lf 11745419407)) (node (lf 103367511432038939215151126) (lf 7453115184498247565320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 8117540271112959230008) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 1080949679992406044) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 9150666030031676768320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 8707836055084459556872) (lf 1843297) (lf 1843297)) (lf 139105067245805)) (node (node (lf 14563942549) (lf 113254932512808) (lf 14563942549) (lf 14563942549)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 66527500754985) (lf 9003001976861882023948) (lf 66527500754985) (lf 66527500754985)) (lf 3293449)) (node (node (lf 8191210140627507527822) (lf 864790088797028396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1099000916034355242) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 7231952430489609371686) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 9664004112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 123157382692916) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769417) (lf 8559955857719852957704) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445950943320) (lf 8117477227315245695044) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1204243) (lf 6862999529118679597084) (lf 1204243) (lf 1204243)) (node (lf 136901614297269) (lf 8855419050058031251528) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 8707529812508821061644) (lf 942187) (lf 942187)) (lf 2105591)) (node (node (lf 10537361555) (lf 1135006070465789992) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1004411577950584844) (lf 1613893) (lf 1613893)) (node (lf 136905372803273) (lf 8707628896098669903892) (lf 136905372803273) (lf 136905372803273)) (lf 3391773)) (node (node (lf 352291) (lf 12885426220) (lf 352291) (lf 352291)) (node (lf 14832722061) (lf 1004423675531460664) (lf 14832722061) (lf 14832722061)) (node (lf 1974505) (lf 8707664936990316838954) (lf 1974505) (lf 1974505)) (lf 3244381)))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 16912449580) (lf 31338833174537) (lf 31338833174537)) (node (lf 1843407) (lf 1004418179181199434) (lf 1843407) (lf 1843407)) (node (lf 13724936103172250681444) (lf 7453367409167124955186) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13624500363) (lf 7084369458605781860368) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864341) (lf 9298023806540972556346) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407790235) (lf 8707664918298619166728) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445854497302812360920) (lf 9003056051943247773766) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1243022085866012676) (lf 9298023790048298139676) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 4362559541) (lf 131956025983066) (lf 4362559541) (lf 4362559541)) (node (lf 7852564549) (lf 9002812825677532119052) (lf 7852564549) (lf 7852564549)) (lf 8658034753)) (node (node (lf 121506572230805) (lf 1008916274136809512) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 1062930883168428052) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 7748515297854340235284) (lf 16846250155) (lf 16846250155)) (lf 3309875))) (node (node (node (lf 1122437) (lf 3342709) (lf 1122437) (lf 1122437)) (node (lf 128655344099466) (lf 123156980039726) (lf 128655344099466) (lf 128655344099466)) (node (lf 1089990970954113218) (lf 1062972122370768988) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1117027414004498612) (lf 9003074055346641010738) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 9150593946049359642640) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 8855337980866691924032) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101304989) (lf 8707745983091911983112) (lf 15101304989) (lf 15101304989)) (lf 16846250203)) (node (node (lf 12282159251) (lf 9150548916650155622428) (lf 12282159251) (lf 12282159251)) (node (lf 3557138461) (lf 9298276037806919712880) (lf 3557138461) (lf 3557138461)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463)) (lf 3219847)) (node (node (lf 1319067) (lf 1080987063388209192) (lf 1319067) (lf 1319067)) (node (lf 128107668906183) (lf 1044957720237375526) (lf 128107668906183) (lf 128107668906183)) (node (lf 16980517101) (lf 8560280123490093989908) (lf 16980517101) (lf 16980517101)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 11677491246) (lf 11208351879) (lf 11208351879)) (node (lf 16174817455) (lf 9298023803242437673012) (lf 16174817455) (lf 16174817455)) (node (lf 119311441748119) (lf 8559919828922833928200) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 8560280143281303289912) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 810733698323677212) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 8043708267617806041160) (lf 31339772813353) (lf 31339772813353)) (node (lf 106390194929471084095537184) (lf 8707908112678497615880) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 9445872513900345131228)) (node (node (lf 12416458889) (lf 131948911886376) (lf 12416458889) (lf 12416458889)) (node (lf 11806492703664705568800) (lf 1004423672310235144) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500509225) (lf 6272640663966070390804) (lf 66527500509225) (lf 66527500509225)) (lf 3260685)) (node (node (lf 4362346513) (lf 864791188308672556) (lf 4362346513) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1004421476105519154) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 7305793449980110340134) (lf 1974385) (lf 1974385)) (lf 3490127))) (node (node (node (lf 13490004103) (lf 810727101253910544) (lf 13490004103) (lf 13490004103)) (node (lf 133603213615283) (lf 8265105214304626065460) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711885015) (lf 7231871349203642138632) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955257345633878072) (lf 8560235113882099269700) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3422773267) (lf 98966515908636) (lf 3422773267) (lf 3422773267)) (node (lf 12953526453) (lf 9298167929425630068808) (lf 12953526453) (lf 12953526453)) (node (lf 942115) (lf 7231871351402665394188) (lf 942115) (lf 942115)) (lf 2056439)) (node (node (lf 12550627475) (lf 1080963973643681832) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 1044957718492545036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1117020816129425608) (lf 7453286327881157722132) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162407)) (node (node (lf 1867956) (lf 1135012667535654956) (lf 1867956) (lf 1867956)) (node (lf 1941725) (lf 1004411581708681284) (lf 1941725) (lf 1941725)) (node (lf 8255348851) (lf 7969822195638356869162) (lf 8255348851) (lf 8255348851)) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 1333096278779019272) (lf 1117012562409111596) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13893181585) (lf 1062972121162809418) (lf 13893181585) (lf 13893181585)) (node (lf 13724936101522781798452) (lf 8707746006181656166450) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 80999653353768227677749252) (lf 9298023783451228373008) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 134702591025331) (lf 119859250413626) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810525) (lf 7453313342881852227592) (lf 1810525) (lf 1810525)) (node (lf 9445854497302006923448) (lf 8707908156658962727000) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12147925139) (lf 8265042150715703230492) (lf 12147925139) (lf 12147925139)) (node (lf 3959857197) (lf 136354475212896) (lf 3959857197) (lf 3959857197)) (node (lf 1908965) (lf 7748461250260765179916) (lf 1908965) (lf 1908965)) (lf 17249050873)) (node (node (lf 121506840682637) (lf 13825065000) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 860280998456541222) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722712109) (lf 9002893894868871446548) (lf 62129722712109) (lf 62129722712109)) (lf 3178809))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 59926403964941) (lf 7084369478396991160372) (lf 59926403964941) (lf 59926403964941)) (node (lf 8929206034056095482002) (lf 1099008066416705644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 8560172056890246201400) (lf 8121147507) (lf 8121147507))) (node (node (lf 5301739535) (lf 85764860084252) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 8560181037701221892104) (lf 794719) (lf 794719)) (lf 2072701)) (node (node (lf 14429905047) (lf 9150666010240467468316) (lf 14429905047) (lf 14429905047)) (node (lf 11658630516849915559964) (lf 122609640030271) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 16040911047) (lf 9002920912068589207564) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 1826977) (lf 1135039055815114792) (lf 1826977) (lf 1826977)) (node (lf 15638012101) (lf 1099000915765919782) (lf 15638012101) (lf 15638012101)) (node (lf 7584211023) (lf 9003056024455457079316) (lf 7584211023) (lf 7584211023)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 7084252365015470014480) (lf 13356032135) (lf 13356032135)) (node (lf 131954281660560) (lf 8043681235024925491252) (lf 131954281660560) (lf 131954281660560)) (node (lf 8191327264458147414166) (lf 6272559592575707807752) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 9003056044246666379320) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 900805692213264412) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524279136297) (lf 119860189937736) (lf 66524279136297) (lf 66524279136297)) (node (lf 17248821465) (lf 6272559594774731063308) (lf 17248821465) (lf 17248821465)) (lf 1139548161054703836)) (node (node (lf 828750302433935496) (lf 819754091852234792) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 565315) (lf 1004384090159480844) (lf 565315) (lf 565315)) (node (lf 108807751488355205487591464) (lf 8707610881700160389140) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457297)) (node (node (lf 10805813393) (lf 1116992771199516716) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 1098983324385181746) (lf 13893197963) (lf 13893197963)) (node (lf 1657395039200723052) (lf 8560181054193896308774) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293523))) (node (node (node (lf 900799099506311300) (lf 900799095143497744) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089971177462849682) (lf 105565330604086) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1117015867454570696) (lf 8707610875103090622472) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905775456473) (lf 8707836088069808390212) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 9150404801462079504412) (lf 10403094675) (lf 10403094675)) (node (lf 1116998273120780468) (lf 123159127523406) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 9002758782482003574796) (lf 1990885) (lf 1990885)) (lf 2023663)) (node (node (lf 14698373275) (lf 900822184887795752) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1004393986301149204) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 8707664924895688933396) (lf 7315742795) (lf 7315742795)) (lf 3326247)) (node (node (lf 1368103) (lf 1080973869248479276) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1004423676336767044) (lf 15906414733) (lf 15906414733)) (node (lf 16577896691) (lf 7305793452179133595690) (lf 16577896691) (lf 16577896691)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p26946 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13c628080370046148c72984fd17d62fb411e8df7046a08dc12581f509e209d415740e581ca0144027801517d62fb42948e3d005e00c46908d8901ce0fbe05a81950336073a072c051009e00542938e550a1613f45f58bed0a5238f42918e531e1a37dc7878d21046a08dc12180e5039e05cc07387be81cb1b2402a8e43072e014c6e981ed0a620d84022801501ca02d40cd83751b121ec43da87b705321cd439d873f07de1ddc40b88330b4e08142a986209e1f14a471e85231ca6015472183970a620d84022850b06ea1ec439a87bd0706100c120850b0a46394c1ba87b50e761fbc2938e550a0213f4770857f1c920f8424086c907ca393c0c884aa9dc3142c2918ee11ca53c362948e3d0a46394c2c080551c860e5c1b085271caa142c11e8ee09e170dd42d78f098f6a3c1e41c88169e0b090c06a85d704b93c0e2948e3c9e0310ec7264eeb8d92187a3c2ceeb0f0913c6280803509e13bd61c98ef49dff100c2068e430a6201241c144f18046053403343ef8afe392427884ef07de3aec72787b70d8e3bf639f88330c3d3bee32c813f05993be611f8ef78a46394a77acef1003a005c1d28ca31de703b403f4ef18a3e3942777c7c71dd7210c3d84edf803a005c28f8e510a5238f477583a51dbd3bae2918e530b0214a471e835f0a4e3954770c3750f6a1cec40b8ee69dbf01fc6514ed7803a005c03f4ecf86be3aec6c48beb17da0dd4017802b1a42328c0448ec9829a05040e74ebb8a2e00c41bc4e7181e6046271dc659027e11823b4c81f0ed130160c680a8933f19d43cd884b10751f3e28f81f68f7f023405a45b1878e15c42d6c67f0d1e1c1a273c2c305d3016c10a42038b62139c2d640ff8afe16ba07ec08d049208d2033c0ff01fa073a032c0d5017e019403380bd04061efc0128ee1005600a44cf82e907f63672174c02503f2009476e802b0a16149c2918e8b1c8219a43e78e7105d1267e01580251d9207e23e7c5331b8a15743e4c7cf0eed1efe775802b004e009469b879f8a4607e2101c0bd00ce019405f80d5016e080c4cf46e1899a174c20946df8dbe1bb43704779854a3ada101c2031dd600ac01480250012001c00280030f3e0fa46ca857f07b21f243e587370e761de43df87931b8a3bbc1748d5d1b2602b41b4805f0a8e07e40fa8023042a149c14282710562367c6ba85fb04d51e7e01281f90a4e140427d802b004a0024001879f180a301c1f48e750afe0f643e487370ef21efc6e28eef1bba0ba47358195033602b475d479f804a3b740158e3b0f3e0ba275dc1cf026e25c271dc50d0012000c2998dc50eee1de439a8737101a1f242ae866907d23b7c71d4e71804a1e7e09281f48eff08f43cf420384063bac015802503f2147c2938e8884073bac10147478e8e1dfa101c02503f20094014802b1d76144c004800309fe147c76e83e907f238fc7388e810afe0f6436387c70f921cd439b88150ef2169c2eb82031dae3764702824904b9080e003800104060ac41598e1d02020a8413f4ebb9db6366a4cfc0bf00ca02f44cf8eba9d9b3b3c3c2499f8a52009476c8415133d208642588209d7f210c3e34ebb80ce0194015802700520094003800519ca3bc42898ebb1dba3afc68c8cf70cd207e40fa84fb050a3b342fd86c90c3220b439a87910fa209ac68182b104920842778c02b004e00a40128ce51a723b961568ee38a4e07ea700c7350f79371600380010a6608123e8c007000a0a3c77247cf908620323d0c8430f091e7e00380030b0208a23a1c135039d0ba60158029004a02d400e808d011e0ba46b38d9507f6162c6ce81f90a1a149c3a142e9804a07e40128edd0012000c27d85270a461e7c6ed8e071ce63a2c72082150b160f6433481f505621f4414282e90e8e1e823cfc5270a1613ec0128edd1c021d0c6e28ee31be6382410a87c7052a19a43cf47438012001c001823d04521e143c587350e8620543e785af07b21b2473a4e018b0215fc700479f85621cd43cf82e88fbb1cfc3ee4eef8012000429883829ddb017c2a382b104293bae0128ee09dd31cdc4074ee78d9216ba772c3030bf609b276bc02b0012000c285851f1d9239c42c083f907b23a043e386cd0e6a08f476b47958e7e1e52771c009000638041fd83d90afe381a770c52903f13b7e2bf83d89d7f00040038533040a1ddc39a880d0056009c014802519ca3b7468c8ee103fa0a1476682ad1dbe3afa770c50b0a4e157476fc6691a713b7615381f49db7147c0fc4ed986ce0dea75dc0270056009475d4ed7902a16ba76acec30f153b4e1b383bf06f53b463e38ecf90862052766cce505423432765c70d0bc13b2628f85290a463a1a763c5ef0ae93b1608081289d871d0c3e74ebf800e000415982e91d7e080a760c8430eed3afe3bb88430f3d39c628f85291ce13aee75d81f88f0f20e43c34ebd820604a275dc51f0a5234d2541c0e10ebf1ff409dc8270ebd04e609c813d004504de09d8137004525e6098812f004525c602f8214853b0a7431dc10104fd18d631d84ff0c690b564b882e305aa0b844bc497192e22a0c16b898e92e30b641728970915f0c7c54848ab916622bc23588aa9d730e3c20a83909d6f040475ac60504fd3ace0ee813302cd3ac628786690c2d3abe0dd81c3035132ee1cb83a5074232ea756c05700b6073a1b9c35f06e5) (q (ReplayFast.packedGroup 6 0x7e20c9c24103253dde0f1815e9eeb1ac418844db897e136a1bdc03906f53dce26584c708fd3dc629e85769edf17242e385089edb0d4409982c89ed71fec41ec83f107931b6636818f03223102636cc6d031631527b4c53d0ae5179612885e504b525c629489709ecf0d7c01881171e320dda21dc60f087527a64f4891512120c644734f6589961bf47ab865508c510ee086843a952b0dac2cc850893d32a544fa831b13d10c4e1a783129ec706dc0e0815e9ec306fc0e6815e9ebf3d447aec1dd0382069a7adc10308793d667a98f5780a608527aac4c9099610da7a9c5450a821c1a135c1f104d53d460ee815e952b0c941988a949e9f0db4081843a9e9b1ac418947bd8e421ef21aec72506b93d2e1b6843a9e93204c3a7c7f50e9d3d1e0f181669e8b04cc1674f43869a07941ae4315869e0c527a0c34f0d620c5279fc17303513cf62cc8097046d3cc67988f349e7714442ae4f398ba2173c2844f37888611c279ac1ef010608aa731cf351cfa0e7c7314785847e1e1275cceb907993cd61d283991d1d3cce1d2851106ed3cc63d087529e5f1bdc376869e9e5b04d42304f2b805e0de2794c1b703820582793c1ef010e08aa1bcc51506f11e1628a858106be07bc041802f04561e141bc47b98fea1ee2792c1b70382059a791c5291e43010c0fd4f1f8a4e18ca3b5c7f50ed517b62f685e50e0d3c7601e81f483fb00f40fe4f1b86be063475d873f1e331eec3b6c7a50ed925c602181f88d7b13f427f86bc8dfb151c4b8420d8dfa1be410682529e2f0d3439781eb06b93c1639286dc848b17041a580bd04893c0e25f871909b13c0615681689dcf144c7734eff8f221d9277cce4d0e3e1c1a77bc369099a132c1c846918d021a443834ef1810e08a23c8c8430f213b861538169807e07ea0b2c165037205a276fc10d087d0ae61a482b886eb00ac1ba806d0e6b1cd43d9480f868a203a767c02b06e91e36425878c908f12fc26c81930ff21dbe423876e9cab0794727c13502cd208638c84bf0b7e102c2f088210fa5393635686ab0a1139261a6835c8913146c345857282db05b42444e13897e076c40784d91bef1eac3ffc8010ffd2fae28f8845807a07e240bc34905b6203e0ed83568fdf04cc0f282f102cd1ef62e387068eef13241a786bb0e0d06b6307810d04fd06ae0d581b703591d2e27c8f1b0b5d1cfe148873b81e2046239bc535009a0e1239ac8450e9503960728ef089ef012403840e581ca328c3f787bd1c920d8c293850b0a52148c71e8e53074a0dd43d887b30e6a1cdc3bb88050e96203c27b873b0e7e374c40b8df71c8614c45f58f189bef140427d805f1d712fae27e84fb03de07c46fb8e13049208cc1378210902f395428084ff0bf23c5c780473f83da14cc10d8047040a01bc782855a8e77039465185291c7a0e943f787bd1c920d8c28585231ca615fc7278f0b0a46394c0fa803d1e4113de2918e530a4e39543648ecf09fe149c72a80e519461fbc3de8e4906c614a471e83a50a16148c72983750f621cd43ec84411c9a13dc13f813f17d619641678bed08c6017c2bf84fb1e1607d4109803d0492348477c8df689ef149c72a80e519461fbc3de8e4906c614a471e83a50a16148c72983750f621cd43ec84411d9e39343db873f10661ed439d88170eee15fc28084fd050a07cc36485a71e16187c310823d048213b427b85531bee3484046823501fa008c1218dd3008a0812726c0ef1e2e04342198e4c9d9f039465185291c7a0e943f787bd1c920d8c28585231ca60dd43d88735100a149c72a84fb17d6384c77d81f10bf63c6429885331c8625c46e946a18d621c1a34ec6a10dde1a72727c5231ca6149c3648e548fdf00ac78147bd8f7a0d7c3f747bd8f7a1fbe1f18e3c8f7b3b3c0728ca30a0213f41d28edf0f621cd43de87ef1dfe0f823f7c3e50a4e039465183a51dbe1ed439d87ef1dc236241f384811c9e395472986c7095606341f48d209dc30f9472780e519460e9476f87b70e7e20cc2938e550a16148c72986c71dc23bd601f81f49dc30a14150861f0bf6384a76fc50b06e93b3e0728ca30a4e395428585291c7a0e947678ef70f6a1cec40b808f1a42025c6fb8ef90a4e39542c08f1c8f8f1b1c2d740e581ca3c0a27aced10b5503962938e551dbe17e472684f509de039404080210a16140427f8ef506e21ec439a87c71dc234840478e4907b6120421e4f1d8a163b9a770c5271caa3b7c27a84ef01ca3bd42918e53005e09047704edf9dee039404085271caa142c2948e3d06be3bd476787b10f6a1cd439d88051e3a1d547248097011e37dc69081ef0b0200bc11f80a309f203542988edf076a390a767c35f06ea00bc690808b1d9d3c762bf80e50a5238f41af8081003a149c72a850b0f8e20141ec84031e3e390c298839709f23c740f78df70d9202342d78f218482348278fc50109f60ed41c64f1d86be142c40b873b0f6a0dc278dc8151086201278cc3630afe13e278bc5f90bf639340868e129e231b1c30f4f0f8afe16aa278c1830231039607285291c7a149c2858f0f1a4200bc78884f11e2b0d7c1bc44f18f6a1cec40b84f09e27160411f85aa89e3148c7298e5509e21b241014f1181ca140401b80230bae03b40fa8263023e25e40f281629e1f03942808037004603a405a81f5024225e4786c1dd02c5) (ReplayFast.packedGroup 6 0x2fc3f287e10faa1fdc20586e5205540ce1d08f3aa063011c01580710e6a0dca24cc17f0d761262817c7290d35030e06180c5004501e60b8816f00f201d4011502d9f4a0d5a7f5c1d91fd540ae0ec84da8c8f191c09682baa05304dc01182710599409e2528b20a04b409472e866b1d554096333866d1cc126de2a889b691c7238c51084a311d1238e25084a711c5408e2a889c09e67154c799410b827e1192083c10b020e073a810c55507553cfe0d48f3f02e208da80fc3cb0af140761a78173039d406e0b983149f8f04b43238fc70f4d406615081689fff3ffc1bb501782e63d322bdc6050c6d15e62bc84fb0af540563af80dc9fd31c640ec8fe88ee31dc406e5013806602d2808c047040d403e080827aa01b04fc231500b826a118a804c173034d401e01d87bea00b00ec05a4387826a0e1a801c0a320031d6c3dd47398f961ce27ffc55d1ffb3ba43d9484f806a213c0114ffb8266058a7fcc4fd0a0e18da7fbc52703ed3fd60fa81f7002e3fce27e82349fe31f8c3fd4fef8d5a08da7f6c51b0c6d3fae05f80dc9fd316fc05f882a9fcf04d4232473d8f2a1cf27ecc16f02e2008a3b1c55500d217743b180e0858f073c16382528ee304ec3b8478d8aaa01a478545c182e63d02122c5c1017a1fdc3fe878d027620941228fd901b93f9637786f70db93f8e3ad881c9fc319443834fdf8b8a10227eec6090e0d3f6e0f08f3e9fb308fc2ef4fd78f561ffc26d4fd5805e029a7e9c10f02c53f461be87fb0f860eaa7e7c6ff04a53f362c882328e87132c3a147c58f8a1ff27e5c123023a008a7e4c7a510153f1e3f184509f8b11cc7274fc39eea177a7e0c75f09b53efe0e4815e9f7b079c2714fbb826e0b3a7dcc76301b93ede35d849c9f6b11a41bf8647025a11427d9c13305993ec627f827e9f5f14f47d6c05304253eae29181f69f5305d424d4fa780d2037a2f1c547071d17762f186e50bb93e963b087aa9f4700dc0fd4fa1904a17827cdc3711f1218827bac7d309b53d16427807e9e6716fc2f04f1b870a1f4e3ff88288ebb02fc2df837f01be102c3e9875c9e2314f47ab4f0b81be3bc63b185e08d4f1f647cd44878d4e121a767c1c902cd384e76f8c058ebe037a541c7b90ee5214601f851f03f5213e0278051039d213628c857290972a0c76f41b5836a202a415c0dd0bbe1d8e3b1882a9093145c7c64387870e118a423c03703e9210e0188f8c907f043430782809073005400f812887df00ec1f7483386be3c2a413c3511e89205e0ea884686eb0d7c1ba4801805a30123fac5131e211f1e28987c6868b0d1470947d780563cca3dec6ad0f790de61af83788f5f0d7c767473f80623c6a260c58b1de105b6260816c89b31c7440b44bf80621cfa1abc34506ad089e0f78226845707bc115422d83de08b2114c1ef04510e1625f84d886930d841c242bb86920aea103c1ed040d08160f68204848f0d2c12343d986c60f6215bc349056d08960f7822484db07c4136426983e209a21b8c35f06e110ce1b2843287070d841c14409898a10223a2c7af0e891eb63d787ac8f1f1ebc3c747638f5e1d8a0dac80103691e9640087d68ec320043b040138f4a004a3d1c7a50f451d6e3d2875a8ea31e943a847998f4a1e623a0c7f50e811fce3fa87f28eb31fd43ac47df8fea1f7a412c82710491f5641387d48f8b209c3e24783904e1e0a3f1c83f0fc51f0e41f87c2900f212c40347ed90961fb23f0c84b0fc11f4e42587d28f37212c3cd481f903e20ca3f8c81f0fe11fae40f87ea8f9720e43e5475590721d52402c84310091cce42187328fb3210c3ec46eb90a21baa405c84f0dd5202642686ea900f212437544f9900e13e2402c80509f11dd640584f88ee7202427c41b58ee606d23b8c77103691d163ba81b480271d1400947418e82004a39ec73d00251ce639c80128e671ccc00944c3881a0daa243c4c1090d1136261844c889f130c227445189861142205c4c508150f5e1b183d687b70d8c1ed443586ca10d2269c4bf09a5135625f84d489af076c26b4f5b869e3dd21bdc36706f50d761a6835c9e5b132c7964f4d869e3d32793c36d1eb53c0e17b8f429dbf0764781480f8e3a203a106c58b1e4d0336066820c9dbb183c76f4ebb86be3aea39bc3610e6d104e01f8edc84a70d4c12943e1899a104a1b5c36b07c10b2e1a882ca859f0d4416742d186a20b4221bc36d086d0c461a78310861f0d3c187443f86da10fa21cc36d08710e3e1b4838e88cb132c23244638996118a230c4cb08c10b261a882c8859b0d44166439186d20e421c6c36907190e261b4838887170da41c5443d86da10f222fc4cb08bd138e26384e2893b132424e44998992126224dc4c9093514061b485009ef70bd47bd4f9f8a4621127aac36d1ea93c062938f009c77132c71d4efb86a23bea7cec0f104d63bfc08c4f9b905a18727ccc03106ed3e5e08c8f959e320dda3c0c83f0f011f9e40087e68f3b20fc3ce4f9382e6068a7c8c20f04223e3e00a84fb03f53e3630e8f8b86ee3e263dc88349f0f03c47b34f858496024411a4f838ed620d27c0c0570192084a2a2c5450a7a1a627bfc1e708f2059a7bec5b30b6a1422280c05f0a8e0e42064c0cd0192008a1bbc35f06ed006e00d850103f13dee1a8864f02660b3226bc4bf0e3a135a21dc36d08753de601b8f5709f6))) (q (q (ReplayFast.packedGroup 6 0x25c4600473f831a1cfc75d8bdb0f76438c3b68c2701e6044a832c23f20c9112e26584c90896309c26690ef06d6008421c5099a1321eea877c44b184e141c7aa444b88960fa45bb4bcb898e132449a8b1b09462c82225c1bf038e026c22581a907ce30ec2258c3517961b340c8893497970f9c587844b88962e4c1f38c3b21da1bec0e3831521de43b45e5823f0106160426384c909760fac0c18125023a300401780a7208e1d6c5ed881d05023b9c3028c3ca1df1bec3798f010db143b626484cd21d7025c2cc836a90b31814140444b88960f9c61d444b8896216401680f306ca4384795444b831a0f9461a44498d7e12ea202c44b0892101c20281b4a1d3007405a50e7a19e309a872c52703f9438e26584c92199436e26584c9099a0e241c58503003a0daa838c1171f073e0c30f4b0f8df61bcc36e485987c630021e9c3fb0db90ee61dc90c481430f4c0508c0107e20f4e26484cb1616131c58686fb0de606fc0e38c3521ca128c871892b07a630742418c271eaa433c30181a507f61b5a1e9cc350996132458584c7161a128c49581bf038e0fa40d440a181420f9460e40a1893e13242658b0b098e2c342668afb10b20f4c8388b0f0b7e0fdc1fc8c3b16ee3cac01787bb0eb6436c38c80a103aa43641c250718bae0fdc1fc8c3b16ee00bc1209070a1cb132c26484a11615438e2658b12a1c33c6408950dfa1a2309a86ec71b0b7e075c7d0cfa106ad436e38c8edf21b31f4c2f050d781d6098c17b8f1c9f433e843d450d58f761d4427b50d38996132407780f301e22dc45b4860f087d433e26584c9219d43463018f54a19f040c21c50cd86da3b72865c0370f3d43265b7850116c5431e2918168a18b01541c550c380fa098a860c935217f128449650bd8d7605fc18a50718afe145483845e380be178a85dc7270d3d1a8639086a09dff03c42fd8291022e3bfc13650b99ffa156a85bc3a10a2242d633682190ab942ce18082368aef1a542bb5063810a418a858c4ef086942be29d838c886710cc0068348a15b0a640c58e70a157199c2ac50a9810a028a0adc15b0296073a853c1dd0345428e04290a2a14b14c41cf80490705428e2bf83d89dd70a64775818b106a1dac73850a18b0208fc79a509f857a085284ec6b10db140462999010a1370af413f50998eda045a84bc13508bd42561ca8376a1271bdc37790918c5e1b62085c659021515ee152857aa11f09b425f83290c3d423607d85fd0869422e007826ca11316042d750878d1a18da420c7ad10812aa65548aab0946242a842c81f1031420e13687990ee9420638b8356a0ff13f483ec5070c6141ee3a387baa0f30ca454850778e661d9283ac5810b5541ce28284ff0aed41c678a8f090b5541be2c085af06520832775c5f91dd541b62c085a8a0d7011c03850698cd21872833c0e900fd41962c087c6a0c7120c1ed5061873e13da82fc5291089413e75f83d8a08f411c3c587592091237682788dc8473141c11c505d8d1215c282dc02b06ee1cd40375051843a00ac82850538056414a827c35106a6413c1a88353041e416600a81f8a0af0b6c544503b86a20d3481d50558106028a829c37720a31eec3a88070a09f13ec10850418b0220127e6c58b07b12e86287829117411f063ee87c0974317ec5d04bbd88862c425dcc055071d2ed6043858b07b52e9618d833515492e86333861c8f1f043430782828dd71e3c37548dda09a23725cfc52703f12df63648a2a96c30d3c1a99040968f08cc11884fd002e07e246ecb6117422e945a3834f037a07141a8834d173e2ed41568b7d0346062c46c88db11ba0b7418e89e90c5623a25dacb61173e2e845d281bd038a0d441a68bb516fa068c0c588d911ba0b6c45f4bb5977a2e845d28b470dea1c0c01f8edb176a1a64334834f069a2ea609289e8973f090411d8b9e97432d1c154829b054e2ef45d08b7d209a2d845dc897117512ee60c585fb01e22d1c142835f097e1d943b487910f6e09b47958303173f2ee47e68b9ea09b0d4c1a680eb04b13f361a783531f99412e08b8f830c39294618d8a50a093020c05350478606160479a48f991e223bc18e88f8a087199c5395041811a08c281ec39f0a6201241a45039872e14c479d500f8bfa03ec21943c38a4a0dee1e1837a968f3fdc81c8ba11e462ea45a38bbd201e2df481e8031208217ec13587970ed6045a820d03905222e82807cbbd069e0d441a6900f007e410c5d081fb0516147c5d2903ba0820bfa1e2c3c5207541162fd861ca07b0d3c1a880ef01e209ec5d0503b8a3a0dea5a3d045039606f45a38f010a4e07ec01b815f039606f481d4b479e462ea4822903d0dea1c0c821904720922ed434b815d08fa2d1c1d28a5aa093072c0de86950a3e3e8c0b05047a07a410c82281cb0dea06f438186990a3e07ec01b815ea08b40f41a8834d14e60bfc5d282dd05be258a821cbbd06a20d3401f81fb0a3e2ed48208a7305fe19a45d250418dea1c0c81fd03f0d3140f637a83510e060d3481c8ba1207a2ef4148828b16fa2e9477082ff0a3e40fe0aa8696a07b40e45d081cb037a0d441a68f010a4e2df40fd8289006e2e9417f903b8d1a0582771c0371dc540e61a78351206f09f413d84ff206b00640fd4fdd86a20d4c029820e8fcb18347ee47d583ce04d427186ef08c51b9609a81608817) (ReplayFast.packedGroup 6 0x1136615866917d1101e2c8823687af0acc5d543d1807e1e7a0c4c0a10de61c0481f838106ee06241c98f7287030e841bb436d83b61c741ab8df709ad062678a8bfc825740041bb401380222e2c00983f1170e00bc0508511072e0ddc1fb8b99010a1ed478384c7099206240c184bb0d7e04aa0c4c3f717322e1c01780a10a220e5c5ac837680270044009801117162e24050809b098e06fc0e384c90a2200bc025837707ee2e640c486bf034612ea0c4c7b51e0e1444095c24101fd012e26584cd07260e941c580551689004e1f88b868023026c05084cb037e071c266892d00262e445c581a5173a143c0088b87005e3c543dd8751177a012c5c4850107722dfc5a28047074a086c038404b973a2e445c3850f005e3c543d88ebf010a026c0df81c7034a119c02583db0b0e160c27984ef07ae30ec7008363099613241cb8407031204ac1a48ae900920f245a2412b8a1e00bc78a87b1070204ac39941899722026c0df81c7034a2e4a095c12b0a1e00bc78a87b70fe2207c59c84cb097a13245c6836d1dba2e0c07b81890c8230620c4c44f0fd21f8c3a2880903121344254404b9876143c0178f150f6e207c3d88e0106c62ce426584bd0992120c2428b8d06da3b745c181f10bf6309c32f8663100a160c1e8880b0fce249c226844f072e012c1c14927898e132c2668b050946249a61dc4cb099a14cc2988b7f0a022e22613c5fb18331b2c30b4bbd973a2e4405086f3098e1c045de4b0b96162c62008cb9d01421bcc263870100222ef65c786970cce30f4585cb1f094624ca57ec92309462bd2008c50f15fa2e342fc83bd16162e2429880109617132c26683890a56004600883f30afe2e6257ec4cb09923d5421c84ff003222b2009c92d0026309c57e8c3b0de61c0434b86fb0de6131c2648b19163e128459383f30dad2bf6009892d184e2ef48678c3b098e132c2648afd18662c2c6154afd81421bec37984c90cce308c24183f30dae2bf46184bed983219a43338bec983330cc3368bf4977b02846108fc1177a19a43338be702aa30627e0c6f30e0230ec34b4bbd81422ef461d8c18977b433c60b8bbd15ca0e9c1cd8b53076230225dec4cb075e2ef460447dd843640c206bc0d701b206d2219c4ef09d610ca1dcc4cb099a0ee23e6c0bf03b210d67e080de8023120c1b190630f9a3b0c3ee8773002210d27e1c4cb099a14cc2988efd975614045fb4c3d89922c62613c09b007e30763cf84009763132c2668bb10a023032608c15107992c2e2418b1508d62c2a42dc4cb099a2efc2808c14802724b400947db81da10b2218c3a51821004e0098025005e009c5ff8b570a521f6a009cc39219e30942fc80a1186a143c60d808506c6026c37984cb0e02132460e8401186e15fc61d8697185a199c5888b1910b610c42218775184e004a61dc6f30e020ef47b981550d31307660e83f317fd307661e90cf184a17e461a850f183602141b18f150f621f644028c1d211a30ea60ed0cf184a0d8c26584cd183a0f4457d4c3d83e230ee5ec8523203130d626584cd0a6614c4617cbb30a02303a613cc01181d24b6780892c983b10c43998c01181e110c0248c2d1823054c5ab4c01808a132c266850107162ecc1da804716ad2f6e2c885b8962f1c642338fc2925b434404d81bf038e13245c88b8b034a2e342418bdb12590f0e1e18b1697b706445c84b9389060644264892c9683181408082a505011f6e1e08ed88f9717e47c18e708897132c26484391eaa007c2828ef681f33dac33a40a18896307407c857f014230045a08c3517b6309c24187cb172630f42fc8435001e00141ed8eef06f11f2e2bf87db0fba1f2c3db83db00060de25c9cc111e022e4a608c0a118022d0461a8bdb184e03e401880f318212f6e5a08c3501f2028460084cb09920db476e8bdb219e2e4c01880f118230de43dd876d031e044a5f8c4fd046d2ede02a8ef696ef011c3994b41898e13245a084bb0306028460083f916ee00bc2258c1d010a03e41bc8b598f761d6c12080a696830fe45bb86bf01423004017844b183a03e428a857f048216bc40d837b8f720de2050c3f106f6309c0508c3d01f216742258c1d0df61bcc2648c350dae120c57ec6c716350dee86781cd099606fc26484391eaa006427f8ed907820ef40b040a1a1be14940508c2f06f62bf458bcf610d1a0ef47b94afd8a4a2a1e02088ad877a3b62050c525014207340df8467088630441d88161008220861d78ed88763132c26683b08e7f3bf43db40f981f22ddc1fd8c3a81f330ec2258c1d039a132c38084c9099a03e429083f7186a0fcc600802f21a2309c241840517261cfc0aa815317e22d644108399182214045db82cf0ef22a1c1598bda9043434461384c906e62b7c3d8847d0fb215ec8468bda8e7f13342648afd098e2c5405086f30e0230bc235846916322b7c34f8423084a0b4c17e8b17115a437455f43b180aa0ec41c54405813606fc0e384c9021e06340d28483125903e661d80f907ee30d207ccc3b01f200bc1f98c0081f330f439f83f321ce30f460085171e2a1ec43ec8ebf0896307404285f90906418c1eb84350b0e03e42258c1d090602845a086f3098e132c38084c9162a101456f8469185e055434c847e880b131c2648b15097a108c2128b17115a1c640ec80bf080a208239fcb930e7e)) (q (ReplayFast.packedGroup 6 0x3d82496c92d21c614c41dc8c0b02a630ec54480f30a661f9c08b876b106a2a3442d8aa98a4e0a8c7d14a8d89ca13b48344a898a9603f40188a4592e23f0a496c92d039a1c0416685310a6614ac7b083b914433d5c5d6492d8a96249e08780fc9097132c2668b510a022d223f4c6110a6214cc37987010a961a5c8218bb08fcf132c2668be50a022e9a3f1c4cb099a43223c2cec10e911d1604682348d8b132c26690c4850f2e348668b8281fb03f41fc8286889b0e6c1cb8bfc850f001c5af841301420734379870116d611341678b63050e1a645bd8669050e2dec54482b316d20a8414a8a72850f0ab475b8b69050e0acc522444d96d6028437984cb0e0213342808b6f1e021a64226444f83b2212a226cf0116f619a48678b7109962c444d58443043a2dcc0a98b4287d707bc286904081fb1bec37983eb0dba113c1f580fd007e3b942268c3f0d9a30e2226c6cb0d9230da07ec44f007e0fac00380a10de61c0477284130d3211345ba8c3718722fbc3348a2b0d8a211427e80fd047a2f22362cbef039a1c041678bb3151a0acc5ec86c382020a847d89018889b1bcc380803f1dca104c34c80a10d861b1486787450f0a11345934785890602843c283e918411e163348b268e8b2fa41f4848317cd1b162648b1a8d87131c0df81c709922dec5b581a90cd22cd459784a31285134660f84831851113e5c883eb1732113c5ce86c70df61bcc36b800716be00f45c88b99000e2d7c0df81c7034e134411e8b8101d61efa268c4c709921344474444f800e2d7c219c03d173d0fae00383d11f3e2d7a1a3c0fb0bfa420a009c03f03f1001e00383e70025012e11d8191014d004e00380a108660d1c22790ed170214341f58b87005e012c0098376889f02842198347000e43b45c08b910e8a160411f850d005e012c227463f894a10c62538b14868f10cc00383e5068d004e2c0823f010600bc009434787c6028428690ed068e10c45e48bc306be433c5e28f2b0f6e207c31f85f90ab918fe8768f01179d1576363861688630f8c05090cf086215747808c068abb02841f190cf086218fc286855d0be61b0c61585fd0f0a2f84180810105420a02361c527055a2c3c31c463f814214cc2988f0110b515761af858103de1572218c58103de1434218835f0fd230d461285f90abb2a0c79544318b0208fc0f7850d17f63f0c31f8bfe868f0f8c050850d21da19742ae90cf08620d1c5e18bfb1f862ffc60381ef047e160431fc3650d8e17e43a54347a1da0f3c31f8347179e19a40aa8bc088630ab45878634868f00bc11f8927068e10c231fc393072e0e9486d815316a10d1e2c0823f010600bc28684c7097a132426688330fc60ddc36286c30c7e1ec43dd87b50f421d6c78390a10452412482a85ab068e129425380bd0bb22c1c7e48fde886330e421882ad0fcd249e11f802f219e1fa461284310bf21f8a2aed0ed014215743338bc717fa30b43f4c35f20ca3c24795455da1da02842ae8bc717fa30cc11f802f055a1f9c1c9839721b630323f3c5810cba143441987e30d7e17cc78f455d814219b42ae8c3917de149c770455d814243b4780855c8fc716040f7850d06be0ddc3d887b5100a3c1c2a685aa8abb14346038bcf005e0e8411f8581089f1b34419443381422e64219850f0fd110ce00390ed1732026c219802f089d10ce0508007173243b43f1809b08660ddc227cc0307d630dc5e686fb0de6131c0df81c709923c047918c3f0dae0a8418a81a917ba0c0c3658aa888672e648678c290f6e207c21985291e023c8c7708c3f050a2fcc2fc906888671ecc7748b990fc61f9c60184330aba113c3f4cf01187d113e2278669186205545f944338f62433c614836521da2f340f787e30fce13242668f01187e17e4402857d06d600742198285054e3e343348bf288671ec43ec8e01007e07ec27d8ef7182610cc2218c3102a605545ad821d17e51f9e26584cd0a6614c42c147e38726436c609839f07362d6c0a98c308e8b0f8c5c3404b80960e5c5c444d1944e128c510444f899613343339033207214cc2c1438181f609b20c4cf152002029a009c4c709921f8a008c3a50f5d001e0088013089e134400380a10702143486783f10e8a3c040c487e70f6e305c610881f082617e45f386c91d611f9e0088013089e13441c0857f010a0fc43a280070142143426384c903121f8e3dd87b50eb63c1c05385af0893060c224474581421bec37987011e02301c2098be30d3219a436c8b7c8b0f060c25d44f38a66011c10d8204800f00bc003897117f1001e01783810afe002400380a10a1a433c1f88fc317f63c0460385f90d921d2a1c0c4f3070200bc7918c0287030e045ad8587183e13cc04283630fc61ec43dd875b007e1d1407781010e6607c45ee47e389e600fc78081fb1e46142c0c48c028e8b04a40c180a6870313cc05081cd0de606fc380838100a6054c0a88e490d3e30c45f982cf05aa19b45394381814205445f98035219e30a40a98c310cda03b403f839307820ed46018c130a220e043db87eb1e6d161e26584cd0092011c2c1cc130a022eea279c2ad0df61bcc26384c90db2135e09284ba89a3113c00980a10df61bcc0df81c70e02090401f8ee5082630fc5f986991c920a543348a7305420c4c5d444a9874a4142242c933013a22ca227c3f70021) (ReplayFast.packedGroup 6 0xaee3cd82ba9e431a542bc4f038df21bc48484efd9e763ff41b84977931a0b744bb4ef79cba32a41d28e409dd71c5475b4cbb80be084a039c73500e51f2629984f30f92156a658cccd197632c2661ccc319b20e5c65c4ea1802a43a24a9c4732015253e4a7895312991f163e284da92a70dfc4a94e299d4236c41488e289dcb0e7c1d28e689d4719a47514edd804202d275bc46f01f303e426d40a98c8619d2052c0a900060292758c3bb00aa42ba756c173062537de1818e329bbf1ee40084c3d9296256c18e8948987741dc08c409f8eb2027a61ac10504fd1e1601583a5008e13cc3c2806e9863077c0d1497d93220c9c4be4c27848613ca60fc055071930662fd80f104d9305e85c8376982741ec2794c0993220cf44634bf3831622fa5f3c30312912f760788a8c979f256c45f833512952f3600e8234868f0d941a34bc78482411a419c51510651576289855c978b00c478a4bc1805e42525dec5131dd52eee7ee8f589513144454446a1869e1a825dbc533216d2ece01690ac976300bc78a4baf8a2a03fa5d6c4a3204d08a611f8228967b0a9c59e4ba9843640423eac4730fa92e9e0f38fc497470d7c79544c183de13025ccc0371db52e4e3928f02802314440084229810616041144b838a2e0e8c1bb4b8180ce04a25bec659201914e629b85390e0d0ae632182b896d701741c54b638a7e0e32382c7050dfe132c09e846300b301640e74b598a6608125a4c3a50732377a59ecf011dc2147c81d4b3b9ea63ab410a43458e3a0d1259cc1eb0e5e138a583c08d046d1b5e37886f90dad2c1638f8696955307847244a8d8bf609aa544c3971f310a262a5828901f9268e221900e90b7014c1e1c0ed006e01fa144c3c30512043c410c92d039a06fc0b1476985e2058a3a6c9a308d6269a1e1c10f148a0a262a580fd021e0f0c2a580fd10420a24868811317f603cc1ff8b4f073e00a442d8be309ee1d343b48293022d216e07e87e3007a2db408781bf038e068c0c588ca90430a24293885b07fe2d3c10e882117c5216e78083c28e774304497428988661cec544885b043a044c1cb85110a9603f401880f306ee1eec3b68289151a3b8c554828510962da242dca890e7610cc08983970a22152c07e8527006203cc42d83770f761db43f38a8d96860a4c425485b8056044c1cb851110b50a2607982891ecd2a26421873b0866044c1cb85110a962dac003802d01e60ddc3dd876d0a4e062c08c88ad850a07da42dd0d506ed212e0c581188e7710cc8688b710e76210c5f447e18fc220ea421c52710430aa40fb473b8a96001c0168113072e14441bb87bb0ea21db4410821d0e75208601684f70e772d547718aa9050a2f540c5873a8fc7149c54447d7890642c4831458388862b72025c0830095101629382a9210d0ffe29387e687fb00a427b43ed8db212ea089c1130a22210c021850f10b614342c1850b0a9603f41ff882107fa1f8c1f68c0f181243442028b0489db0a6427647cb80420daa132c529008622b2089c54b04ca044c29480431db20ef4404411390860d7c132884b0fae1eec3b683a50a9603f43e580291ece044c1428a8d0532216a546c54b01fa149c0fd803d03161f8a544c2a903f529160e681bf02c1160e26584cd0b05210e26584cd1df91f2e07980f110862c1430787ca857b0af417f48438996132407780f3087e2c123f4c3b50d89099613284fb0fcf00dc0fc42658a962edc13287cb21c61fa458287e701fa2aa442d82970cd2210c4b88bf6908717e407985110062412a132cbb7175a014c0e6870104ca210c166821494431e440f8880504da15f48594843976e2eb47ab8a8d125a216c1488265108524b61548ee2908705741768f7b17623b8c539866710b514be0199066856f152c29585330a6214bc4258bb7056e03f23f4cbb716910ade29985310a5e212c15b82850a563e8c77184ff10b60a5c14887e70fd21f2a404c1cd037e03f408781608fd32eb4360c2bd04fe007c84f452f8a9603f429885330d82216c29782b7050a14ac14887cb0fd200540fa47e99dee427c5d647cb8996133458346c1856e153e1428ff68a5f152c07e8063151114b61428f2289db063c36587ca856f0adc52243b185523c8a15bca8d0a6214cc27284cb099a0ec415b85011f0e2e8c8718b1516090ade546803109ca24b42988533056e216c1d883770f621e44276852b175a14b47c38bd30c0a0a7c13f801f042914b615882bd17a603c413543b18a6214cc1d88bb10a5a24b215bc5310a660ec45d8892d056e14b61d2815d10950ade54680310a6214cc1d88bb1125a14bc29684e509da14ac7c683770cc6153c3dd8751056e2eb477b83b9008a01c442542b780620ddc3db881f0c3e0b4c3f484cb097a133428086c110121e747c38bd3056e0a6c15e895e8fd3132c2668b3d0a022cea1d8c5310a66152c59c885b07623f0c42180fc8763152c07e85310a662ce442d84670fd224b4295810f039a06fc0b082ed076228825a4cbad00a6427a421c66709ca13b41d08842967314c42998b3921a22c1259ccb49167214947904b49855224b259ccfc30742152c59c80fc968b1ed478385a69673139458ac0f31ecd24b62a5892d01f92c1e5e98501174524b60e681bf125a3f4a582c4cb099a2ebc2808c0a951b152c07e492d8a9603f44968a89821e)))) (q (q (q (ReplayFast.packedGroup 6 0x44ce121825ca263040c011512f8bfa09aa03ac0751e8d44b62bf83da8953011c254512b88ee443a7f8cf3b1fe211422d4c6c90a2616a27d1cfa309f63eb2894c03700a601fa893c3510c9e1c1a892c05f2249158e2b485630a1137fe6ff8e05073e320a69dcd311a760e5c6a351258a8e0e32891ca0313a2185450051218caa118a88fc7e504f9182e5738a5b0c2a2b92303c60b0c0e1c1a88ec53d042917fe30085ff0e0d446e29386389f4f075c7d350958e3a076c84a51198c96192428442f98e560be45544f7d8e4e3df432486230d3140b60eb902ca05f04cc0f3864f1ef60bd40b18b41205d445e17d8578a22b0bd4413456f8ade42ea816d02d01bd44462b39110a2271c6481551118ada3932337c71320561fec3fe883d104a19bc37485e0a21f1934231510d8a2e12fc2fd8f828a3b147476c510b93d60b9c50050ffa1fe265281cc3892072150c38351058a523b6259cc72908f6138a4b6c123023a0d4c06481cf02e23f2a262c55112d912de2149105096e3f3c2628b38a2133cf41294fcf884e098a375cfcf05a11716191832f1521131678b81550355091e262834b0b8a1bac123507d8266057a4f2c52120fa16e2457c8af2212274c18b89e4a2130cac18c8a4e915f27bc4578a54a20f13ec28185b8a20b109c05880b304c61cbc2b581f4a207070c0d3510180aa01fa87fc9ab0aa226a22b5c2f7155115962b2856b1c9942c638990b0a18307941ae4fd78e2e076c407846f1fad41762b485631c99046e14480a0822b046c00281148a6f14dc82e508392fe232418d8984a0df15542ee407983c6049403c81a2978314545e04bbd805a2ef278fc2a31e3d2e0e0158b8292af194c4ab42778d6a09da795c6591e5532ee2a38cba9d7307c48414d1b847a41ba163c353058d0d9e1b38eb8950b349468d83971a31172e2e985cb04b529f68608f3a9437286c54282df05ce29f24d7c9af13292a1654282db15712d8e2088b6295df154c2ab8af315de128c49050af9e120dc256ecae115ca11ac56e4f8b93b608044e44f1b86063bfa6f3c147039d30c6560890f09462afa0f4c0ed03d12a2e28b80311f1618820f4c5e703d12a0654082db05ce2a2a307c1250c1d15062a082108bbf1c6478d85de943726144cd82dd12e5183e7948c3083d3183c50d81e90036379a848c5370a3e15d283dc9eb068a27f2621cc570432310a781c94b12b20b744a34de7a0f6096a549ca9319ae086463f4a93843a085c6f347859952375472087851cb9286e37c86f114350da61b48a928c1f10a4307498b9316233419889548c1f109478190af2122148c30750fd930a253419888c8959731241d28d1895032b2c16f8a8092eb262c4ba82dd137143ee0ed90fa8c1f07e401f860ea1f7075446350af87ee42ba626cc4d072e315a74bc3a507323a5a87cc5570aaa2c8a7e6c0871f9943de4f788e1063627920f4c1e906b943d617382df13ad43ce01588488f0b086c3c2418189620602648c5f90bf63242878c5f90c3d3f9e77783d89e0714dc28c8574937b3f9c23f49b18df21bc436c8f030c4e3dba4bbc977137926be4d8846d08de26ba877cdd31ca2086c65150e98a1a145473e50e792f2059a039c7af005601ca86fc0311091183e0f190b2821b183c08650db83c6435621290b295272a4c48950b9a17224344f58325151d432637c86f10db9430638c90d895272a4c19289f0a17342e4198831b13c542e646f8319120542de23f8f24a167057c0b2813508fd42c679d855121b142be37c86f105521b6a856c71b06ad398e73187d38fa6177284acfd7101d241e1cc8d3c86d30da4483831911c9424637886ff211b18ac34c50878c561a6a1b4c3310636279a1b3c36906ce0f3283dc6f90de21b6478186271e7141de83b831d066a242283bc94306362ab24a9c6ff12a541a624f8400840f0134103506786420c8c48b506588e6058a828c1db09b503e638a864108d603e21c3c475070d0436086843ca09704947a84fdf84de3f7c189504783b23baa4a9c41112a50e062fd83809c87390c72883971c791f161908a8e87571f141d55043863a240a29fc53f0721410637c86f1080a1b62062c0c500c1297e5328a610942297a81fc33b15a140ee2518adea07314fc1c45033851a3852813c317065a0cbc4854abd957a2b142368ab0926f11a449b4ab388de11ac5595011865a0cbc4a14e919d220e647404f1f8c0a3c7a806c08b0112073a4d8c9b908d226c27fec093039d1c1637886ff08e6254c271853f0e0927364bc89cd00453f7e0e082cc9eb30e946294ead807a1efa13bc2771d591c167ac8704939b047c0af495785da255a2eac5050a0e175246dc8db11ae0c6c4e648db865a0c5c46d434783e20d1a7eec58d0b71307e37c86f10db1286e15486d8943312ec200495784e63eca371c6e3144a11a450d46e388de11b450c46778aa2155c4ab46738cee1b8c3394705983e0e241c686e5003e1c140cb81288f371bc437f862d05f61a6215cc1750349099e32180a904ce3adc41d81af0f360ae27e4cf4b093937665a48dd89f8b0cd44724fc38aae0eb27e0c71509b53ec61378efa827f04fc1684f8d84de3d327acc01507193cee38c84da9cc71c642694cb19cc632c272dc6cd0d92396a79bc17f02ee10f2795c13f059d3a5666b8e8707323a524cfc99f0c8d) (ReplayFast.packedGroup 6 0x2fc81650ad83ae42b27d0c2e70aa63e8258bc5bf162d1cb63968e48a3a70bdc72451cf8aa6473a8e8c2eb1551463637b86ef231a0c4a054c7150151473e0ed85bf1f41096e124825aa39b19ec3438706968b13ac5a24aed95ee247c2528aeca2f745ec41351cb8dfe1bc434b45498c961522870c03101e643841bb51038376440a01cc03900fd4726253834499970a7418946b980361ad435c85629923324464c85fd199520ce015883294af0ca452b51c7a38e0cbc1968934a38f29d419a88f6a38b232c4c3833513593e8638d8fa0a387145c1bb4dd985fa462a6ebc39f1c712d266ec8b49073e375a8e0cc9d072e329a8dfc399074a391a817c47b205d46f618a8282a3770f84216508d8e3e42328dcc1b91c9146de37c86da9c170e9470551b58e2a134a8d9c4dd080132f66598cbd072e33428d8c55705be411a541c511151214c4541424583b20912602c1d9180946be16e8fd6a35b1cb455451ab861e0c440db86ed1c9146a60ee81a3234f07040b151a583ba3e4a8afc7190b7e202c3ff915ea347071c38350a38bd6098a3ccc5170bf630043cc88370c393bbe77790a2a34305cc187513fa162444a813c4c10f4244fa528d02714a12ebe7838bae9ffb108425d4373a1320dca165c26f05960b2437b8ffc99f3090467c519f8a2a1eba8cec515047e16ac78487aea10f1c7c8434f7f82660bd47bf519b89062ed2103c535040d46662128262a32f1bdc36c519583b2037280ac1d9202a0e12785c713017e16fc2a98f0aa32707642ef519183ca0bc41ae518f85ee3c5a8c6c1b71c91462e0f0835ca1631ff409d8fea9f6b11bc8584b3983ce2ce2205c37f1f6a11a42054e65873e3992370c0d10dc146260ee8125034d452e28b914aa30f05bc09081a6a30b077480e5027866a23e2528c8f9204e294215cc1dd0571460e4ca89a708de26aa8c0c7070922454a8bfc62d0d3945f62378a6ea2f7150c32c8bb8835f190c0d751799d9206921d5c46f0aae0eaa8bbc09506d5163e2a1864d177116362c6858f0e0d45d61988864a2e71c7c34f46398e3e18e28b8c603087945be37f86f10d3d45b631186290a113a8e7518e9ea2d707744b68162a2d30cec54b509d8e4a42728b3c527055a18e28b2c64d08c1458e2fd826ca2c300bc435c5110a66305a434c86b05ba21a2845c303211608aa7cbc0311f2d457e0ea84a3070928fe16f8a3ea0433cec3fd87c320413f060ec8fc0a2bb04cc1744f959f2a045209fc659027d456e0f2907c84cf154413350b58a6642d28acc04722b13b8628f8ee0a2b3085c0385157881a44928aad14104c1454e303843ca2a3141427f8570a29b17bc2bc4ec78a7a3b1a245c603091610f288ac64f22293e967d280daa05f40bc1378f7aa29308f42d78ecd04194506395914091f323e48139067120144c6077843ca25f3aec14880f1220b00c484c4fe189963f820d8c7e50505038601a913081b7036c0d880e084cf11bc38c8266a1b306f40e581609ffb07041894fb7874a416a7b3c4fb0a0a18e25e6c211041e140c5e64eb78e562aa261cc7d31dbd30de25c86de985b08c40488ffc984b1abc36e480f85ce203a134c5fb060609a260ec64f0d3d306e38c90d92225091638c82452225303e086810a980303ec8974bff9aa219a46aa4bef8a2a144428b8eaa97b3140c27e857097932df465d8f2a9763193c1664b91869a0d4c12cc25b085609625bac02d0316029a41dc75b103a3b9a2adc5330ab50aee01a8b81032e3b220d7c46f0e2a155c16f820101523adc41d81af05752d5e3158fb68d8b00fc76d422392e22ffc5c880a1044645343628b56844725c45ff8b910142144407e803106ee1ed478387bb0eb61ec45ec8b570446306c5f78b7501d230045e480871761300601b8927037e071c0d387be97df25c45ff8b910142144407e803106ee1ec43dd875b0f6a3c1c1118037013630725d8c97117fe2e4407e8031184a028415b851106be07bc2c58733100a30048a48c0f1872013408d42238f4225c45ff8b9101fa00c4050851121da0fa41f38bb117922dd461b90a10452088c82483290b5d2f664b88bff172202845ec87dd02352f6661c8b9101fa0a645c880fd184a02844b88bff0a223d9a5d8d0ed07d20f9c5e48b75047e30da5c8c7cf12e22ffc8828bb1183643b41f48bc916ea020c1f38c370a2a2e8c11f858117b21ed45c88f07055a16bc3648c38976325c45ff9105050a131c2658beb16ea02145ec8b91055a0a9c61c8bef0a2e45245d887b7103e187432e866b185a0f1c23f4bd9850a0d7c6128bd918723aec8a7c7bb185f1db44254bd9984a0a141518bd903e2062c08c87650e6630bc5cc8b56a20b147c4b88bff005e21145ba404380864412362c393072e1b146075003a0061eba617c4cb099a011c0248c2e9da70104769514d8726132c26683a5073202840be8c0ea2972ec47c490f0984b03cc0788c24a29317ec2fc8c2597b2438c6124771817a1dc22e8c3530ba21c1a0bec53b071105e60be8178a28f07740b0514385460c4a35bc17f0d6e10ec8a1514582fe450e35d8312a2830bf47a148418a762ee2338c8410ce144fe40a9074a27b146c318513b85fa09820bcc179004544e617d81649f6f1c7c17d869a8d6f05fc7db46b38d661adc2844ed980823b6289bc03d016944d6393864d0d2d)) (q (ReplayFast.packedGroup 6 0x2b723ecc5170fb10ec61d881cd037e057c36289268df70b9c83b444b854630021d8cccb20ae40d47b09035089640c407e80a1199613440df81c705520ec408d81a316da2ecc5a7444ba06a415c522903101fa028466586fb16b62d0c2258c2916a5112e01884d10afe112c079914f0911112e1af8b5516964344871844b03e22d7453d8a8316a130a67b084c9099a1f8c20280170a0e0daa37dd03101fa028466584d1037e071c83986fb0552434408d8b7103462ece10d818b11811bee81880a101fa415c26584c90df603bc869843917651bee00887bb0eda00c4268827704461bec37984c7099230a2839c3a50a22134458a4c298232060c1f64bb3806213445d980110f761db43ad818b0232003c0798b75048230a25d9cb5d16aa2ecc78c8488a0af09dc1fb8222948b332c522503584ee0fe4111503197d61f3c1548ccb04ee088c37d86f3098e06fc0e384c903460fdc1f6500f878e15e27b0c1bf038e068c13b82230df61bcc26384c907d93b8628286369bcf0d7c1b08bf69697132c2648b4b219a2d525e1c39307422f0a268c4d11dc2379c86890e317c1157e293855e9bcf3b841428f55014203f47fb8de7050a2dec7b0884716b93d860c5828518563c8c6038511074a4382770cf55053203f26f3c2851e392e16010823689a3379c147828d1dc213447808b849dc32e747b0892689a303f434584d101fa07340df8ee1125a05827c3c27707e2088a7b0cee117e9379e14287cf1bcd3d5614287ce9bcf0a4c07e4c018a4e1c040e682cf0c0a40d413f47d985223e1a3ebcebf0fb21f5a1ebcbe3039a1c041668bd11e220f5c600437380620dca3e0c443165a1f04807453d8a7a15d2665cee1124d2f5615b90aa979706347cb4bc58bd221325e1c44d099613345fe8bf7074e43145a74b4d80623e52596c4430e6d2c365fc90ed17852bae237846b15d52b2630f84ef1dcd2696148910c901315442aa88d08db7379c49244898a222f12155d1051d7509de36d88430db60aac08d80a104ee2b245f186db0556046c0508489169a18fe10d83a52061122615580a115922f8c28886db21a22fa424483b917ca03f41cb818f21c1122636d81cd037e1224780816284ef086413b448989120aac4044489925a1b6a155c6db0c7e07340df87db161a16dc4d2868b091215e47f682ab078e05824d2c6db0fb62692587c2e720ad2c36587863e8fb717bc26384cd07961f6a4d2cf011ec1122636d868b0a0a41cc211848884ef09dc26384c913492b2631f849f0df61bcc1f986dc934b232c4d384a313492b0625480108c7f09dc31f8bca8db709dc24f86fb0de618fc36d8bca8c7f09dc26384c90c7e42fc497463f898e132431f482b817e16fc2d2882a957f108c1314aa7898e132c56e846f154311b45864a7b8be617e42fd8f5517a9283e34484d1878e3dca1e9c46b164d09de26483d309a209dc50b84a1141d09de0e3849f037e069c1e984d10de609dc2508a7b14ea0cac5638a9f8826392253dc1c7231109de37d86f3038e132458d833906660c9c5368abf04ee2a7a268c4d1098e2842268c3d309a247b424f81bf038e069c37d84c706720ccc1938a7b09062b0455090ed203529ee37d86f3098e071c2648a7b15922a9c13bd1d1155209dc66544d187a6127c0df81c7034e433c0d484c7165a0fa41fd84d10d9a2c82596c6f3098e132450e8b2d06720ccc3658a7b159247bc6154ac1898e071c24f81bf1422069c37986cb06720ccc6108a6f158247be1558aa8a3db131c59043d3893e06fc0e381a90df61bcc1e951b9970a03f434a8b8e961f127c587518d8bf217ec5fd90e317a13eb617a864f222a1a7c29e8fad042605947598838a0870b3c16882ed05013f7e27d838c9bcf410c48642eb85d646347ef82cd0dda46e2316c09302ae379a312c62d0c4a1422353c5fb0a261b242c0861f105a1e843c8908a85170a2c353900ea3d7145c363873f8e7e0de2133c2d904cd3b468448ed1176934f61ca8d3ca3d325e40b0405980ba01628f3c17f0d76126421d83128adf11f42b751e5909e06928f1c0970b3208d28f0c17323bf07740d351dd83ba3d8c0d14ffb819e008a057c2ed1ff502ae0ee81c1034602ac05789789c27076470940018002003408b516b8a7a14ec030802290b31abc36c45618dfe1bc434c455fa06a2162272c56109ca157a00dc01b22d545b600d916c81c3006c07046b380361aca0bcc01b02f13f6600d8fd8a223006c888505d803641727bec01b1ef9446600d911892db006c4b64fbb80363eea2b2c01b0ac9158e00d8562a1cf006c8734079803601e24d8c01b1361273600d89cc8187006c0615029803640a27e5c01b1f953ce600d8f38909f006c4274f8180363e027b7c01b1edd3be600d8ef89c9b006c7264137803604da4bcc01b12f104e600d81388047006c011450980361422400c6c704051d5e40086c70eae1d6c40f881d0c3e13bc3e351cf876e15d28d1c1c5234546c617391cea2b7190c8d84a5186aa2942134c28f04d13e9e05f8fa68a6f146c29b470583ce1c12828c71d20a1254e178915a80eb04c403a40c980360322382c9530e09419e18b9066a3b714542d351d98d1618da0b6c4a302d9475e07580b49e0b1abc78247a98f520d5a8eac13305a145262c59148a25704d48954ef18e3216fc7788feaa05b) (ReplayFast.packedGroup 6 0x3cc0c6802d0fae1d9408c444b88da112a3c6c9d511ae0cd44e7446d88de11b453b47238e4601f20bdc17b00451d063718a0113f611ac4fe473d894e128448e472382f605dc01147078d36192413f470184020b7c4cf45cf83763efa2b6c351026601f22b3c2f50c9e11f438f91730d36159c2b6916d01fa173c7d646f3a17a04321d5c71503b201a41d546a1823e049c06440c783c6031c03e469185da412a175c26f05d519ae53982f715a1138e39184b509c519360f3813520c918b606482528c3b09248f14607881a140202dc05b00ae01f22ffcf2b087517b61488bdc897f12fc78c91c28ba3065403e45b18c9a11dc34d45ad812601f22c6c0bf0b7e1e322c3c1e11f25016616a895f14e60b744b140018002016229cc0010c5914d600091e489a300048e644cd8002447a265c00122f11326000858c898f00048c044bd8002454a238c0012309006e000801a889b00042d6415b8002056a224c001185906c600081b0888b00042e842bb80020aea221c00112d910fe000900c87df000430343b9800217fa1d8c00120710dfe0008f4486cb000489342c780022e0215bc0011d910a260008b3a850f000429c4277800217b2135c0010d41088e00087e4840f000480e41078002041a0e7c001109d073600082c6838f00041f741bf80021ef208dc0011ea5045e0008bba8227000434840fd80023be2051c0010b61019e000806681430004383407d8002073a003c00f000a028a000c07d0002133426583b1000e0e4c862820709a21bcc38080fd014200c41cb8f7302ba1a648688c0b01e6426424440018002001c1c9820706de133426583b1218a303422687db0141001e000820707621344089811b07960284288811718462c5413b8223000e0fe45b941178002046c8678117171d046e08983c90761044e00081130236131c265847f037e07347e9903516e6001c1b283b0823700041d881c7023605445c741c782ba0ec208dc207006200041d8815d0236071c61991c30f761edc3b6881f04d6045c611426b840e00c426882770446131c2648e71089243c20e3c11b040e13448688b151845046e10383b10a2e24b46194117840e43448718c330fb22f5a089c001076213440df81c702260b4c0ae815105f646e481a8b730316068c47941138cba081c1d884d104ee088c3798701022e1a6c0a9811b02262c5428a851707ee30fa089c20709a22e742fc90350225046e1d887010de6045c34d81530d32197426684cb218a0004103835f09a20734264811b21c610e421b82cd01de00842f985071e220dac1358b9d23722e241438b7f171640d40f882b3009a2d7c546802f051109ae26684cb07624314103835f09a200c486f8c1517ea2f845df8c21206a07c4159804d16f609ac144c0850e79046e10384d104ee088c26384c918562e3428b8a8b00621afc2c38f94822f197410384d121a2045c050811b056e144407e8031162a2fa410c8ffe822f1344344811682272d7c0178848800300041038113072a0ec41e5828886cb17bc80f428988ce134426384cb15ba045e1b28a5a800302840898001088a110c1038395076203f454487bb0f6e1ecc3b6881f1dd240d4144811721a2046c4968bb717d1045e10380fd0062028423384d10de61c0434b837f1856438c5f080f1022d0dfe10380310a22134426384bd0992133433390df17aa17dc2f9837f167e2c0458f8b1922be3e521bfc2070062134426584c9087e03bc425428996e243448718b7b17422da2089c2770446044c14483f916dd0a263f483b0822701f41d887e90142044c10383a10a2200bc1bb87b31dd22edc5f287b7103e001c23383b109a21bcc380892d0d2e30543338ba114e60a6c5e9407d97320ec2000c0010996133457d400180fa081c1ca84c709962b74103839506fa119c1b783b109a20f2c05082b70a220dc43d887bb0f6e38043b687eb0e6e0d24238828900022fb43338c11173901f6103839508ce0ec426884c709960d9452e8a7700fa224c1bf842314f10d9613b8223039a131c0df870109922d5c17d84bb024a058a103cf87076203b41b28bfd206a2db41d883c907722fdc6f38207180e463413b8223098e1334216912907ca0fdc2eb8bab17f2300c0f685350a2615fc402881504823c3a26bc50509fe15d2225ca6108d629721bfc3b100c609dc1bf4365840e119c603918d0762018c26882770de6131c2658701099a0d9405086970a1e199c5e1861d163e2c0456e882f00fa3ba44558bd506ff02fc7094365840e0ec426884cb099a3ac45fb83cb06ca135c225837f05f629aa1bfc4c7099a11a41bf8afe8897131c2658aa70895135e1038467180e1bcc26384cb0e022f8c34d866b08972c7c1ebc46916210d9623386f3098e132c38089270d362b72103cf87040e40d45b64207a1a23e1c5fd83b109a213341038bfd06ca2e1c0038eb10a362fdc225857b02a20f5c5e887970fbe268a225cf8717fa43445fd84cd07623ac45fb844309a2132c53582770446131c264862b09ad0d96103810f10420ec2103cf8706ca283c003802d040d0d9604280831619081e8688f8717f603cc1d883b917ee283c08d804d02ba2f8c050821903da07fc1b287410efa081c159844b17a12a0e2fe826c94f729bc2358a6a948b13fc2b9428789961324143492789a2131c2658a5b05f6))) (q (q (ReplayFast.packedGroup 6 0x98a747c9ef068a284224ac49501f9390e6cc8d33031e33926ccc1910316366229fc5cb0a7d06e60e081b89bcf05e424e4c1d930e42544d34105820a379a5dac729183918e627d85050c711bd638186f50d3126365da898c929f25344a789590cee3a3a71cce391c8527fe4a68a010aa627fa2dcc52109921b3c2dc449584161522083c495020d0b5675a86050213042408282d504f9131653984c512ca154c53144c58aae13122cac71f0d31164e2c985948fd316043f44e4786ca2dc271cce391c7e0e547234e3987360e8471c4bb58aae2ed4567498d976a263253cc71f14f108e6183823905053a3628184fd0ae939ee37b86ed0d2d39c64a88553142929162828a44951f0cd45474e13920a24d418e890e981713fc2dc48cf9d3a39ec1cb8e8c9013202449f8557119d2ed62aa8551131d23be2608ed5176906e60dc81a28f2f1c9c3cb456786a2159a27bc39d09ed236e09990428d4f0a3c353444383ba110a385c8db065623ba25fc031097d0d4e389870a818f0d4c063469182661a42420c60d18150eee1dd8840823707fc08d4e0b8056400a616c58123392c3e3898f32958b145481347c984361f2253fcc2d13e91ea65878a7f05be2b1229cc0910a711e0e3c187a89c0f40fc48a4dff8a0600741094dfb958e0cec4874de7821201f2550caa1163d373e464899d066a26126d0c7270d3123ee48a82df11f5364e08f816294af295c5244d3da0ce45a267ec31b153933ce7b78bba848f41745e940c18182091a665c4cf15ba0f5e23783d6897b23cc529833514c9041e08384bc998328044f582dd13b1321e197895a8cab19540504c8591be280c19a89ea98cf45740f1805b018e084a611cc2313e1313601f82a103e92f8e1088be3041d1aa64fe909513d5091e3548246987f08044e54c3385c20b9c5394c2d91ce0cd45154c2b8d622f4a614d0951449308e7e28a26982b285460a8a109843049c08f80228e83119c7278740982f43d44fa82db13bd18962e385c90c4a158246ec1ff0422046e46e811a982b11ac5064c1193f228542378a10981b373c10d8c9a826f06a40d580351fb102660e08099026d23c619288f098170c2c084828291df0c6419888ee8faf0c540bb87d70621302635d8fc8980f03041234c03894e2462600c69902ba2c12576c26f16e523462338e4f135d0b561a7807c80b30b5402c48c391a2230c16e88c68e7b2bb439e903b1249017602e813507212f567bb8bd51de92ff600a801d1fe607e25e8c19f02e62f425fdc23d1a0118c627d85050c612cce59990e6952f25e4011806702c5242e54b890b12020c9c48b4bf9847a340a5fbcd6f1bde381c3ec8e109533261484a8996947f2a6418c8ab08d071c9c34b8703147d116e18686828003000422d807c947f1c9c34b9135147d2fd66a88c59043633f25f6c241047a2fa4622821b19e52fa6120823d1a0d2f961c4838b17c713ec82c4be1848208ec6fd4bdd920e2a9c11f8aca97b703946588a1a97af241c1208aca947f1bdc1d8413f827e44945be405980b229cc1738a3e97ab078c4e68f7692170c64199890a952f0cc419e8325152d2f465e88abb064e2a3a5e9c7210db12f46199831915392f0e539917d14b5194e32982cc977f194c7d942d18ca60b4222ec45d01412eee2cd8508976706f40e5815e9757024c11b4b9d8a322e3a599c03b02c919d638986748e171c543858b32939b049c4e64b8f899216e25c6c3ef1e952e2e000838e8e9b0ee431b84fb0cb5077e3a689aa834b077c0d24b8992ca2db619b88c8920f2db462683a5120d2e1e0fa81f7002e2fc25c0cccf1cfe0e9474f4b7f83ea07dc00a892c96f704c40304b7385da3eca5b8c11b04292dbe0ea81d310e12db66958d35073e312a162c2c5014119567f086550a112da6283823696bf2d74695839b1a692d761d08d3c96b710742804b57a2da15825aac1e5058d2d4e8128ea296a336f46ce83a518e12d3e6768c41074a33925a5cd390cd234d25a1c1071e952cfe69086671a492cee8928cb08caf195c6cd8c6f0732368232bc657074a0e5c633465798ca0e7c6c946538cae194c284449b82f2126a58cc2370a0e0a0a2cac59501412c3627e8b068d271c4c38a8af2851717ec14544cb83ba132a341c6830d2602823a2c74509fa211257fc1bb03921a840af40d38122034a57dc02f11252b467c1811895973a547728cb7072e3302553cdff154e382c6424aa7872e0e646434a8d95c240ec48c4a898e4e189453cd1190d3129de04e890c94d705140a7807c94c3351c7ac8d30941f2b2c69249a393461bdc84649fb811602d22b2c7210aca1b624eac52317b524b627d821490bf24b442f491d923a16e24d1c62b133f1c7c36c496d842a3f6409b807c91571bdc3768698833f067c455890c833f0ccc19889248333067c0cc807c92bf11f432d489f913e0ccc1988934925b0ccc8ba489f958e0cf4487485f90be0cf444f492798120cc419988d2923b446407e48d787721422455c33d1575116e22d838a9127144460b484f82ae051c21f484b82ae051c03e482f8292056403e4821a1761a7429091188fd73f6403e47e99e6241523f2c9791e191f7e43e887905ba221a3edc13908bd112e2258a728e03190c38047d7844609fa24bc4970b2a0daa24ac49523451ef618682368f2f0d3c35c80a088db) (ReplayFast.packedGroup 6 0x2d2610b8b4894ef29dc44d4bdb93ee42545134b619cb639843658e58968b3bdc1208a0e9677237c19489e28f531ea41bc44bd9c2612f2514ca291a492cce43e909511092cae71f8dd7193523a60c588e8955b3c241bb409983920262514cc491a3200ac67a85331a4a224c68c4985930a2644195896e919b233419e89ba935f392c6e8821b193d266e3a0899984822fea4c3c28f053235ca4c2c3390666258a4a7c377168a224a1b6c98706da269a484c33d064e2312468c32515591fbe19e832712111ea678491da8f331294595474d9f1a420a3a0cca91baa086c72e46398c7238fc1d38c9a8c730e841d18ca68c370acc3cc42e3988626144b282e31335172e60b8f028a7f1554514450190da027446444a9933216944ce405d80ba3c5c254842904c512a6213805c883f449462943cd820a09fa02ec1651dea01740b281270f3d017602e8165038f049477a405d9bc601743d48164837b0e9c65640758e9a028202ec61b00ba01d420d826280eb01740e387411e4a079472a8e4906ba1bb4378831500ea377c3a081bd15563c9431c8b33108a023c27d84a880eb105402ec1c70c36378c3a0805d04c601d47a381e3026604d41e6842511a2253c31c897117b621121e6c5010a7e188202ec61b1bc61d040b28f2503ca3954724835d02ce1bb418a8ddf00ba23445b5863912e23c044228cb101ca266c4cc8ed5133901766f1805d02c9071e30d81bd1556059479281c7079a098c2e580751e8e078c20f81350fdd0f360e381bd1556059479281e51caa39240b386f102620f343f7cef5007e07e44e684fb012e12a65c583e0879b10540e3c1c70c36378c3a083cd0952098c12d825901aa3d1c0f18243026a2dac468894f12e2333c6e944a9838e186c6f1874102ca07943f78e5502ce23445e68b6b129e25c4780803f03f232c4072899b09522d4a1e6c61b2332378c0b281e502ce01764b8803f03f20f3427d805c838f2aac0b281c7011a078c5994639a306341230dc4191bc605943d486391bc62aac3a081650e5a09642e689af04a625c477a82a10c36460c8928d05196225324d7c72d04b2090c31c85d71bc61d040b28249084625c477a82a11eda460c4a38ccf1a41251e4aa89591296251c8d7894c8e5b0794396463988320594555842b038e378c0de89af0d3a45bc7978b3b0c7246b47a24b3ba176192c3938f2f22de00ec2158ea1200a391c047825316c209648bf8b54935f26bc0ee80ad166526be0b28aab0856071c04d8de30e823a842f3842307ea319c12c8253224a33cc4d78b3b21f933ce09a8b7d22420852633c1e51caa059c4688b6b1962265c4cd886d132642c47e041bd837a072c0b34b618dee192467941c7807602345b08979038d0b664ac894705b225124b9c99b12e60b644b24aab83763b3a434c86910e51d063a081651bc61ea6780869c8c7305947928eb303ba04940b382890c720ba23a0ce0d1bfe0594792874104b22aac12489711dea0a8401f8125061e1e7c0fc87a91f663bec84985e3121630440728cb122151ea60b2803f03f21d046ff87a9182e304407247a982ca3bd40928f2517221d04555803f03f213ec63382151d421e7c12c82490f522f82621cc3315720b945294aab9c1a37fc0b28f2518863bd415081251eda30443d48f0d033e3d3485c474182ca07943f781670e820ba427d80128e8339540f28e0d1bfe05947928c430e823bd415081251726332c724892f0dda0c9419e8313155538368a68dff884a37fc55f49df93b60b6c4f742d785ca0b5c4ef4dff83ca059c0988e5502ca378c4b8803f03f20d9e27d83669bc71b140b24a7b94f629ca6f0c5d30dc203448844ddf917e256c19489489a93041c03e4cf9850e1422629cf2b07122dac2a182ce8efb13cc6ef877c895343a467c8d4918a637841d284a89ba7328c7288e531c7a374c02390e91f6d333e6f18b81199d378e6ff8d4918a60e946f04ccf9d3e333c73f8de30a2212a26ffd0e91a9233e462984f30efa1ee43d78de1848234c2629c24118a512a625487ae9a9309046a34c43988643ba63cc6f10c59310e6f08d4918f12d6e2e98c428c37186c5ad4de18432085c6664d49843a085c6f04d219946394471e83a51946374c7288d211c7a086c8b04d059a0a090411d8e0c9a0b341411e8d4896770fd420c8b3a988703441294bfb97f6310c10e821719f508ce1248bcd04b20bac1198dff04612d6e5ad83cc9e8b094c12c4c0d981a38fa7a0c35d036e3d025e6c249179901b6015806c9a4f144428a8e5c8d0b00ac0188c628cf3146c33c86850c562e3a5fdcd251892086c67a4be197c22fec6934f33820a0a0a798c3bf0a3b010428e4f11a10e1c7c31591968c43098c12c80e304a5186e1e68efb0df913a631084e90c353c3e12b8cba967f2cfc69444878fda121a5e4d18b04c51f4e3e99112827b2f241078cbb042204f48904f0d9e1a0e9c1d189711c7d3c3665389710742326a76ac5a516a51cae3958ed49df332943638ca89dcb14ec2ba4ed58e4e098a764c10505013ade2f782629d633adc1314dfba38e37ec52a4e139d922aec19d890c98173ac457044958c9e3ce424a4ab78a0e302a4dccab90aa62ada4dbc9b713712e965d28e1320f22b1a764c32f065a249275acae1068a2ac2758c36d15613a8e85e84ba974b2e947094e958b6e)) (q (ReplayFast.packedGroup 6 0xc7e19b831f1189208603b91e8888b45b488c84448e1b11f431a46a18376072435081628d4f17a4410460f8e1a20aa03cc0790c1d08e604982388c4b08f435344978bde189204ac095092d25d65408974951f1c7c600434d869a2d52544c2d316a5287617b8faa9277425449745bd8b7616f440246ff8dfe29ba49cca27143a1294472463b8c7624ec4a184a1127129b62538a10930326047ee4a578322063c67149479a5208ec6fe4901864225223ccc3370e160c7c480463b8f32129c2518b2e84f7040431d894704f529465c982629497026416649e993d202824b0c8c1128a0c944b04a499fd2299a4e7c3b30dc123c63858a4911e2273a514cb31212a2b3a4e6c07b137f01dc01145c78dde171a44bc2e705be225a4cdc10504f51f864cd8a728a831bf437085408e63006426fd09b0a0a427a22bc4df0e61115622b84551a9118362888efc88a32b8c2a98ae485770aec0d1412d84f6183418a40a98c8611ac09684510fc202a24d7ccf500451e663cc8b3488bb075426d43ef87de1172112c30304491bee37d8ae68e07292c529831b11e50c2e52a8a910642243a160c1c30376068a15fc2bf05820c2c8d1807c8db71b6c3818a8f06020ca436d499ba022381a4cccaf90676248a47cc99911f2294469e45419976083c2a0805707c126665288a5711f126160658ffa862f0c5c48149818de246da426d1d505fd1dde0cb8160833b14647724197833a065c03e445d9e4e123422e8776850f0a1c42649478c1a406a185c07d06163b223ebcc6d1c860e946db818b1a951e3e0c78191169d1dde1f78f4e8ee3408c4df470399fa2aea37fca75094229b22e2c5c5158e0c5c55246fb89422b7a37ac5530bb91bce1f391ba8c97154c07c46498d62133214ec29d04fe04bc0b045d58baa0432312c3c71e410f5e1eb8adc8bab42f441f434b86961dc21e6c9ad0652260213ec3cd04fa175426643cd862a1f5c0e185d50799171e37b86ff0e061952084c10904fd0f5e1eb8aa08b571bcc3c743d396260f4c590459984de2bb437b831084eb2ab42d54061864a0cf454e405980b2018413a914103ee07d477a84fd002e173c11b8d7284eb17ac02c85ef00ba09d42e38c530cf609aa13ac5ef00b2018437d9141130a450488a8a931e3a266c5fd40618bd601642f789af0e5a251c13a812518a6166402c85ef128e09d402e814f028a0a84455847d08ee0c4c18881c3012627343bb806084eb09d402c85ef0e4e251c37a872d0c4a26bc88a8c53055e06c40978f510b33242c6ef44c399863a5c735839f1d1109d62e78f6300b217bc39389470d32192c32488ab0856017423d847718a60abc18a82751332477451483e50b322a5404b91e703e625e401184c300c128a66048a1893d3165c1848b850361277e10c821d18f526be2f589ae939700640108bf103f126be21585ef00b21cb44e5899917f61bec5499115133709044ef4999999e3ab24a3c5ef00b2189402e847d08ee2e4429382ad09a2173c8a08d730b2e2a243bb85488df717ac37d48c38d66127237dc6fb1186244e0e391dc918701642f7872d00ba11ec23e847708ce244c4618a98922701642f789470e5a017423e84770df6266c489494793463fdc6294913990a230e595877788322f9237dc03d08561cb478e86fb199e1efa37dc9cb1e3918e687286de80b301640e386391ebe016231cc63900ba1cb402c82591722477408e8123032e0324535463980b2333c78e43698eee230a02cc5eb00b10a5e23f805c80b317bc14b872d08320174690842706d21bec1c9847f1e5601642e58bd7172226c402e845904d606fc4cc43698bde1bec595837d1dee3484507863908560a5c3968393084e106420f82411666251c1b486b112263fdc5e9436986d20eac4f44999939608dc00b801d1fbe07e247dc17f228a09d460446fb8e5a1bec213842311f5244e3588bd311ff3c047b1914291f701746438a1a8df723ec69085ef0df523ee2f78d21052e2fec606802f0d7e175c2db87411a4e0ddc3da8f071336080a37dc42b0bae1bec2118500852f17ac14b478d813a1dde47d82e705b623fa27ac4f518451bee5fd8a28852f0a5c3968bcf0e5a249a27ac4f5159a0cf448944f586660cc449e42978bde13d45498d21084610643bb872d1332305c7b6841f1e3e313432b8b4919860a5c3c6826f0df634124ccc99915251dde5498bfb0e5a090488544f58e5a13d42f784270846106487e8b2b083e249c4a344f58e5a09642e6805d1a42109c27a84010be2108c20c87771ae6272c77a85ce8eef3cf487584990eee115423f44f5884e17bc3a08c0d0a2a34845fd85d707ca26bc042857f09761204896899b09e91406280894c9453283c5144d218856348401d900513f6022402e8b9114d535ce12c85e704a53486690842b1e3a3ab44e5c2590bce272a690c1e5084e108c8594d058d9227da16ec9f1144a0b744ee4cf592f20182679c23b20a9333e059904a995b04948ee4aff92f23d422d6c0910b59272e57f825285b3006476e42d785b20b5c53982df139502ce05980ad12f1321e795847e98cf051421f900494c329846338c570742312a633c3a3074e34d20cfc19f19092cae59591bf2381131e22a84c696af3b3478945c984d6171e2e385c916ad26164c28945190e252a629c8ab17a5310e0d383f90345) (ReplayFast.packedGroup 6 0x144c74441e983d20904507828b0e6a315a145c3a50c763144623828b18b507a61208d351a5e33dc0f48d0c8513263c77b83110f8a0a22188c3a519b631fc6648c970cd2186a144ce1f1bb639e40f4c533068d027e214842b0622027c1e386890af1027e1888b91018e078c215809f0822279436986cf07a23fdc83e8f63051207a2208c52117221a1c33d85b9171e13248a0844504b1027e21283111e020c4406381e30856035483e815f1ec642cc4b884111fee2e7c15191410c56009418782590486242c4fc86571596241c55380830452062c04f878a882304d437e8b6b08221272188c42508a61b1422983d108361e3c32a8453018e44944b8803f03f2313427d850b0f3622ac8a0831104b2090c48589f91596241c2618aa70d92422476682288f37119c215847f1df6084412a87d70a7e1e6c1c747d797ba286c5f0478f8caa114c063841b224a00fc0fc8ef509fe268c36f909309623c9c4de459b87ca166a32ac4530d8a1952375d14104b119564b8865508a63bd41e886eb0f1e2a744fc478f929a267419e88c88dd7049c06386bb08ce10ac15081f90f1e1bac54e853f0f3609548d58a95035f27244ed81af14291e6e2e58ef71cbe1b245ed478f8f361272375c951124e46ac48489ac8d773cac88a847e8cab114c0f48ef488a7109422941e988562e4c0f486208ac3277c66882171bc9114e22980c703c642cc0af813120fa10ac2b0911d212212722b0c1e32166057c0978f6320fa22ac2b0915d0a0a46f415745618856078c8598561093b45043104453818e3eac0f190b3085645040af813120fa114c4cf8dfa88a71be4455911d0c41101e27d8ee0857b1aec15e438f99821aa21b6ca230aa2289215ec49907ca1272063c4291722052c0aa82d303c610ac15e82fb05da0bdc12c80e3092e031c1c7824d012604141b684070b2205fc186845313ca1b4c2908655084a11fa229c42b07e6119c4ea86bf07ee1094229827d0dd62a3460546eb8dd630c43c7893a8dd71f5c6db8e2d1d4e2694740445388ce30721b6c2bd05ee052c12c80c7071e1fa424b82fb02aa0b4c37582a9093e0a144b88e8f084a119c24f836d085609f4605847f01aa227c35f867708a62f5a33bc98f11f2354c6a08d350cee33b2082c093020a0c1c58c46eb857a0aa417b86df0dd628723f4cf3d02fe106c87546eb85ee1b7c44f438f871e0fdc1c7849f057a0bdc1698e8f084a0af44b8838f093e0bdc24b82ed05a6116e2338c0b06da2f7437e8a9c871f0af417b849705da10ac1c7897105520a6c3cf8523002a260431086fd042a441c7ad842521ee28fc1f6caa70476241a1c7c14b057a0bdc12c80c7092e038c176897105520a6c36f8a1d084a1b7c1c786fd17ba2f421c7c6df04a61be4188890a857b3fdc15e825505e23e4415e82551fea0af417e82f102aa3c8c0fa81f70f9e3eac00a801909f613fc13f8425085603541c7853f12050e3e4c18a8117b90af65c8814b02aa035412c80e3092e031c79181f503ee3fdc7d58015002e13ec27e82bd08ee0bd423e838f16fe26dc24f83ed049a116c11b43ed83ee13fc169846704a641043f48c0a857b07dc27e81f5002e3eac7fb814b04b2031c0f180e3172210ac4dc82bd04b6171c11b884d02fe0c3437783ec857b07dc0a58259018e078c4dc82ff09fe07d400c80171f56038c5c886eb057a37ec0c0cf5b03011bae12986eb20823a8c76449b99f563fdc4dbc6df1bf50b1612882c48b8f024c1838b691d9111962e38464921b2f742e54903937226dc4da48e785e2209c3778e4891cb2fbc3e28e890a263a1a3e2c50d0a1e3a2a349c7c51219112e53984c5148229744b28a2d08961a4a380d0b91e9a067a254c4a912991a4e349870091b32db44a6473580563c5439a806a80c323640308925064e240a46fc41b16d5236659d8a0291ab195c4838acb0316090446a463b8cd20e9462d453f8a7e18ea33bc0f3055514fe4ff86770a7d235646a88bf11be239447381af11b12a0620d838c945310ac212841b08023a348bb49b9950226d40178ba320024154052818b1ad926de6838d530c4a344a4dace0f1aa236f47558e33005a3c6a47cc24111f1263e6a88e9b1d0e452c75548f991f22e8c01787bb0eb642a4052818b1b5123e66cd8e77177a3a223f4c7e9060223e24c4cdbd05323aaa4c1ca9d17111fa64838657005a2f7455389070fd22b2a49bc4c30d922b2a478c6f70dda16e23ccc79911e1210672b8ca5073e391230bc50f0c2d08e60f1842b05e209541ad823884fb24dc84a8982847308e4420827c81f343f44c590fb212a26244c7898d01f1260e4c689b8926f260c49b8a289307155c2a98af28eaf144c3ab4939a12a26da096c12d053918ee4ac86771299185e3338616847301f40828238894b1cf431d8aef0ee2129440448d191a222fa471c8e3127124de2aa8af488d311a4237846b130511a62348afd094624da234caf108d22ca24c1c91b09462ba2468c95b094e2552252c4a5094e26d23f7c7ef11a2250a18cc3190666260a550cbf91a6d2a765f68a9d04762fd254ece0f1b8e086c6444a9591ca289c19489e6952300bc6204a819d12387470286251d0d24ae14782991ab123f617b8262845b162c11644d991fa243c495892f1f8e136250ec9ef11c20cd450b48c5813a250a415ca1d2145))))) (q (q (q (ReplayFast.packedGroup 6 0x44dc61b8e3103061b3444483430bfe080a244c4891b0115361538d8112e238845cc8e350a1a00dc68b818b0a9a206c3ac87b9014a3e6406a8393072e4404711454d854e360401b8d17031625c47108031173238d45ef81f911c213f416081b90a9a11c429c82368a9b23842868df12342020c2a6907502561afc2aa82f718790ca604187870eaa3c1c85080a706524222310c62106760cd44b1462191820cbc46345978a361a242cb913c8c370ddc3d78a908c3300c40178cf08bff3e9485645b9930e40cc6c845ab84120a0a2d3c6ef232d165e36a86d1077233e22c8c3c906fd101e203852711ad03a601980e906fd15368248fe32111152643b89d100d22512292c5631cf5136600390a289a7001c12e42bf9d6a1bec570412d838605cc0964109857e0422261c4ff09f61b0224ec0ed08b700dc880445987fe017222bc00704c511562fd80f115a1114e38c8f75161d11462358fc08897270c61f8944889344444cf422b8b0208aa222c6c91a7104ae017812b1fa9106e28987930f2a1e4478384f9105a169c208c54d0c310fb63af80da879b25e411a43a98d9a16ba11ac237046a0324238438b91520274491436d8bde403a1a3c5ff0b550a461488c18868309241198ff486473eac188c00704f90c2e25c81aa85130f2c88b407f8032007c03f4239874608e213ec5eb11f908e61ca8cbe83c71b1c274908501fd072e5f48d510476383a0d2ca130aa228520c9c6e91dd5060638f8c1f0c92267a07cc33d1229038e61489f481871c2c18540b193a2280c19189e2815743ac1874079831634da003cb91000e02c407680f9000e030c03c80ab10a20592055c42b01f2109406181e301c6001c055807d02c21ddc0b8816f02ea048c79881808187038c21580f9084a15e4003869523ba048c08e8f31028a29ac061817102ea06068b585750a3228a20a5ca451fd902ae0038143015503e607680eb01f2071c00340c38186065a07cc00703c6060407c8425000e119c23b847b23ba06ac853914105a60bec346849f02e6106c25c83f107ee0c440fb84fd175608e207cc00703c60604212800703c603e47b190b309ba069207cc0070856052c17b81ab09ba072c20d84b907ca0fdc22b82a905a60bdc00381e31f261a44142800704b210ac2128467032611fc0d5849f0582429c0f180d504fa09345d584550b2e028407c867708b224da13ec45b1d1d08e611c83ed17a108e65ed893720f5072e00383f10355064e13e82891531052e0a58425000e10ac0d590a7058213740b88173083612e41fb863503960bc412a8239046207a40c98be91369072e00390a702e622ba0c0c0ab02c104be0978d92825b2eac12940f983022652003c0ed03c603e40e5800702ce2cf486c40f981da03e4003805c81f303e4212804281f303b421280f90856445c3e740f9885203ac07c825505fa0bc417b8425000e078c09684131f5607dc3728f2911aa13ec5c5412d84aa0bf417882f7000e078c215812c83bf23644b2412d88263fdc0fa8ff50dca3ca400c812d08962b740f48e2881f303ac212800703c610ac214841302c204cc79486e501f244e47fb81f503ee2dfc8e58e7b002e13f427f8621046e0a7418940f988260b4c17f829b0e02298407c81df0dc62af46658331125d077e13e8ccd1cfa36c41cc818b09b103e60ef80f8862f1c0c349832d062d0c7e7b5867486230e2c7c783888513263413e893884b7202446489230aa624820f4d0ff21f21142003c0ed000d06be6078efa832727e44a881af1421001e075800683032ac45708ae515c646c4569417b93c20b7c51540c7879a232a062c961063e240445f409fa17a427425d406b83021b7a033c5251db1001e2158007078e019c23d857880cf001c1e3809f01c610ac033806b0cfe1a3c8a08b9104b23a34535824d01261ef4050406b885615e2033c007078e027c06381e321661a2433f868f0856078c83e8bb321221f3c4f482ae800f10a400383d1018e019c0f18425228242ca033c09f04b2093406381e302be04d483e8bcd000e10ac2c88b91083610945b590b30a92148c48e40079722027c06381e30856001c23b847d2282096412d8067049a3c04293868709a2057c1dc85970a12237c2a44067813e001c4b884771722038c06388ab00ce004c77a8a6b133e13f427f80930fd208dc47d8a1880cf001c063809f228211f423b81e302be106c5b5907d179a22ac4b880d504b2090c4cf806b17f6019c0cf817b0986195c36488e880d743f432b8907124e2fca033ca930f09001e06381e3000e3c0486a400792e22e4404f80e3018e119c215806704aa0934124806b021e05140098c4d1dea29ac27e84ff05920a140b580930fd22f5411b8045018a0c041868f3706fa0ecc23f844108b20284200870908ae127c35f8007032605ec50d8c0a8327172c747417b97f62d141208a92800f10ac87e80071316134c3fc876f12a243ec5a2836912ee064c2dd85de80d7031c86d40679722027c07180c703c62ff486d803f028a019c535817b0891001e06a8289051607a42d78815103620743c8874f0eb21e8c1888341000e01ac507881705b901ae017806b21523312003c42b01aa0db41d28817192200bc003826d2152323a188c42b01aa0d04188836d05ba38fa188c4d3102e1fec3e183a9004e01aa145cbef0a1a) (q (ReplayFast.packedGroup 6 0x146463983a509811466075839f109e02d41fc84231eba440c17b807f046a0aea260c57f17d636fc01584c104ea090c11e87451ae113068cf87b1040a1e846b083411ae208f426042058f623b040158533008e086c43585d722660812265cdbb03562a32232c1ab11c104e609c846488e34134238812b08e240140448f1d007627ec153904d056e0172238c1251e390d3e27d8212857735cc131429d854200fc5a085271d8a02442bd4189805e062213dc0f104ef063c12fc03102323c6478a40cf8a32441c0678570845f120408641cf960e2eac0d1411d83ba069c0d58f29011605bc01989be81a7001c75840cb82e60d3c1bf80331f25032625c81a68123166406980cb0122050c091811d02e611c406481cf202e0c4c35a91671cf5073e17a82fd02a204940ee8007053a1de430486970e4e0982069c091028611c4091811d01920bf41a780070d02098435c82768123048c08e80cb02e60d3c0ee80d30342024415b80891d5d024604880cb024a3acc13d409183ba0d3c0b980cb023a048c0d080d3011a0244265805c8343073c87340d3824a047406581732282034c2ff827b04be06840918125023a05cc1a781dd019208bc15d90e684bf001c12f427b82e609ec18740d3824604740658173069e077400391151d6615b402d80c9130a034c7d78f2f203517fe39385ff06261de438345ff8d723cba2bbcda104c503a60218058819f1a3c33f8b9c819715dc20c8173069e077400380cb01a229ac10380b30b0e098a065c577083205cc1a781dd000e032c53582070166161c13040cb8aee106400380cb019e3f2c074913b0b9d03a62bb80cf01963f2c23e8173069e07740748f928aef11f423d8173069e001c21687270aee166408e812314d6032412c4599a3c20fe48d2457785fa2aa2111c5170c3d01e603c8d9c8213088c0844319863230f22a3c51f0a7910de003843d086e3c9c03f86e4886b1cb412e440b8e2a11bc0348434839327e444089db142228342058a04837706ec0e481628a1722a4451846b114913de0108017045e18b2251c18b11c10ff62bc8f7100b10ede1d99124873f0bb47ab439187464562182c0530a5d04ae0a7812a80730f0401c42ef800e047416c412b800e319a039c2ef1761017e03991410256017c78e8fab1a2e090471b412b80be04ac70a8073108e3bd44a982d680e7017c03987cf1c6901ce02f8847193209647918e2102560e9403985d700b2092478e8fab1be2345c6168e3680e704ac70a805f108e326410e8f231c420e94288826301aa01ca090c37706521ed202fc12b1c2a142c71b812119320c1402f8e21077e0ef41f88e351c561a7471886df043a19b436689c0811f0f1c02e405f825638540908c9900be087471a86c5055d017e2858e37011e345c18283930a2a048464c87af0f761d443da805f1c46009c0958e1509ee38ac1e38241065238d46f88ac10c910c1602f8e230722048464c850b1c6e04ac70a83051c6a143410e839f0086414c7104305876e147c02f8e23024232642858e370256385428a83990f5e1eec3a8830500263602182c39907fa085c7638dcc80bf048464c812b1c2a017c6e68971060a388402c8ac11c6a147c77243b780863882182c05f1b9a048464c812b1c2a25c402e8e21076e2b0471a405f824232640478d170a1638dc095805f06090e460908c99011e345c2858e370256011402480471c463734182c6fd0a8e3bec1c884030bc60e4c30383af1c4e3884777919e824303b45cc8e35011e345c2858e37060a0904090812b1c2a054c0a08e2b0d3a19b413189591e2e086460a8dcd1df63d92182c12b055d04862858e37011e345c120812b055e04ac39687e70a3e04ac09082590a1604ac70a85cb1eda3ecc09282490b4e16645d2412182a61a72047c0eb011e04ac09282ae811f048401e812b1c2a2f7c05a89fb0112098c76d8e35011e087410c8c991b9a3de415b882f03ca02ba047c1210256142c71b803d04ba090c4b88e2104c602d40478e271d5a27ec04d8df1055e0c3c78b823d021e2524470895511de2b1418287190946205a090c12b055e00f40958bdf0aee06540cd8121015a008c0e7805b12e201622bbc12b0e5a142c71b90071be208f4802808f1c4e175c4b88e21158a090c12c450b82560f44157412b864604aa1a1c0d504f904ae1a18c990a1604ac2ff8e351e4638841cc83a31c4615dc71545ff8256142c1a18c99074a17fa095c413025519261a08dcc8bff3c8c710412b8256142c78e412b9b02142c1a18c991c6e345c120818b0bfe388428a812b0f5e002c04280830f62389c6f88ec10c3a1f3c7fa8dcd1c6a090c10d8b588bff3c8c285c2a70a1617fc71083f11b02345c0c58e371c6206ac36f863b8d9a24d22ffc2a71b02142c68b818b1c6e09041428343193214542ff8e2b0c760e941cc8e350aee388a31dc5151b0204ac00780851796389c1f28e308bff0e8c5a645778a3e14ec1db85768a1703ac4b88e21108a142c5f58e35068632641538d81005238dc1d282f705da098c12c85d704861f246e68bcd1be215362c08489847a09d21a1ce3717be00dc1a1823d048207d40fc8df11a2e13f40468b071f0a039c89b81732312051c0cc4343908e38dc4b88e21173238d403182d317be0a14153854d0136039c24487bb0f6a1e8c783884f07f2) (ReplayFast.packedGroup 6 0xe4462e853301f60e7c2bf83e918d10e7e1af91311d7103ee0018c6b0c3e03ec510882c87231d1412580e71d5a05cc4254351847a0a9c1c8884509f62fac1a889710552000c289829b050a358c6b386c903e217ec1af83a918be0e7c6ab853307d235a42bf84f9103e088a1d4c2a9054e000c14d8d630bf625c46b38391050a00ac8f583f91ad50e561af85130b3e00443d887b7100a207c2084391847a090466f4351847a35b21a1cc71192e336c25f8cb6851703c42fd9070838b03ac2384107838a041a095d04d025509d60f288e6807303b401c419b9086116201dc03b016a066c82685d0847f14344a7421986a2125210bc4c71719081628a8274820f06dc083419d800e219a0abc41f16f9051e0208ebc824318844c8896f065a234a06aca571a46062c6c540cf88c2117c2a1838c818323845368a168017002c38a87171569002e57a871d1571000e0608db5042e25c46cf80cf1b8214540018c73043235840058beb1b7e055c1458d908017033c6e08cf1048208646b0800318e603046da821712e2367c1d180cf1b82145467883770f761d441c88d91001636fc3e7829b1db6005c0908d7101aa15f42bf82371b5a45141b584150995035610c8d61000631cc0608db5042e25c46cf83a3019e370428a8cf106ee1eec3a883911b22002c6df87cf0f6a3c1c3ad8147075236ec06a90a90339035606a88fc801725c46cf80c11b6a000c63983a3042e033c6e0851506ee08646b0821b040a03540054219868235c400180c112e201741458121819e37044b88d9f018236d40018c7307461454678823f0241085e4b88d9f00560862060c0c1042e0d046b04217800631cc0678dc112e2367c1a18dbf0a3e0e5410b83c4872b25c46cf80cf1b82000c63983431b7e147c1dd814707320e521e2c9711b3e033c6e0800318e60d0c6df80470a2a416c06a83bb028e2fac1b682630f9e33c417c850081830eec0018c7312e2367c0678dc10a2a051c6b880c11ac20d0c6df851f17d615d4678853b047e36941cc81208687011c28a83a50436414a060c3bb000631cc4b88d9f028e151c6df8011074a1ec475f80c1078a369402483428183000c63989711b3e051c1dd85471b7e00443d88ebf03fe03046d283c5878a0eda060c9711b3e033c6e0851507321ebc3da8f070f6238043d0858106be087429890a5207a36441f5828b0c8a33c42c1823f04523cd42ed80c121110eee0018c7312e2367c0678dc10a2a0d7c1c983c707661ebc6df8da50f621ed429880490f423804783834907060d0c10e821b1b2235841458cf1068235c461683eb0452176c3228c07047e1a8c8444343819e37044b88d9f0a2a414a0cec3e51b59002e1d285110015033e1dd8003019e0c8c02e40cf800631cc29180cf1f56085c6df821d033a0d0c6c84217828e0f1c29e84971ac2085c6c8419d92e2367c0018c730056004410d87bb1ac21d6c1a08cf31ae1033e0ce8007019d06760018c7312e2367c0a38393074a0e646df819d1b49033e0a38b9b091236fc1e38497019e2f24280448987ee36ec4b88d9f000631cc01580110f7608143ad8d610682012c6b84441811e14f21e2c403081a3f346d643959dca369210cc00318e5055e1d390b51e924562005d05b0016382a0a3c1571ae2051c10c8cf0828f17ac6e0800318e625c46cf85d7185a0e940a342198bd637040ab8d710b0225c46cf8515000631cc01585d717d636fc1d2848882af25c46cf800318e617bc6df83a50056055c2eb834110d635820abc147000631cc10e821b1ac236442f58dc1000631cc2eb89710682367c6b883a5185a0a2c67841478bde36fa089c44d02260172001c3951b7e2e6c01b879f1b82000c07687e712e2097413184fd09fe367c121815707260f241da81471b6a36946788bc10f621ecc3d08e011dd208a46b88f850682358439b8b2d176e11046d78d9106b22d0a0abc9711b3e000c1ca8dbf006e1e7c6e080ed04c6211c880912905ee36946b08b931b220e5c10c84a882431864090414792e20f2414584c10a323582001c0370f3e37041ca8dbf0a1a175c1e2839309ae367c3f384fd1736000c6b88f850682358429981471b220864449855b0c3220343a28ec1048637120a3c539046e01dc0ab81470e45000e01b879f1b820e546df850d0bae211c2a680030b32364414d823d00be41d418188150f4208aa2ccc54d006e1e7c6e083951b7e14342eb842b05a608f483a88150f421dfc121843504b1153601b879f1b820e546df850d0bae0f141c984d70a9a367a2c1c58119e2186411f827489af0f041e2c3c50086367a1e2c3951b7e00dc21591011b4a44a47798051009e3b5c03f879f072e1f9c27e83c50576127611b82351856067a1e2c42b108e0bdc12b843487773e7c6784395872a0f146cf43958bde03b480f8395077645521cac5ef203e0f2c26b80ed00fe36d41ca83cb09390e566d2912b072a3d2c2c18dae8777090c1e585ef1d1a407c0768ed7173611dc23d83bb085a1b8420785d307ce0fa4417844d1b8233c45d187b10f4208a43de8d708ae30f9437044cb882e0fa41f283dd099514660198d9f1b6a364476d8dbf0a66086433683a10c19130642284fb01d644a48ae83c902c6079455f428b807a03ac1f48dad17d636fc7cf8dc10516367c5cd88451e3a13ec27e90d70bae))) (q (q (ReplayFast.packedGroup 6 0x1b41a08ddd184e1d12112c24316b103e6021821f06220aa400688e5000a0a1407c803104433c543dd876d022903e614280050622014400680430552239410f83e90d96002414d8e1705360c4470f8051191a387436582a9093e1b7c14280f9047a37ac1a08dc9043626b207cc0f90752280a004c1f1134a11542fd80090052187c65b8caf196a207c312857f190613e4299834118ed087e0c78004841b1dc44ce42018bf63e720f1c02d01ed05ae0428c3a81f7421427440f98a26078a07bc0290062312a006c5ef001903d6200841521d501ae185806a81cf063c0c58d4e81b31b242898ac881af145c07885fb211d020e3c1822080db382411e8e8a80a30144073803703f213f41768f7905ee01b47798ed700fe013c75083cd057501b621190c280a30bdc1548311006e0bb47bc81f909fa01b40418051218600dc154831105da3de40fc84fd00da020c211805185da018c1698ef3129a276400e801f00a2001c17b887f13d60bec0eb8a010e2e0d5c3d38781043e0884100853f138e173424e862c810701b401b81f909fa25c41768f7917320c4400282a901da0e4c779805500a2013c00f801d05ee05745c882fb1096115c15d8427175608d461588e114fe13d40c5846f1a7501b601b81f909fe13f427d897105da3de45cc8311000a0a6c154828505a60034215806d07263bcc88082f702ba3b5c03f804f00a22e4412c82fb0576212c2e68427083217c411a823702d64514615830d06d60284200865b093e1f6c21784f510be07641a2808308de03e433540839a7613540c587f71222121c48b406d801a10ac01b81f909fa0bb47bc831105360aa41698423084e0f0c17b8ed7009e0aec11b914518560afa006c2f708ad0016006905f001a00f40fc84fb06220a9c07d82a901b200141f48dab1b3a2d440018dbd053635fc638802b0a1e0ddc3d887bb0f4209a43a882b100da0e546af406d868208446b782430606021c116400d92e203ec18882a719de0aa400180d91b7a143c0028c711b3a2d44003800d0466357c299821b0c362bec3d885d71d82009e613825c801b0a9c188800501b203ec5a88c71055236f414d82850006143c6ce802706ee000c2878d9d1ade020c11d8d7f06062e5c5ca87b10f761ecc3d0879107221d44774822522c613ac2c485850486003407a80f7041a09842eb855900da198c32f80d6841b35fc6b783030f6208ec3d0820d1b561eec3d18355067e06441f28db884d31e447608ba904d2357c1a08d6e84db154c45342038a2217ec365839e800b25c40ae80d901f60aa4153800305360a148658db31afe36f46ce88e50bf6199c1d09045109220b4002802f0f2209b467787d1060235bc0dacb0d1089036619182fb229a17bc17d82a701f603641448c7081b303ec153851f1ed2357c2b9853b1b4601341b0852b07260aa4001829b1afe17ec0f88b97172a125c6d98285077e367428b8b83005643cc3d887b70cc219947008805103e0e0c1a4861f0b86111c3528375101602fc3d2840917d60f54677873301b203dc0da40fb85520a9c00182850d920eec1e280fb0a26187c7c48ba281f70f141dd837b06a20aa415380030d9203ec289828507ca33ac3fa91eb106a20c4012802b0f723c1c62083710406057407683930bae33a4880828916b90f1615383c506a225c467243c5878a0a9c154859d00061b241a883eb07ca0dea1f5c1ab0dbe366449a43c587c60dea1ddc37b06a20aa415380030d9203ec289829b09de17ec67085af10361ee45d183e31ae90dee1a882a9054e000c36480fb0a260a6c4b883bb09de17ec2d78ce11aea206c017837a87770a9c1a889710552000c36480fb0a260a1430f883510621ee478385af0afe339c5d18d94872b086c835435187f20d421c8c7a10f220e421c0c30322910d461f482a9054e000c36480fb0a26167414d82850dbe0e040468853072a13ac277857f1aee369c82f8d950c3e47ac1a8882c872b2fac2ce82a90dbe0a9c00186c901f6144c14d85af103620643dc881f072a17ec6be83bb20be35d21ddc2a9054e000c36480fb0a260a141b884e90753155c4ad439581f60aa415380030a261b242d78819103e0a1430f43918bf6422a1c0c3e905520a9c00186c901f6144c142905f070217ec312861f1ad2359c5d7883087030aa415380030d9203ec289829b050a35d46b18d771af64224768881b1032120424187b9103e35e41b883790fea0e4c01585f318c203b403f843c86a3001451040fb86a20aa4153800305360a14120897117220d0407d8d5d19ca35d43a28beb108a17ec1218d9b09fa13fc5838301228a0e4463284f30ef61e54136838101de10f46cb40fb86a20d045c8824105520a9c001829b01f617ec6708d590e8a2fac42282431afa13f458383910efa318207dc35106822e4415482a700061b24120851305360a1407d8ce11ab21d145f5884503da090c6be84fd160e0e4463083a5072a1f221cfc61f1f12004207dc2a9054e000c14280fb00561b24289873e81f709041a882a701f60e7c5cc8beb18810e7e5c882a718de33b4427884507222fc207dc35106822e4415482a700061b24120828501f6310466e85330a720d7c289861f105a20d451087b9000a0de207dc35f06a20d045c882a9054e000c364851305360a14422808d09fa13fc11b8301228a) (ReplayFast.packedGroup 6 0xa6c14280d700a2063c13083f91c5d01461c98b4c8013009c00680510622001414d82a9050a01e4004806f11ca32dc70f86cb031e03aa037c311055201e424f86df004e001415386cb00dd03ae0148454801301e400480270d8e0c44154849f0dbe0014153806f831e24d482f81aa8013009c03c86c70a260014028831105360aa415382850012063c0f1845500de3432004c00500f20a1414d831100a20034013818f0d8e144c1f48009191a00a42768e1901d6206c40c876b0fe6207c08c84ab0fea03bc24085f3087903ae14d83e9050a00141888051001a009c03c8513014e063c36380091c2e15fc2118425093e0a9c773823d1bd6039e1318ead108a07848818f5d09fa081c0e7407980f2417c01380e70a1e01e4188800505360a1407b8e1b1d061b241f48e6f01d60e0418081b51c0503de1fc807881d715fc1b181f10bf6106c14840e780f2003482f83f91d0101e60738079000a00340c589711a6901e6073802700a2001414d82a7050a143c03c818b0d9203ac1f88c6d1a2200a414540eb804e01e436480050316143c14d82a7050a390c68681f101e217ec1f28d2d06c615fc075841b0a6614c42f68cf71dda34aa03cc005062203dc15383f100f1039e01380a700a20c44002829b05520a9c14280e7075e0f8c1f886df035603e46a68cd31c5e3a64749802d03e203c40b540f98d9224d2073c00500a2078c18882a9001a2394013829b050a039c6868d370d921152073c00500a2078c01380a707260034188829b05520a9c14280e71d0e0d0c7418e1f03e203c41f28e7306c602140888837174239fc1d98e69009230ea073c005004e01b418882a9001a239402886c905360a9c142818707ca002470b406d848215fc0428ee71fc62dd2013c0510622001414d82a9054e25c403680271d1634e40c5818500df127c36683ea804f0c44154800d12e22394002829b00be03c4142827700da00141548311054e009c6a781ab1d52039c1164027850a0aa40028311001a0a6c02f80f100de25c4472806d014e0e4c7cc87bb03061ec476087a1084a108c1f281e91aaa34fc07c8d090682009c67f41e987263e643dd8029185d060e0148c2f1aa501b6053839305520014036829b00be03c4142837280db0fa41fc8311055200344b888e5000a01bc014829b00be03c41428e891d0a39d40c7806c82d70d84024816a80df0a6c154805f014e0e4c006805106220014153828519b601bc65c83f507e21b7c6368cd5035618ea037ccd90a1a03c47cc87bb0eb609dc66a83f907ca316c0378cc7048202147ea40f9847a0c0c043822a81ef063c0c58d4c81d707c475c83250e95029e0288005008603e407580f7014e062c0028051008603e407580f7014e060c18882a9001a239414d828503d21b7c7408e851c363a0c69986c903e217ec1f48e6f06c615fc1c0841b1c060a440468ead06020c9418d89f704aa08c20f4c00500a2010c07c80eb01ee029c18882a9001a239414d828507f20f9469c8d371a6a3434696844503e217ec1b1857f083617b414882b1064a1d2c299853119ee07a469540f7805a00a407b83f91965029e154829b000a0c44028804301f203ac0c28285014e3a0c65b8e1f07f20f940f880f11a6e39cc1b180851876080402380490562376c73481e98a824492053c2a9053600141888051001a010c07c80eb030a23941538285014e3a0470d86c903e217ec0c383e91cde0d8c2bf83810836380c14883010369061e69981ab0459029e1f283f905520a6c002831100a2003402180f901d6061447282850d92029c1208d35189634345508d2d046607c42fd83630afe33dc20d821b008e14cc148877506021d1c1128b46814f0f941fc82a9053600141888051008603e40758185030e343470b80850afe20ec053418785520a6c002831100a2003402180f901d6061414288e507ca1b24004418580be3a147458cb903e203c41fc83e5005234e473a8241178e0d8c0428e09014e0d043a98b771bb903ae14282a9000a0c44028800d01f207a414d805f01e2010c0758185000a0a6c154805f01e200c414281110f760de20c2c0311d56336c00887bb02231db408840eb81d63aa40c583f91aa903ae0c1805f11ca03ac07383e500df00c40c58185030e34fc6a98c5b16f200441d287b10f761ed43d08ec10ea23c1c68d8d09068233fc10d804716b22ea415a834b00dd03ae01e83f90dbe3a9c66a83a501d601844fd8ead061d07a607c8005050a07a41fc83e9046a0c4415486df000a3aec3db881f00620034028829b050a38b47178e2519260e94364857f09d21ea42a9899c83d3001475d87bb0eda0a1408a800506220a6c14281e9046a09860c58d1483d30a1414d80050622003407c822107ca3aec3db881f006208d41308d0f1a261b242bf84e90f5219742eb81e884c3062c00242219d761ed478387b7103e088411ac0f1055508867178d11043f090406c40f986220aa4006804311ca0144002829b054e0a1424f821f01f2078c0d5822103c6127c36f88e5050a08d41308e1f0d961152130c1e3050a1b1c22a89251a1a3234120875700d2234a11acd391d1608b612088e081f3087c18882a9001a010c4728051000a0a6c14283e901f2017c078825f1d1232e473a802900db044418882a91d161b340288cb90eca1d9c7608f0701fe)) (q (ReplayFast.packedGroup 6 0x363c07787b11d821ed428a805d18c6338c1948d650682356c02c82470486134a123c4f3078e3632112c1e12011081629d91ce836b10ac2388f1d08660aba028c1b50b2a01442d341b58bd2091a028cf7d0b6616d4282805114f106b682e8268835311ec17a8f7f07962ed20bcc1b7234d04a65cc805c824b10ec79581ac82471bb4189401b803604a47bc401b80a6048c01a8ef3003606d40bc401b80a6054c0a88141024a006c7d1412380a600d4779815302a205040f2820502460dac7ec8089035108160a8820503ca39243778fb31ef106d60a8824f036908161508204836b001c21a4179806a0d341128b9302f23ff2094c1e502661da207ec03f0a4e0ab48b380fd0251045e2b8842c81c3001c09a8e4f1e5a058c02a8ed701c103ee1f68fc081231b2407d85a88077108c215803b00663b5c2978305016a45040278091036a0aea01dc3f5073a01642f785e70be210cc21586990d3a22ac14d864f022e005400e803b15fe02d21cec2fb1e390b562f380a084c309841d183a119ad098674383a7196d060e68c83a11a49053e2ab84e8829b013c1f0412b829a060a02bc1dd216500ee0a2814f04c204ac01d80571f950b1e0f3856c853f1a2429b8bd922a20b1a140cde104b90326302829f0c5e0b54140816f1682077406442d582e6170414f862f09fa07747c2856d05a90e6e05783c90d750a7e25c80cd053e15ec0d542cf8ebe444a14fc0cd0c0a18dc302829f059d07f60038a5081fb18dc066c62b019a07f47808ee323b903366ec81dd0cfa188c314871f03fa081c12c8f6f037e028407e86d103563cfc066839a8287050c0a0814500b90b3e09281dd1fca3d7488190091ebe098418880332052014c167439b8286110a091c12302d5016e02d8214853722ac14d439595c2300c57341fd8c5618a40fe40518d9e01421c8c1e50dc90e2e344836c870700dc11843818e423092033c3af00cd0dfe01785131e2a1ed478387b7103e0a6410f437b80aa0ed41e14373805e03ba1b5c07b00ee3f2c3f243519bee383a18ec5c514aa293c18e8a748697005400e882084730bec06941bd996206f41d08238837b06f41ce839b196906f60de8e6686931bac2698423000e222c1a48a35017e28cc51d834b146e001c44581d9081625721a5ca3b069225742138a390e2628d45198007111628e42c684b703a623aa1a4ca3b14660d242378417146d0d265198a3b10aa215c003888b082e28dc38a81d920561fec3fe87c30276209420c8a390aa20d244ae806920de29f4337818701b63f0c28982e5174628bc3d88b930b7a184c51e4349800e222c38a902b10061eb4518880f12b90d0e30a8e5e867f16942ef4325911e296452990dd14c507a60f484291f9d01465c8805086232e4479941a197220682186cb910b590c065c88406858f2e442cb418197220602084cb91021101d65c88074820b2e4408242c59722171a15fcb9105890ade5c8899a856b2e444f4428797220a1a158cb9107dd065e5c88196842f2e4410b419997220662155cb910cf10aa65c88ec8854f2e44478429b9722391a000cb9100010a465c88a9685172e445c5428997222dc202dcb9100b509f65c8896c84f32e4429a427197221342136cb91099909a65c8844c82b72e440ad41b1972206c2130cb91087d09565c883b8846b2e441d8423197220dfa116cb91058d08ae5c88742844b2e4415b41bf972206fa07ecb9101f9028e5c880a281432e44050407d972201f2111c3dd0dc1088602a852e84331cec5d68431163508064b48a5b14e223dc4488a670e26074c2c641e98e5e07ac27181e9096a080436e8e490c021012100c1eb0e5e3924214882a83f7027447b41e9896a1b7c39781eb1c9210a413e8fab0dbd063e0f482f50c9e063c2ca86291ef618140fd8567222a45cc23b85e304321baa0f4c1e91ef608040fd855e840f450422b41e9a28207a20c7d141031d0806103914105ea193c0038577222a450432780070bca0802103cf7b04f207ec88d4205806a3b12100c79704c507ee8a08b910c9e255c81791151ef60bd400384570e4e15bc0fd91290546010c3488f630d3215142d885690ac62fac21d81bf0b2613244618a1883f72e4432782f508ae15bc3938f7b04e22bb44ab902f222a2d0409381250d321a6c2a28f810ad2158c28e812b14d63dbc0df85930992468c3598a1883d3193c17a800704c617bc6d041e38326017c14c8d7518c20e946be4193851a0a3c00141139722044a0c7c0071d6d061e7da855103250616313862f0a11060e5c885ad152d05ae5c881dd0fd5046e099801a82332e4400381590b2104461208ee681f3001426181fa81ef001415740ef8a2a0dda075c02b00e1039e031805c801b0034708823b1aa9035e29f825b013a1404136838a814f001478e40798b020812037c6d10daa046a028c5210d4e3dbc2684031800a1f3a013c0051e45003611e82411a11002611e906c800b00140048031004e01443648285014e0e4c006831105522fbc7cc87b7103e088c27787a915160a6c3ec87b51e0e0364120806f00f2154c2ec86670e26175c2fa85f7047a0a9c212842101ae08840738dec81af0fe45b28b67100e21bc3fb9113134d01e668983f91c5901be0c78b4c80a3029c1c9800d06220aa40048bef000a3e643db881f0f761db43d88791004e) (ReplayFast.packedGroup 6 0x160411e8090801319a42a588e500b2175c10e89ab0e4e22ac1b2829b0dfa241c272881310221d3c78380451a6e340c2228008808b0114075402b8bae34e462d8d551a1200341d2802b00f102b612084a2810f06d40568f1d000a46b401e842b08e2021c1fc91030576130457f41b59e3a001401e842b1d4202d40da8257108a25c41a7805908463b5a0dac1b50b6e0fe421986de836b3c7400281b508563a8442284fb007a02d404487bf057608541378ba4810f3c74002842b1d5a0fd40434203865a0cac47041ef8a3e00c44b883fc815745dc05541bb81ce16e2083c1c3020d008600b8020836f1c6c1064105838604120cac1c30329068611e832882ff05fc15e419b899e11a2082c1b7020906560db82c483070c4407b416989620e02087c725213a3fbc36c410d9f563fdc60f40c9a02e032461540218042023431640ef815a1f940ee819505de0682076cb5f1a75028e2f780ee810f0d0402c84230fce00dc03f8ed709fa0f32023c10f1e022f842f583f30146021c1f38523219603541118f010096043411d8df5008e03b42208ff71bf20a1415185111bd203c412f4047810a08ec780804b06be00b40f68047022a37a415187cf0c7e37e208ac0f1051a30ea087cbe107e6021c1118be1021e0f44025410f928e2f840518523021e3aec06a87bb0eda07dc1428114821b08ec64040ed8476370a051c3f717c1021e5f083f717c234041f98d19014634a428b81ef01da039429183e71a3a162c043810d0f621edc40f90191a3234a428b835f1a1617ec402852b02d20a1486341699a3234a428b90450cba2f1459f410d9a323c541b880251db6060a043c58b010e348c6948d1900963aec3d88ebf07b6466c2408d1f021a44bc68540ed97c234041f980a307ce348c6948d1901da012c86585230d8a05a462490191a4a0a141018d0a81db340468e858b010e348c6948d190bd6043c75d87b11d7e0f6c1ec919b0902100c68f819b01da0f24216807f0c9a10e20cdcd191a4634746808d291d761ec475f919b1a3e043c0cd8a0f021e145c06a82991699066e29185eb0f9e11041a380f681470fcc68c85eb0b3a0fdc1538d2307ce34748658f0101aa06ac0cd80a30d7e1b4c0dd87cf05560a1a0ddcc490b16021c68c8d25141e00443d887b71d7e1fc41ed83d9095a12042678a8d126210947f4886281473c0402583f71a4614841538ab7220e3f7405182711a4a3c7c31985111a160a1413d414d93e610ac43e4127940627f48e489ea8207141427f821305a10186002884680ab450478b81e500aa06ec0bc8c430456018202ac72d1e2e001c21681e51c921bc40818167006a049c02a8ef2824f07940818167006a1cb40e28f17000e10b420783df081a0f941488053024e3f6c140412783ca1cb478b8007085a45042068e490dde402c030c3d700c1040e0a0805c80ab01540a640e181c2001c0b281790461038601b803f02c901868a0872d00ba15e403081e51c921bc478b90c1000e097476b9013085a03440708117043e0f8437983e31a76233c47184a504823a7a070c37b00b9035e57c833d1245018602e800722821cb407081e51c921bbc78b90c100c20e0c0038ed7202615e40bc817f024e1cf425d910120160f5c6a280d71d3903868a090c10206079472486ef0e5a3c5c8a090c104d2001c070825a84d32994479833d13a1096e13486150676247c430891b04b62484235866e84d3267457b82e515d60392081c99914e5038609a80e108c500ce0b291a900661f9207ec1030c0603f2123c1331869088e11d8df281cf0a54149800281cb039c65180e50fcd087e111842c841b1c5c3888b36822721a444b8112840b0c644be8c3c829f0b643df862c822721cc44e82db113103be07685792282098a025c04b01de0fc46c140ef809603bc1fb8d8e81df012c07783f919c503be120802f0226318c5cc8d8d072e03bc3db87b507fe211c40f8f0704d1044e120802f0a2a16741b7804b00c6091c0a78d8d0a3e17bc2bc857521223a3429d8d85073203bc3da8edb0f9e01740898329002e0a7c6b282af061208da0a7c241005e14541cb80110f6a2534194821b06d5012e0a78ce30096363c120820c809725c46c1814f219617ac2918c630096363409483c7040a361406a81ab07322462025d0cb18c6053c67189711b0600bc6c5839700221eec3ad87dd1ab60d040258d64841b053c06a8464829f08341fd83f51b06087c63183931b1e0c4c07787bb0ea22fac6c683e91b0e15fc0a7805d076641846c2421f97d6087a189cbeb1b1a0c4c342420d87f60fd46c18d8f0a2a2fac6c68397086642bc1fa8d8317d636341cb8d8f07d2361c2bf8d8b00061b1c8ed85d7041a3c721cbc3a5072e318c1bd8d84841b0a146c78d8b00061b1c1fa8beb1b1a0fa46c3857f029e360c28a83710f6e207c274865d0dbe08320a7c3f51b06362c28a8f1d08660a1400186c7029e476c2aa85531f35053e40d88190f72207c0a7837086d7356c1a08d64869b11d44af421f9b1e0f046c183b51b0a0f246c4821f19c63634189c3c11b0614441e48d890726211478e8527050a000c33383710f6e207c36484e8843f2f043db87b5103e3c1c01b8b9f03ea000c142821e848f0e4c6c186851b1e03bc3da8f070f6e207c1238f1d086609a614280d90005091e1c98d830d0a)))) (q (q (q (ReplayFast.packedGroup 6 0x28944f887170856018c20c828a81bf28944f887170856221403183c9083a02bc5038975205902f62158149023202f42eb91ad029a014c21381c703ba037c1cd87de81bf071c0a48119084e42541a284671822127c08e40bd829204648d6811b017a172c08c842703ba071c0298f2b08fe02ba05ec4270232052460881d900a646b403180e3212a05ac38a8fc122f60b2c3e687fd13da04ec6f080df017a27120b5c38f01c642544eb915b0501052606583c900f6032a08cc11902370f2403dc1c700f504662f7811880a746b40298259049e046c0a4803702d5046e02991ad04b2046c7bc418383162a12027c15302b2216c01b842b07fe211c7798231009e060c39680ec830710ac095872d057504ae08280f6823310ac21380cb031e0a4489584190391032e42d842b0e5a032c076c3c30fce211c00e804f09fa0b2c11b82ba819700dc4b8872d010e17bc065842b0232071c0a98f010d3a002c22d811306d202740764119810e04640ee8f93058207e40fa83ff09fe060a08cc9710e5a021c42d85ef019617ac21583ff07861f9c42385e70be20dec00f804f01ee06c415d81051856046442f819f238a45fc3c680ec8197021c0238037019617ac2158ed703f20ffc77984fd17fa08dc12b8c2b033e00dc0fa83ff08563b5c0fc84fd046e25c42f7812b1c72054c08c830701ed0a462c78419217611dc86240cb83ba071c21580470fce3b5c0658bf0825710ac22d4035806a04aa145c9f1110a40b4503428789363ea4750422996ae08a2140c94d12963f5c4aa427b9ff20c0213bc2a30ba908b617e8f1681bb002c22b4073854a18bc039400b94360b4c171800b1e56037442d869081bb037450d82e305a6002c7d8827b063609da005c28100c6109c005842b01ba08b41eb828715ea1f3420c8ada850f109c1eb828100c6002c21580dd045a0b9c4cb87cd0832264a140c42701ba286c09982e305a6097c85b8ae505ce1d346e7427b92fe0b9c54d427791920b9c49140dd884e2ae450d800b156a1064169841f155e03742338b7d15650376215889b017e076409982d309b61f343fe80630276097c06e8a7713d508b643682e71151034e0e382b880af32f474883a51cc9010625b81c700ad00e6013804308fa01040b2834b0071010602183bf04ee010402180d308fa1a74156822c84ef010c23e83c1155509c61eb847f01c9049e660812684d30c747c98dfa8187030c4cf423f848208fa093c12711c1096e1b987af189108e659580470d51089615688e483fb15442aa89aa837f001c191825a80e70b3432980731fca41fa047c4bb07ca379a018cb9900624504047857882ff05fc25d414b849a0ad2081c10307163c045cc8164816702cc081c1bf000a1a2c0a582ff02661f8c00a86350e4207f4283860504aa173408141fd8a3600148ec41bf88ae052e002868b004a052a05bc5bf016d06667f281be816f1c4c2f040b387160172048c0b7012224c413480b2816f02dc538809112620cb456140b783fa02ce592809112620cf450940918166024459240b3838e02dc5618a130166161c1938aa2816f02dc5918239065e29c205bc007116212dc58e81d9044a127c387838510061eb413840b3896e2c740488b250e1e089424f80071162026c0598199016e4052112c1c704ee2b0c112809114262a8c1938b2484ef02445928333142509c640789a884d3284c5c9833714e1024604881fd1e39097e0e38f50828f071c0a3425d96b233da10bc21709221f2a061c0c30d6237ea12dd0c11d2908ee1138dd904c5089e06685eb186d01e60f384730dc9009617b81f500c2095c1788015041e006421182f705fa001c04381ef03ee210c19184131fea13fc13f822700f20034539801903ee13fc13f8ff508260c8c4218971002a083c012896917da08fc11d8bf70aae383a11dc23b06063bfc677423f9bde08ec68a40798826210c0f7897100f208fc0f18994847f210c20981931fea0c8c5f682991afd089e00c81f709fe09fc0f78015041e089c0c98a1513f225447c585571b95089e539894513a2112c2a4855718f9088e4f78a1505ce254210ecbb91e4a0a2a092c2a30249084e0ba84b301e108360e3811c840b071c8a341b59f321eec3ad818b16ea003c7cb41a3846e18b20b4c475087503e600280f9002a1cc20b1c705056104fe41f813e82c30b9c2a98fa106ae1ba433840f1838e477a077cf2515560b1a075c3e50d6d02460e3830a80f701ec0ee816301de06e203dc07b03ba3ca40d1807b03ba02cc0b040798326017a001c07900060a3c6be4079851a0a6402f40458412209a015d02515120392004c005050a25c404385d700b208cc0048045173e0a8c7808019004a01e401582431726096203cc2331eb6087403c8d031a1a2a845f340798d7e05a428883a5050a45c403c8cef162a350a03cc3a5043a175c11f404580121afc002897100b208cc142854b010e175c4d18045043a26ac3348bff1696342400683a50b0220ca022cc5918b63114334804480130024002872c801300144b8805904660a1404385d704b2090c0048b9f05463c0400c802b043a08147b1830e8057312c62c8c45188e31042888581047a0c0c0788277158a089c62a8c4f0f12122c3ca8a8318a100260438971000a096402c85cd04660a142eb802b0cd2002462c8c45008b) (ReplayFast.packedGroup 6 0xbe1fa8c48800f001c1318ca8800f00bc0038caa805f04946248241005d001e7808006805f0494624802f022a32941bc87b51e0e1edc3f8881f0f761d6c003803f06de021428a859d1df21f1c40080ff09de175c64f91eb0aba025c142828f0cba03640c88c8b0726154405284ad0202329c823854722a218f47dd827e824b0714003411587f20f9464f857f000e31247808ba319561ed4088cf070221036628a825b0f6a3c1c62480071e0232ac12087b7103e0364057c2851de9001e1b78007022a0dbc057411586820212003c04b1936145402c8115195602cc65380071892115c7fb80ad04820a1417c81a5036904560258c9b06fe045462440af815e04565f58006815f012c64d843319563aec3db87b5103e3c1c14c80d9047a0d04640400798ea329c29981ed193614541af81c5007a3c741f4804b0d0a10cc1428c9f195615fc1bc87b10f763afc402876d0bf617e40038c8b194208bc89640859902312464d802f0a2a2e8c0d087b4805b329462480fd0096063407e804b005a0d046408277178e322a026cc4903fe07b40df804b005a010c1f883af07c6329464e8c9f031a0d8402680850afe01b40578cab1942049408a8c8a837f14cc286852907e22a1c07281ed0b3a010c6268393075e0f8c6458c9d193e1f041b0857f194203f45b08cab0bf609043a5416396721ca4887816322c901ce03986de8367087429d85430d3d06b62398fbc8303306c79d86e9063d033623586411fe206cc11d4051819a0604028820683030bec0c080cd04c609e42d3847d1609060606681bf0dbe267c3588c1f0b4e07bc1f891410406081c0d68051151e055417a8181062e1e640f189d2840706fc066899f0d5a1aac2928206819b0a1c8a080cd0462080c4874231850e0cb419b8230850f450431580cd11ee295419889d28503077425b90b281574514055427984c611220d4c611032503be1318c36814711ec17a80ef176a06a4051411583e20452137c1c715fd09a60128456834f0fe40d34025800a09bc1fc826f097207740e3802504d109ce2f882d484df071c04381aa84d707540e9812a84c706fc2f58523220e3f744ea90cb09b20c8c1e881e50b9e057c4a98131042a094c269423b859e465211bd14108fd08c68a089ee81af448c30a80d6844f15447314223980a444a110ca75067a23da10fc273177d082e1768052801f0afc1444007800e003a100c007050d07be003823a83b7001c242414f800e053a08bc007022d0726003821e8363001c192419b800e1caa0ccc0070401063e0038ea08317001c76b4185800e2dba0c1c007226d05ae0038eac82bb001c4fd4159800e10b20a9c00711210546003888c829b001c44a4149800e223a0a0c007110104fe00388888257001c4424127800e221a08ec00710f10466003887a8227001c45b4107800e21fa079c007116903b600388b281c7001c43840e1800e220a06fc00710b9032e00388748193001c45e4081800e22ea027c00710c900ce00388b88013211c004815d009e00240ae84571e2e115c0048159000e00dc118808110b610b40ac815d006e39243778827173e134c0958b5a8013211c003800500aa098c040800501c2079c0038ed7006601540bc8043000a032c5cc80c9006e3bcc003845b10b603b40048ea111c2172c09381830095032605190cb000a3c44797869d22862e92040c15302a20154003814110b63c045cc869d108e098c15080cb084e0b242e58c1101c900061d98007010210b41f28f3d23c643ac270824b0932124c000400980120174213807f0846032c608822301c9002606480df0bd600242b281ee8013032406f897100b217ac39088590dbe119c03f808704661374211847f195a10641db8239035e00242e540df8792013a06ac419083d0326390838b00fe021c4b88f0107fe2e7c02c801501920a2436881ab001223842e580d4801317ac4b88059046601fc043842b17c2044c1b4809d001103262f5862f07fe25c402c8233136201fc12c820b030a39342cd8198801317ac0048be91aa1028601282fe807700ec03fc0250e5900ee558803b084e2b82029c13300a500ee01d813300a6038a01dc2f501be42541a2849f0076133c2f5800701e601fc17690c908ce1c8413580a10d5e066c71d8419027d01fe39085eb0192179c05086ab08ce04cc0ee82051dae01fc46d830507ae09e40838e3a81e7037c1a2849f007617ac7f240e381be0d1424f803b0bd63f9424f8721099e17ac86480e30141037e01d835505a6002c11385ef0c9e42342e4831680770464099803b05a6014e029825e807704cc08c80070e3a076c2678357212a00ec3d584670ffe081403180f30a1640b420c80de81e70464099909508ce081457383450942127c01d81c7099e2df407982210572106456b41198232133c1aa800b072a0d1208cc3551b9e2b9c19a803b05c23dec479826f0db5034e0e3805323b900ee01d84cf068a127c06986fb0689034e069839481e704d40038403085a1c742338355001603cc8168063040a067a079c0071141038e3578a8c81bf2b6c56c845115a9030e16981c71ebd02f60618dfa816b14b423640af810a03cc39c9062810346cc216400f801e020427880b480a7211c0a4811900a646b421380bd038e077406f80e305ba1aec05740e3884e04648d68149017a)) (q (ReplayFast.packedGroup 6 0x30e0288bc2810329bc008805114e6054c53380811de103066988d470aa6414a03dc01100a229cc537807b010a037c0ea818705a643041988a54810b004407784b9038e43940d5407b94de00440288a7308de15440ec800b83020b4c0054011802229d2037c06f093e01ec11080f102ea1bfa03dc0c1010a177441487ff104620f4131806f093e1b7c081861100a229cc03d8a6f0e3219bc74f867308ba0f2406180de818301bc24f807b08ce0834537805104c63f940a98a7b11ee0e1c04e8a48810b014453980818aa625a203dc06f093e29bc131807b00a21b7c3088081010a05243088a7314de2f0c337408180a229cc2a8846f0bba208c414883d0ffe19cc79d905105a607441ae8a5480f70044537814d15ce01dc539855108de1f4a03bd141008501be0088a6f02a630e4037807700a22b9c2aa896e80ef01bc5378153010a30e2037ca6f02a63b7c3fe88250022464c2df806f00a229cc37a841512cd01be20a8a6880cf11bc113401180ce1afc008815280cf019c20a85a50d7e29bc0ec822103ba071c62181c102de05cc0b889cd064e081458b8a4c80cf0cf406f81dd038e310c0b9832702a10046110801107f20ccc1938a5503c2071c7c98a4e80230884033806f00fe100c2d28a6f03b2098c04d83f507d200442508a5f0ec625aa008c5a50e32076419f8c391d3240542278e830b7602e47f3801080df084c11040618036001a02cd1412299013600d8008806b155c060402b8aa60d0a00dc3ff00f601841e4806f1732010c78b802d108e098c015869d00c601dc35081e51726006c0408035082a05e41158091009a1694079893507a60274074404d8282305450287cd142100de026809d00b100d6423806103ca04bc35080370286474c01a8c7880f7018408d406f879201845cc869d04c6018c50a80431e2e01ec58f80ed012224cc0ed833d089e2c9c24f8f051615007679c806f04920072074c09116062c8489f80f281b300145bf40cf95ce16940484079896e11cc09a8079035a1c1441c82b1019d00e600480d905f6037423d8729082e00e41c4823502fa3d9c73d40dd88f604d40b180788073105c06c82fd05a6079c01c847b15ce06f42a580f301222b1c86e8b0281b311ec39481e715ce03740048ba702ce06cc09880d881bb11ec0c5805c81b300e40de81651842214206ac0090d21034e02889ba819310544d040c183fa02f2005d0c10085000600580008073002c01c4031801600c2048c00b012102f600589a8816b002c50940b3801606da056c00b022d029600581c88143002c0d8409780160662043c00b0a7d021600584c48103002c1a9407f80160562039c00b148d0166005808080af002c598405380162502026c00b127d010e0058456807728ac46280c8805f427439282f104d9009623e8164803b39345dd400b884617bc004800b012e010c02c86fd003a127c012842717c6095c01785cb165641ea017c0970016016437e8be304ae0d0401280870bd62f7406e8046803b010c0128427012e002402e847f005e002c04385eb0802016400e91570c3a095c48680dc805f002404b8427004a09c400580870bd6017423389710802016400e91570c3a095c11c401d8bce17c420c8097010e17ac200805922ae0844107813d11ba13ec2818015003a085c09c400b805e01342138053004a082c04b800b04e2196435d8087046602840d78273008e00ec00488410d5e0302017c0970016035404b8427004a00bc13840538016025c012842704e210640ab400b8012015c012842700fe106404b841f001602140298057004a109c23f8133012e01342f5807302c9015e0298419012e107c32c82730d5e06ba029c09700a6002402b80a4810b0fc404240a5812e0094213829680af015c04b80d5012e00be32c81af005e042a02bc00900ad028604b80d480af028421384190076025c20f80870bd6010c02c805706822f7446840a1814200ec02180970832107c21380870bd601641a08bdd0181028604b80d5004a1584050800b0086015a050cf0f12e2015c01d4097800a0132042c47f0379019e0e381aa809b17bc7918009009a021c2f5803b03ea00fc0428acb120e195c05680870372019a042c1f5002a10641c684fb03ed013601280a1001225c45bf8058804b01fc0268097004a013602885ef010a0d040048419224a021c2f585d712e20964121804d033e2b2c5538907015a08a41128656810b0024042800501d102162f580091e46021402c868d01790216004805d0e4e179c05280050109029602885ef0d3a00144b8800908321a0c0de84bc812f021c069408584aa09ec028911a801f003c129406d84de475a033c02504bd01360288dfa805f1234139402d89a601fc12c4007800e326c01683f3195100b60038c9b005e019c02580071936025c64f802d194202d4042402d800e326c04d806d195602cc653804d18ea0fc4016406d812e327c033806d0095025e00383e31935019e0038c9b012e019c6268c8a80cf001c64d852900ce32ac2fd80a51da6329a052c00719360fc413280e500ce32ac2ce8ef90afe07146248617022220c2033c57f06c607146248007193602cc03382ad053a03f46538c9d014a322c650850d0a623b0c0f885fd0ee502960038c9b07e2051c1f18ca51942418c64f409787c6327a042c3f11949) (ReplayFast.packedGroup 6 0x3c02181e103f22aa427e86f1025a069a00ac3f9007a003c00a8021014e0134036401587d2000400a83b30dc20fd413180a7038a012c030802908ce2fac04d8091004a169421090c901d1009600080610726090c131800f1c82375472e851118260dda00ac0a7002500060218025002a19748a68035006e0104000805b84c6001405388430826002c5f48988808300540128037009a19748a680a712e2010201bc0150cba453478b803700020152012c043004a033c8608091002a26542a98025019e07a403f800f16b6010c32e914d05a6016c00a865d229a090403281e917260d6413183d7026a0c347fb810e80cb029c6a34025804a019c03281df002a197425b918280cb010c17b806480cf005432e8043229a0244131800f0aa6019c72e835b06b2011c57381e900fe174c068807100e70bdc0054071801e098c0338e5d050a042471988430826064a012c0150cba45340488263004a002c03889950aa639744218413131101c600a865d00864534131800f00ce09d44b94025804a0b4c032c04300ca0152033c04d152500960128065802a1974021914d001e00045ad918f00fd009600280e48003016c169800100864304012400180b60b4c026824b002a0194169806f017a00d4007804303ca3924377882721823c5c131891312e223345eb837d00e209040338001081a41a2038c0bd00860794131800f1aa233ec2d288d3019625ec0c282b3019a344c4d98105045501be007801f048201945fd40358cba00d2032c03d011a01b202dc043009a092c02d815b05ee055404981950016010c13189711fee043c0f1833915cd016e021804d218201bc4b8802500ca016a037c043218201344b880251e3a016a032c24d108a023402989cb001e13f40f981a280b7098c5a2404184c629841208261170100ee0dd8070802b010c8a08015008500de007805a802b013401b835b06b20164032826312e2104c0538005108607dc0fa802d17ae002c27d801503c60e345b180d1021100de01b804d008100de78b802d1356453400790c1009a007c03f8b5b02d62fec01b85a5007501ae029858680b30164021406595ca01445738043008e00c40124047800a011a02dcb5b00fd011e19c800a804b01340678995003f098c0078a930e81003e039800e803b06a411f801783520a646704013809a0172007c34104c6016c0238971008600b42008031049e003c77a84131e0231340098be1001a46ac27d84ff002e0ba40cb90c12282020a00bc03f009a082477d8a4b01323d3c5c986f704be023a007c00f0a0a141c27f81f703f2001400a821f0429003e021804d12a6003c00b805b04c60134002804712e2100401686fd015a007c14180f70a4e2e7c00e8015004a01ba00fc019003e24b40fc40178682016c13180050086011c4b88401217a161c7a084ba801f0d0402d8263005a093c1288043008e25c4200800b1fee07dc5bf81f509f6082400b801900f6137c1ad8359001e139c03e806b091e1af48d0809e80b7010c0f2802d049e010c029884509fe13ec2198f1d007a07141fc805b011605748c380f70b5609f202dc1c51e3a00b41278251108a13ec219834100b6073407b404787d20f941f3802d049e010c4b8804d0c3a00c4023884306b60d6406c80f90826001416182bf0dbe003417981ab001601f40f18095082a035c5734047808600c41f283e7009a1874023808103560194376819b0e4a021400680831ec60c52042c61d07ce010c0408065033601ec00587250a4e2e7c151801500dd019602180650103010c0408f4281071fbc33481ca810318741f386c5008631348d58f01001a0f9436f80470336071c3f7866917d235441a88ea50322241203dc2851fee039c5f04073808601cc8c781f680e7010c039918f03e901ce02680430e5e07ac54f84fb002a254c10a407181ee002a037c63120fe2efc10a4065809a254c0f280d91c91014e422803d1e3a13ec1758053031e05ac0c1815d042a0c5404486f904a600b2029cf1d014e0bac42284fb007a01340f081731552016c378802d09ee09ba01cc8ed127a0914029400b80161084005803914aa08b453984b7082e025a01cc065001612dc005803906aa07a4090403982a6075c005803918660b6c037871b082e01bc00580a302a629042c68a4280df002c0518072807301bc01c80710122054c005871b215a15543d38a590f3a40b4031821b01ba028c52e8647148101c620b800a8073002c20b815306aa0284034800b00de075c0f480390e22020a037c15303ae002c0f48a73210212dc3d5876100de3e9c20b8a69066a23d2037c00b03d202cc539815303ae0244305816080cb1084005c00b13a5004632182df0aa619d2005c091002201445398a6f02a60214040846700e203ec0a98a6f0102119c0378011010a01c411d80bb00a229cc005807b0b46414c032407180a229cc038800b83b2154c0054065810a054c0328071813a2302032ca6f02a60204233824500f60044131823b00ca01c43a48ec101823c8c55087cf0682097469a40c187f218e2040c15300f600440288a7300de167c2d18a6f0102444c3fe813b048203ec11d8feb00c6019405c80bb01823c8c06f905300e2030c827874881bf07642a9805d05a60602061c3e91cd9030679187cf01810206042815303f6004406184150101))) (q (q (ReplayFast.packedGroup 6 0x4534500800305ca153c0154007808601cc003400b892e000a003c0431e2e001c000800f0013006c02e4007800e04a4003807706d9001e00980430032284405a826312e201dc003800b033a04fc09381070aa6002423a811d01c20b7c05480611cba38fc02485a106e9002e0038467016a444c3fd883d0012254400a800b1456004600889e0801702d488987fd104a1fec41e8025002e002c00889da80171054504400980860794026800912a61bbc54f4009809a254c004800a80470a141234021850a1c3200fc28505ad002e5b9800a80332e4c00540098542002a001c0030042010a001c0430046007c0538009003201440008285038e0bc42c390371fee021c00140198012008c0008043003e0a1400c40098086009c028802300020d6c00f828505e23fdc77a80870011009e0118ae7003e000419d88e08033006405840259ce202d2011c04d1086008c016801f050a009477a8043014e0b042c3800f050a3bd41ac82f112a20adc013402d85a60094007847508f211f4014c9510122238450a8a0d142209ac32540258826010c00f8359050a0e441a58024804f000c0c9805f053224ac10d8c60804b009c1b381f68047010c00f828505e22dfa010c2fd000900760028001129900660e3806a802b00044fc4005803a001c0268ba7000a007400c8007096e07a41c980150fc1007600c89ab000e12dc20b80ed01222c444998b0100d2074c3ae40198032024200ac72f0029006600384b70726000400c88e0802b105c00a804d00f10066010801903a601a4785800707260004011801d03d2105c50540238086463c00340218086001c1c98001231e07a400e813e8033001c02181e9135a463c005833b096e0e4c00088e0800f001c02140098016000c60f909d04d9001e012804d0046002401083930002001c00c88e0800f0e4c004800111c20e4c00080210012008c016800b00520cec0348007144e002c19082630002279c421909c805b008c0048021006a0e4c8a6800105ee329c03480288033075400c4029816a238413581870255008e1c982d300aa008401282e5001600a45c9804d05a60e4c23f802305423bea014c021004a0b940058b93009a254c011c02105be002401a8393229a000401688e1023a27740bd80690756129c0118cd0804b0e4c000895080130084004804d005d002601080250062071c035802d0726078401a914d001201344a98c6f000e01fc17b80d100160adc1468c9480130e4c0008025004200c400482e505be002c06a89dc801300b41c98001006a11bc01982d305ca0b7c0058037023a03ec04d8009005100de1c980550ad61bc4377846f03c21a444138fb3008a09241278305039a04dc0ba849f046e06bc7e891b48067071c0358393000202d40c381d90232013405a8953000e047417b8267001500c60e3806b0726000405a806312a600bc034811902560474133800b000a0a02017c1c70726000405a819d12aa07640c382d3050100961c981c704d20134140402180420e4c0008c10804300b41c98001016a0e4c000802f03fa26ac1c98001144a049c38c8a7d1e760094034858d0dce1fec3fb87fd06fa088c50487c30fda04ec41286e1014a02e41d6802120de0f3c50f851502da0622017ca2503b2049a012c0692041008e1be80ac804301a406d401f800a002a00ec33b001500660c38090802f16fc765401588e6079c09a84630faa425c32884af086d003e021800d803e0794006805304c6003c1e4801705ee2f847248015028a313401f811f061a048c01181c307662dea00ac00d002e0bdc1e481e51c921bb447f8b93002a133c00e803b005e05a40bf401788fa003423a8263002e1c9484e86b12322043403a40179e46007c0068053002a133c23a801d04c6005c5f0802123ce03d200bc01d002a133c00680531e4611d420a826306b60bc40fb81f509f613f427f8019069a09fc00b80ab1431007e00682d303ca003c1e48e49004a00bc0a280312356048c186803f038605dc00f4031805e003c0f28e490dde209c361402f801a11d48f381e51c921bb4029826307923d8c18a83bd01e9009600682d3218200542678475003a008607584ba803f0ecc4d74017a17a451435b814b23c5003600688430041003600f809108fa00845c9800b003a098c0aa8c1f005e029c3e78b8700b6003400b81db0aa60312010d0c1003f024400a847d004a007c0798467048a02740188021069100c626780e8803f133c00e8467009e250c00f81d90042234c2298928804b007419e83271209007e01c804e802b11e4012801508fa015a00ac3c9007a00542d28047078e007a00ac025006e11e401683c90066027419b800b002a003c002803117f500ce0898051006500f6012803708f226ac0c2803d01a50096012833d006d009604880410aa600dc23c802d066e002c5c98033013a074c0328b09004a012a032c2f7001e0f245ad83c700dd012e05b8b08808311e44d3403d81c6027430780c8806f11e400e892e804b02fc7dc401d8002009400e83c900530bdc489401d804a002c0f082631fee07dc77a84fd09fe01ac16081cf055200740064025802a00b2000c00100590086000800f16b63cf44e74015808600f40078021029e1be41f483f904020004210801517d60134131805308661b5c10c8561018d008605381c5007a) (ReplayFast.packedGroup 2 0x7c50891130ff620f4008918b0051004605a8a2b0022256a002c04304c602d4003801500ee001400e808713fa28040ec82e50302119c02a401580b2000a005c263000e002c009800f9eaa000a005c2630016010c00783c9000e02bc35f81e50042057c456803b09fe008a007c07704c602d40038005003a)) (q (ReplayFast.packedGroup 1 0x4006801280030004002c00500120c8c21080148013010c78b80058282098c003800f000a00240218077000a002c05a800708ce02bc1e4847512a6) (ReplayFast.packedGroup 0 0x413180031eaa001a000c043000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26946 : (runProg 6 (evenMask 217) (s26946,get4 s26946 0) p26946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 24] [30] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z5380 u86 86),Z922,Z922⟩,⟨(R u102 Z1975 102),Z6560,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2943 113),Z7445,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z194,(R (R (R Z4792 u42 42) u86 86) u106 106),Z194,Z194⟩,⟨(R Z1286 u81 81),Z5604,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,⟨Z3106,Z7763,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z440 65),Z5127,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,(R (R Z5821 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u113 Z2528 113),Z6934,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3258 127)⟩,⟨⟨Z669,(R (R (R Z5251 u42 42) u84 84) u106 106),Z669,Z669⟩,⟨Z1783,Z6112,Z1783,Z1783⟩,⟨(R u49 Z2707 49),Z7106,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z5411 u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6628,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z2991 u42 42),Z7596,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4861 u42 42) u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u82 Z1322 82),(R (R Z5689 u42 42) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2351,Z6823,Z2351,Z2351⟩,⟨Z3123,Z7847,Z3123,Z3123⟩⟩,⟨⟨Z491,Z5154,Z491,Z491⟩,⟨(R u30 Z1506 30),(R (R Z5849 u42 42) u106 106),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u113 Z2572 113),Z6977,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3292 127)⟩,⟨⟨Z715,(R Z5288 u84 84),Z715,Z715⟩,⟨Z1832,Z6242,Z1832,Z1832⟩,⟨Z2764,Z7142,Z2764,Z2764⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1096 30),Z5511,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z7650,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5059 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5734 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6854,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u30 Z3184 30)⟩,⟨⟨(R u76 Z593 76),Z5191,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u30 Z1525 30),Z5942,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u113 Z2633 113),Z7024,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3325⟩,⟨⟨(R u79 Z747 79),(R Z5312 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z1857 104),Z6304,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2815 63),Z7172,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3647⟩⟩,⟨⟨⟨Z139,Z4758,Z139,Z139⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5547,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2238,Z6735,Z2238,Z2238⟩,⟨Z3074,Z7687,Z3074,Z3074⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5081 u42 42) u86 86) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1405,(R (R Z5770 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u104 Z2498 104),Z6888,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u76 Z613 76),(R Z5223 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6038,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2673,Z7067,Z2673,Z2673⟩,Z3397⟩,⟨⟨(R u79 Z787 79),(R Z5351 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1923,Z6448,Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),Z7389,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z960,(R Z5395 u86 86),Z960,Z960⟩,⟨(R Z2001 u40 40),Z6572,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z7452,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4798 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1291,(R (R Z5636 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2319,Z6791,Z2319,Z2319⟩,⟨Z3111,Z7767,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),Z5136,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z5834,Z1491,Z1491⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6945,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3264⟩,⟨⟨Z686,(R Z5262 u84 84),Z686,Z686⟩,⟨Z1812,Z6136,Z1812,Z1812⟩,⟨(R u49 Z2718 49),Z7113,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z5415 u86 86),Z1046,Z1046⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6668,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z3002,Z7624,Z3002,Z3002⟩⟩,⟨⟨(R Z273 u38 38),Z4866,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u82 Z1329 82),Z5701,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6827,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3128 63),Z7851,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u106 106),Z5171,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u30 Z1510 30),Z5855,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6981,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z721 u94 94),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1840 u40 40),Z6254,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2775,Z7149,Z2775,Z2775⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1156 88),Z5521,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2203,Z6719,Z2203,Z2203⟩,⟨(R u127 Z3045 127),Z7662,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5063 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,Z5743,Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6872,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u30 Z3195 30)⟩,⟨⟨(R u76 Z600 76),(R (R Z5196 u84 84) u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5968,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z7029,Z2645,Z2645⟩,Z3351⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5320 u42 42) u86 86) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1862 104),Z6336,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2837 127),Z7322,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3663⟩⟩,⟨⟨⟨Z160,(R Z4771 u84 84),Z160,Z160⟩,⟨Z1257,Z5565,Z1257,Z1257⟩,⟨Z2247,Z6740,Z2247,Z2247⟩,⟨Z3086,Z7739,Z3086,Z3086⟩⟩,⟨⟨(R u104 Z392 104),(R Z5087 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1418 u12 12),Z5774,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u49 Z2511 49),Z6896,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z617 76),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6052,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2684,Z7074,Z2684,Z2684⟩,Z3417⟩,⟨⟨(R u79 Z792 79),(R Z5361 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6472,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u88 Z2898 88),Z7411,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R (R Z5399 u42 42) u86 86) u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),Z6592,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,Z7488,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4819 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R (R Z5656 u42 42) u106 106),Z1298,Z1298⟩,⟨Z2338,Z6812,Z2338,Z2338⟩,⟨Z3115,Z7791,Z3115,Z3115⟩⟩,⟨⟨(R Z480 u12 12),Z5143,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1495 u94 94),(R (R Z5841 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2544 49),Z6967,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u30 Z691 30),(R Z5267 u84 84),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1817,Z6156,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z7117,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5457 u42 42) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2096,Z6684,Z2096,Z2096⟩,⟨(R Z3012 u106 106),Z7629,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4886 u42 42) u106 106),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1341,(R (R Z5710 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u102 Z2382 102),Z6843,(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5175 u42 42) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u30 Z1514 30),Z5869,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u49 Z2597 49),Z6996,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3316⟩,⟨⟨(R u15 Z728 15),(R Z5301 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1848,Z6276,Z1848,Z1848⟩,⟨(R Z2779 u38 38),Z7164,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),Z5531,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2214,Z6725,Z2214,Z2214⟩,⟨(R u127 Z3056 127),Z7679,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5071 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,Z5752,Z1393,Z1393⟩,⟨Z2470,Z6878,Z2470,Z2470⟩,Z3209⟩,⟨⟨(R u76 Z605 76),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5996,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2664,Z7034,Z2664,Z2664⟩,Z3359⟩,⟨⟨Z758,(R Z5330 u86 86),Z758,Z758⟩,⟨Z1885,Z6412,Z1885,Z1885⟩,⟨(R u127 Z2850 127),Z7335,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3670⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4780 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1264,(R (R Z5569 u42 42) u106 106),Z1264,Z1264⟩,⟨(R (R Z2266 u12 12) u42 42),Z6746,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3093,Z7745,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),Z5104,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),Z5781,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2519 49),Z6900,(R u49 Z2519 49),(R u49 Z2519 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),(R Z5236 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6080,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2694,Z7081,Z2694,Z2694⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5369 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6484,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7422,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z979,(R Z5404 u86 86),Z979,Z979⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6612,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2987,Z7591,Z2987,Z2987⟩⟩,⟨⟨Z244,Z4836,Z244,Z244⟩,⟨(R u30 Z1307 30),(R (R Z5665 u42 42) u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2344,Z6817,Z2344,Z2344⟩,⟨Z3119,Z7813,Z3119,Z3119⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z5150 u42 42) u106 106),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u30 Z1502 30),(R (R Z5845 u42 42) u106 106),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2568 113),Z6972,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z706,(R Z5274 u84 84),Z706,Z706⟩,⟨Z1822,Z6164,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z7133,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u81 81),(R (R Z5491 u42 42) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2131 u106 106),Z6700,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3016 u106 106),Z7643,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4900,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1364,Z5715,Z1364,Z1364⟩,⟨(R u102 Z2394 102),Z6847,(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z551 79),Z5185,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u30 Z1518 30),Z5882,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2622 113),Z7000,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3321⟩,⟨⟨(R u79 Z743 79),(R Z5308 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1853,Z6286,Z1853,Z1853⟩,⟨(R Z2801 u86 86),Z7168,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4651 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5543,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2223,Z6729,Z2223,Z2223⟩,⟨(R u127 Z3063 127),Z7683,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,(R Z5075 u86 86),Z364,Z364⟩,⟨Z1398,Z5764,Z1398,Z1398⟩,⟨(R Z2478 u40 40),Z6882,(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u76 Z609 76),(R (R Z5206 u84 84) u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u88 Z1649 88),Z6020,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2668,Z7055,Z2668,Z2668⟩,Z3378⟩,⟨⟨(R u15 Z767 15),(R Z5342 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),Z6436,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2860,Z7359,Z2860,Z2860⟩,Z3697⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4786 u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1274,Z5574,Z1274,Z1274⟩,⟨(R u76 Z2286 76),Z6774,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3099,Z7757,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z424 1),Z5114,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1433,Z5788,Z1433,Z1433⟩,⟨(R u49 Z2524 49),Z6927,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z657 79),(R Z5245 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6099,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2698 u84 84),Z7101,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3500⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R Z5375 u42 42) u86 86) u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6540,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2920 49),Z7431,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5381 u86 86),Z938,Z938⟩,⟨Z1977,Z6564,Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7449,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4793 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1287 u81 81),Z5606,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,Z6783,Z2300,Z2300⟩,⟨Z3107,Z7764,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),Z5128,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1452 30),(R (R Z5822 u42 42) u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u113 Z2530 113),Z6936,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z671,(R Z5257 u84 84),Z671,Z671⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,⟨(R u49 Z2712 49),Z7108,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3512⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3828,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1038,(R Z5412 u86 86),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6656,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2992,Z7604,Z2992,Z2992⟩⟩,⟨⟨(R Z270 u38 38),Z4862,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1323 82),(R (R Z5690 u42 42) u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2352,Z6824,Z2352,Z2352⟩,⟨(R u63 Z3125 63),Z7848,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z496 76),Z5155,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u30 Z1507 30),(R (R Z5850 u42 42) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6978,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5292 u42 42) u84 84) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1833,Z6244,Z1833,Z1833⟩,⟨Z2766,Z7143,Z2766,Z2766⟩,Z3604⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3866,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1129,Z5513,Z1129,Z1129⟩,⟨Z2191,Z6715,Z2191,Z2191⟩,⟨(R u63 Z3025 63),Z7655,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5060 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1375,(R (R Z5735 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6855,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3185⟩,⟨⟨(R u76 Z594 76),Z5192,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u30 Z1526 30),Z5956,(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u113 Z2634 113),Z7025,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3326⟩,⟨⟨(R u79 Z748 79),(R Z5313 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1859,Z6312,Z1859,Z1859⟩,⟨(R u63 Z2820 63),Z7295,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3654⟩⟩,⟨⟨⟨Z141,(R (R Z4761 u42 42) u106 106),Z141,Z141⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5548,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2240,Z6736,Z2240,Z2240⟩,⟨Z3082,Z7736,Z3082,Z3082⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5083 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,(R (R Z5771 u42 42) u106 106),Z1407,Z1407⟩,⟨Z2503,Z6889,Z2503,Z2503⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z614 76),(R Z5224 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2678,Z7069,Z2678,Z2678⟩,Z3399⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5353 u86 86),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6456,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7390,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z961,(R Z5396 u86 86),Z961,Z961⟩,⟨(R Z2002 u40 40),Z6580,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z7458,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4806 u42 42) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1292,Z5648,Z1292,Z1292⟩,⟨Z2326,Z6806,Z2326,Z2326⟩,⟨Z3112,Z7768,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),Z5137,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R (R Z5838 u42 42) u106 106),Z1492,Z1492⟩,⟨Z2541,Z6959,Z2541,Z2541⟩,(R u63 Z3265 63)⟩,⟨⟨(R u30 Z688 30),(R Z5264 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1813,Z6140,Z1813,Z1813⟩,⟨(R u49 Z2719 49),Z7114,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1048,(R Z5417 u86 86),Z1048,Z1048⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6672,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3004,Z7626,Z3004,Z3004⟩⟩,⟨⟨Z275,(R (R Z4883 u42 42) u106 106),Z275,Z275⟩,⟨Z1330,Z5704,Z1330,Z1330⟩,⟨(R (R Z2373 u38 38) u42 42),Z6828,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3151 127),Z7852,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5172 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u30 Z1511 30),Z5864,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2594,Z6992,Z2594,Z2594⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1843 u40 40),Z6256,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2776 u38 38),Z7150,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1158 88),Z5522,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2204,Z6721,Z2204,Z2204⟩,⟨(R u127 Z3049 127),Z7664,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,Z5748,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6873,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u30 Z3196 30)⟩,⟨⟨(R u76 Z601 76),(R (R Z5197 u84 84) u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5980,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z7031,Z2647,Z2647⟩,Z3352⟩,⟨⟨(R u79 Z752 79),(R Z5327 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1863 104),Z6340,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2840 127),Z7329,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4773 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1259,(R (R Z5566 u42 42) u106 106),Z1259,Z1259⟩,⟨Z2248,Z6742,Z2248,Z2248⟩,⟨Z3087,Z7740,Z3087,Z3087⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5095 u42 42) u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1421,Z5778,Z1421,Z1421⟩,⟨(R u49 Z2514 49),Z6897,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3247 63)⟩,⟨⟨Z618,(R Z5230 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6056,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2685,Z7078,Z2685,Z2685⟩,Z3418⟩,⟨⟨(R u79 Z794 79),(R Z5363 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1955 102),Z6474,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7413,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R (R Z5400 u42 42) u86 86) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2029,Z6596,Z2029,Z2029⟩,⟨Z2966,Z7573,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z237 65),Z4820,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1300 30),Z5659,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2339,Z6814,Z2339,Z2339⟩,⟨Z3116,Z7792,Z3116,Z3116⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5144,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1496 u94 94),(R (R Z5842 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2546 49),Z6968,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z693,(R Z5269 u84 84),Z693,Z693⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z7128,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5466 u42 42) u106 106),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2107 u42 42),Z6688,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3013,Z7630,Z3013,Z3013⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4887 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1343,Z5711,Z1343,Z1343⟩,⟨(R u102 Z2383 102),Z6844,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5176 u42 42) u106 106),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u30 Z1515 30),Z5870,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u49 Z2598 49),Z6997,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3317⟩,⟨⟨(R u15 Z735 15),(R Z5302 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1849 104),Z6280,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2781,Z7165,Z2781,Z2781⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4311 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5532,Z1181,Z1181⟩,⟨Z2217,Z6726,Z2217,Z2217⟩,⟨(R u127 Z3057 127),Z7680,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,(R Z5072 u84 84),Z349,Z349⟩,⟨Z1394,(R (R Z5761 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2475 u40 40),Z6879,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3214⟩,⟨⟨(R u76 Z606 76),(R (R Z5202 u84 84) u86 86),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6000,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2665,Z7035,Z2665,Z2665⟩,Z3372⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5333 u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,Z6416,Z1886,Z1886⟩,⟨(R u127 Z2852 127),Z7338,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3680⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4782 u84 84),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1265,(R (R Z5570 u42 42) u106 106),Z1265,Z1265⟩,⟨(R u76 Z2275 76),Z6747,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3095,Z7746,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z415 1),Z5105,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,Z5783,Z1427,Z1427⟩,⟨(R u49 Z2520 49),Z6917,(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z647 79),(R Z5237 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6084,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2695 u84 84),Z7095,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3465⟩,⟨⟨(R u82 Z910 82),(R Z5370 u86 86),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6488,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2912,Z7424,Z2912,Z2912⟩,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z5406 u86 86),Z980,Z980⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6616,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R Z2988 u42 42),Z7593,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z247,Z4849,Z247,Z247⟩,⟨(R u82 Z1316 82),Z5670,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2345,Z6819,Z2345,Z2345⟩,⟨Z3120,Z7840,Z3120,Z3120⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5151,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u30 Z1503 30),(R (R Z5846 u42 42) u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2569 113),Z6973,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z708,(R Z5275 u84 84),Z708,Z708⟩,⟨Z1826,Z6166,Z1826,Z1826⟩,⟨Z2750,Z7134,Z2750,Z2750⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1084 30),(R (R Z5492 u42 42) u106 106),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R Z2133 u106 106),Z6704,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3017 u106 106),Z7644,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4901,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1366,Z5716,Z1366,Z1366⟩,⟨(R Z2397 u106 106),Z6851,(R Z2397 u106 106),(R Z2397 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z555 79),Z5188,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u30 Z1519 30),Z5890,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2623 113),Z7004,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3322⟩,⟨⟨(R u79 Z744 79),(R Z5309 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1854,Z6288,Z1854,Z1854⟩,⟨(R u63 Z2808 63),Z7169,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4665 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5544 u42 42) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2224,Z6730,Z2224,Z2224⟩,⟨Z3068,Z7684,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5076 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1399,Z5766,Z1399,Z1399⟩,⟨(R Z2479 u40 40),Z6883,(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u76 Z610 76),(R (R Z5207 u84 84) u86 86),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u88 Z1650 88),Z6024,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2670,Z7056,Z2670,Z2670⟩,Z3380⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),Z6440,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2870,Z7360,Z2870,Z2870⟩,Z3701⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4787 u86 86),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1282 u81 81),Z5577,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u76 Z2287 76),Z6775,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3100,Z7759,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z426 1),Z5116,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1436 76),(R (R Z5817 u42 42) u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u113 Z2525 113),Z6929,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z658 79),(R Z5246 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1762 u106 106),Z6100,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2699 u84 84),Z7103,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3503⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z5376 u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6548,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2921 49),Z7432,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R (R Z5390 u42 42) u86 86) u106 106),Z940,Z940⟩,⟨Z1989,Z6566,Z1989,Z1989⟩,⟨(R u113 Z2947 113),Z7450,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4795 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1288,Z5615,Z1288,Z1288⟩,⟨Z2303,Z6784,Z2303,Z2303⟩,⟨Z3108,Z7765,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5131 u42 42) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1455 30),Z5824,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u113 Z2531 113),Z6941,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u30 Z677 30),(R Z5258 u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1789,Z6124,Z1789,Z1789⟩,⟨(R u49 Z2713 49),Z7109,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3517⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z1044,(R Z5413 u86 86),Z1044,Z1044⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6660,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2995,Z7608,Z2995,Z2995⟩⟩,⟨⟨(R Z271 u38 38),Z4864,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1324,(R (R Z5692 u42 42) u106 106),Z1324,Z1324⟩,⟨Z2358,Z6825,Z2358,Z2358⟩,⟨(R u63 Z3126 63),Z7849,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z497 76),Z5156,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u30 Z1508 30),(R (R Z5851 u42 42) u106 106),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u113 Z2575 113),Z6979,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3294 127)⟩,⟨⟨Z719,(R (R (R Z5293 u42 42) u84 84) u106 106),Z719,Z719⟩,⟨Z1834,Z6246,Z1834,Z1834⟩,⟨Z2768,Z7144,Z2768,Z2768⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R Z1153 u24 24),(R (R Z5514 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,Z6716,Z2197,Z2197⟩,⟨(R u63 Z3030 63),Z7656,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5061 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R Z5736 u42 42) u106 106),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3191⟩,⟨⟨(R u76 Z595 76),(R (R Z5194 u84 84) u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5960,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z7027,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3327⟩,⟨⟨(R u79 Z749 79),(R Z5316 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,Z6328,Z1860,Z1860⟩,⟨(R u63 Z2826 63),Z7297,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3656⟩⟩,⟨⟨⟨Z153,Z4767,Z153,Z153⟩,⟨Z1235,Z5550,Z1235,Z1235⟩,⟨Z2241,Z6738,Z2241,Z2241⟩,⟨Z3083,Z7737,Z3083,Z3083⟩⟩,⟨⟨Z390,(R Z5084 u86 86),Z390,Z390⟩,⟨Z1409,(R (R Z5772 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u49 Z2509 49),Z6891,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u76 Z615 76),(R Z5225 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6049,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2679,Z7070,Z2679,Z2679⟩,Z3412⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6460,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u88 Z2892 88),Z7392,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z962,(R (R (R Z5397 u42 42) u86 86) u106 106),Z962,Z962⟩,⟨(R u104 Z2004 104),Z6584,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),Z7481,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4814,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1294 30),Z5652,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2327,Z6808,Z2327,Z2327⟩,⟨Z3113,Z7787,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z452 65),Z5138,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R (R Z5839 u42 42) u106 106),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6961,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z689,(R Z5265 u84 84),Z689,Z689⟩,⟨Z1814,Z6148,Z1814,Z1814⟩,⟨(R u113 Z2727 113),Z7115,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,Z5421,Z1049,Z1049⟩,⟨(R u104 Z2081 104),Z6676,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3006,Z7627,Z3006,Z3006⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4884 u42 42) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u82 Z1334 82),Z5707,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6839,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5173 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u30 Z1512 30),Z5865,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u49 Z2595 49),Z6993,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5297 u42 42) u84 84) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1844 u40 40),Z6260,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2777 u38 38),Z7151,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),Z5524,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2210,Z6722,Z2210,Z2210⟩,⟨(R u127 Z3050 127),Z7673,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5069 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,Z5749,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6875,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u30 Z3197 30)⟩,⟨⟨(R u76 Z602 76),(R (R Z5198 u84 84) u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5984,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z7032,Z2652,Z2652⟩,Z3355⟩,⟨⟨(R u79 Z753 79),(R Z5328 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1868,Z6344,Z1868,Z1868⟩,⟨(R u127 Z2841 127),Z7331,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3666⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4774 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1260,(R (R Z5567 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2250,Z6744,Z2250,Z2250⟩,⟨Z3091,Z7743,Z3091,Z3091⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z5101,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u76 Z1423 76),Z5779,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2515 49),Z6898,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z622 15),(R Z5232 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2687,Z7079,Z2687,Z2687⟩,Z3420⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5365 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z6476,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2903 88),Z7419,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R (R (R Z5401 u42 42) u86 86) u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6600,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2978,Z7577,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z238 65),Z4825,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1301 30),Z5661,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2340,Z6815,Z2340,Z2340⟩,⟨Z3117,Z7794,Z3117,Z3117⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5146,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1497 u94 94),(R (R Z5843 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2547 49),Z6969,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z702,(R (R (R Z5270 u42 42) u84 84) u106 106),Z702,Z702⟩,⟨Z1820,Z6161,Z1820,Z1820⟩,⟨(R u113 Z2743 113),Z7129,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5481 u42 42) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2108 u42 42),Z6692,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3014 u106 106),Z7631,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4888 u42 42) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1355,Z5713,Z1355,Z1355⟩,⟨(R u102 Z2388 102),Z6845,(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5177 u42 42) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u30 Z1516 30),Z5871,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u49 Z2610 49),Z6998,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3318⟩,⟨⟨(R u15 Z741 15),(R Z5303 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),Z6282,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2790,Z7166,Z2790,Z2790⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4341 u42 42) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1216 88),(R (R Z5535 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2218,Z6727,Z2218,Z2218⟩,⟨(R u127 Z3061 127),Z7681,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,(R Z5073 u86 86),Z353,Z353⟩,⟨Z1395,Z5762,Z1395,Z1395⟩,⟨(R Z2476 u40 40),Z6880,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3215⟩,⟨⟨(R u76 Z607 76),(R (R Z5204 u84 84) u86 86),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1606,Z6008,Z1606,Z1606⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,Z3375⟩,⟨⟨(R u15 Z762 15),(R Z5339 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1887,Z6428,Z1887,Z1887⟩,⟨Z2855,Z7341,Z2855,Z2855⟩,Z3684⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4783 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1267,(R (R Z5571 u42 42) u106 106),Z1267,Z1267⟩,⟨(R u76 Z2277 76),Z6767,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3096,Z7747,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z420 1),Z5107,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1430 76),Z5784,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2521 49),Z6920,(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z648 79),(R Z5243 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1735 u38 38),Z6088,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2696 u84 84),Z7097,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3467⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z5371 u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6492,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2914 49),Z7426,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z5408 u86 86),Z990,Z990⟩,⟨(R u104 Z2062 104),Z6620,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2989 u42 42),Z7594,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z261,Z4857,Z261,Z261⟩,⟨Z1317,Z5671,Z1317,Z1317⟩,⟨Z2347,Z6820,Z2347,Z2347⟩,⟨Z3121,Z7843,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z486 76),Z5152,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u30 Z1504 30),(R (R Z5847 u42 42) u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2570 113),Z6974,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3274 63)⟩,⟨⟨Z710,(R Z5276 u84 84),Z710,Z710⟩,⟨Z1827,Z6168,Z1827,Z1827⟩,⟨Z2753,Z7135,Z2753,Z2753⟩,Z3575⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3860,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u30 Z1085 30),(R (R Z5493 u42 42) u106 106),(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨(R Z2134 u106 106),Z6708,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,Z7647,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4903,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1369,(R (R Z5732 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2401,Z6852,Z2401,Z2401⟩,Z3175⟩,⟨⟨(R u79 Z556 79),Z5189,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u30 Z1520 30),Z5918,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u113 Z2624 113),Z7006,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3323⟩,⟨⟨(R u79 Z745 79),(R Z5310 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1855 104),Z6290,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2811 63),Z7170,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4754,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5545,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2229,Z6732,Z2229,Z2229⟩,⟨Z3071,Z7685,Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5077 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5768 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u104 Z2491 104),Z6885,(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u76 Z611 76),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1655 u94 94),Z6028,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2671,Z7058,Z2671,Z2671⟩,Z3392⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5348 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1899 102),Z6444,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7361,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4788 u86 86),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1283 u81 81),Z5598,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u76 Z2288 76),Z6776,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3101,Z7760,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5120 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1439 76),(R (R Z5818 u42 42) u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2526 113),Z6930,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z659 79),(R Z5247 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,Z6106,Z1765,Z1765⟩,⟨Z2700,Z7104,Z2700,Z2700⟩,Z3505⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z5378 u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u102 Z1967 102),Z6552,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2932 49),Z7433,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3771,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R Z5393 u86 86),Z941,Z941⟩,⟨Z1990,Z6568,Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z7451,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4797 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1289 30),(R (R Z5633 u42 42) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2318,Z6790,Z2318,Z2318⟩,⟨Z3109,Z7766,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),Z5134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,Z5828,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6943,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u30 Z683 30),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1796,Z6132,Z1796,Z1796⟩,⟨(R u49 Z2717 49),Z7110,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1045,(R Z5414 u86 86),Z1045,Z1045⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6664,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2998,Z7611,Z2998,Z2998⟩⟩,⟨⟨(R Z272 u38 38),Z4865,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u82 Z1328 82),Z5698,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2364,Z6826,Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z7850,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z499 76),Z5166,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u30 Z1509 30),(R (R Z5852 u42 42) u106 106),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6980,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z720 u94 94),(R (R (R Z5294 u42 42) u84 84) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1838,Z6248,Z1838,Z1838⟩,⟨(R Z2774 u38 38),Z7148,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),Z5518,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2198,Z6718,Z2198,Z2198⟩,⟨(R u63 Z3037 63),Z7657,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5062 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R (R Z5737 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6862,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3194⟩,⟨⟨(R u76 Z599 76),(R (R Z5195 u84 84) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5966,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z7028,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3328⟩,⟨⟨(R u79 Z750 79),(R Z5317 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1861 104),Z6332,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2834 127),Z7305,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨Z154,(R (R Z4768 u84 84) u86 86),Z154,Z154⟩,⟨Z1236,(R (R Z5559 u42 42) u106 106),Z1236,Z1236⟩,⟨Z2242,Z6739,Z2242,Z2242⟩,⟨Z3085,Z7738,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z391 88),(R Z5086 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1412,(R (R Z5773 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u49 Z2510 49),Z6893,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z616 76),(R Z5227 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6051,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2681,Z7072,Z2681,Z2681⟩,Z3415⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5359 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6464,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7395,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R (R Z5398 u42 42) u86 86) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2007 104),Z6588,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z7486,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4816,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1295 30),Z5653,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2331,Z6810,Z2331,Z2331⟩,⟨Z3114,Z7788,Z3114,Z3114⟩⟩,⟨⟨Z459,(R (R Z5141 u42 42) u106 106),Z459,Z459⟩,⟨(R Z1494 u94 94),(R (R Z5840 u42 42) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2543 49),Z6963,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u30 Z690 30),(R Z5266 u84 84),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1815,Z6152,Z1815,Z1815⟩,⟨(R u113 Z2731 113),Z7116,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R (R Z5424 u42 42) u106 106),Z1063,Z1063⟩,⟨Z2083,Z6680,Z2083,Z2083⟩,⟨Z3009,Z7628,Z3009,Z3009⟩⟩,⟨⟨Z284,(R (R Z4885 u42 42) u106 106),Z284,Z284⟩,⟨(R Z1337 u94 94),Z5709,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u102 Z2376 102),Z6840,(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5174 u42 42) u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u30 Z1513 30),Z5868,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u49 Z2596 49),Z6995,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z727 15),(R Z5299 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z1845 104),Z6272,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2778 u38 38),Z7162,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R (R Z5525 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2212,Z6723,Z2212,Z2212⟩,⟨(R u127 Z3051 127),Z7678,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5070 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,Z5750,Z1392,Z1392⟩,⟨Z2454,Z6876,Z2454,Z2454⟩,Z3208⟩,⟨⟨(R u76 Z604 76),(R (R Z5200 u84 84) u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2656,Z7033,Z2656,Z2656⟩,Z3357⟩,⟨⟨(R u79 Z757 79),(R Z5329 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z6348,Z1871,Z1871⟩,⟨(R u127 Z2847 127),Z7333,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨Z164,(R (R (R Z4777 u42 42) u84 84) u106 106),Z164,Z164⟩,⟨Z1262,(R (R Z5568 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2259,Z6745,Z2259,Z2259⟩,⟨Z3092,Z7744,Z3092,Z3092⟩⟩,⟨⟨Z406,Z5103,Z406,Z406⟩,⟨Z1424,Z5780,Z1424,Z1424⟩,⟨(R u49 Z2518 49),Z6899,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),(R Z5234 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨Z2690,Z7080,Z2690,Z2690⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5366 u42 42) u86 86) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1959 102),Z6480,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7421,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z978,(R (R (R Z5402 u42 42) u86 86) u106 106),Z978,Z978⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6608,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z2986 u42 42),Z7589,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z239 65),Z4827,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1304,Z5662,Z1304,Z1304⟩,⟨Z2341,Z6816,Z2341,Z2341⟩,⟨Z3118,Z7795,Z3118,Z3118⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5147,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R u30 Z1501 30),(R (R Z5844 u42 42) u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u49 Z2549 49),Z6970,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z704,(R Z5273 u84 84),Z704,Z704⟩,⟨Z1821,Z6163,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z7131,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3849,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5490 u42 42) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2130 u106 106),Z6696,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3015 u106 106),Z7632,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z300,Z4899,Z300,Z300⟩,⟨Z1363,Z5714,Z1363,Z1363⟩,⟨(R u102 Z2389 102),Z6846,(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z550 79),Z5181,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u30 Z1517 30),Z5872,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2621 113),Z6999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3320⟩,⟨⟨(R u79 Z742 79),(R Z5307 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1852,Z6284,Z1852,Z1852⟩,⟨(R u102 Z2793 102),Z7167,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4343 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),Z5541,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2219,Z6728,Z2219,Z2219⟩,⟨(R u127 Z3062 127),Z7682,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z5074 u86 86),Z354,Z354⟩,⟨Z1396,Z5763,Z1396,Z1396⟩,⟨Z2477,Z6881,Z2477,Z2477⟩,Z3224⟩,⟨⟨(R u76 Z608 76),(R (R Z5205 u84 84) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1631 u24 24),Z6016,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2667,Z7053,Z2667,Z2667⟩,Z3376⟩,⟨⟨(R u15 Z766 15),(R Z5341 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),Z6432,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2859,Z7353,Z2859,Z2859⟩,Z3686⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4785 u86 86),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1268,Z5573,Z1268,Z1268⟩,⟨(R u76 Z2278 76),Z6769,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3097,Z7756,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5108 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1432 76),Z5785,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2522 49),Z6922,(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z656 79),(R Z5244 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1736 u42 42),Z6092,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2697 u84 84),Z7099,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3498⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R Z5372 u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6536,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2917 49),Z7429,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z5410 u86 86),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z2063 104),Z6624,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2990 u42 42),Z7595,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z268,Z4858,Z268,Z268⟩,⟨Z1318,(R (R Z5688 u42 42) u106 106),Z1318,Z1318⟩,⟨Z2348,Z6821,Z2348,Z2348⟩,⟨Z3122,Z7846,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z488 76),Z5153,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u30 Z1505 30),(R (R Z5848 u42 42) u106 106),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6976,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3291 127)⟩,⟨⟨Z712,(R (R (R Z5285 u42 42) u84 84) u106 106),Z712,Z712⟩,⟨Z1828,Z6234,Z1828,Z1828⟩,⟨Z2757,Z7136,Z2757,Z2757⟩,Z3581⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3861,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1086,Z5510,Z1086,Z1086⟩,⟨Z2135,Z6712,Z2135,Z2135⟩,⟨(R u63 Z3019 63),Z7649,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5057 u84 84) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1370,(R (R Z5733 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6853,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3177⟩,⟨⟨(R u79 Z557 79),Z5190,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u30 Z1521 30),Z5930,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u113 Z2632 113),Z7015,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3324⟩,⟨⟨(R u79 Z746 79),(R Z5311 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1856 104),Z6292,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2814 63),Z7171,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4757,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5546,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2237,Z6733,Z2237,Z2237⟩,⟨Z3073,Z7686,Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5078 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1403,(R (R Z5769 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u104 Z2497 104),Z6886,(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u76 Z612 76),(R Z5222 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6032,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2672,Z7066,Z2672,Z2672⟩,Z3395⟩,⟨⟨(R u79 Z786 79),(R Z5350 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),Z6446,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7367,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3704⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4789 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1285 u81 81),(R (R Z5601 u42 42) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2289 u106 106),Z6777,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3105,Z7761,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),Z5125,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1442 u84 84),(R (R Z5819 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),Z6931,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z660 79),(R Z5248 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,Z6108,Z1770,Z1770⟩,⟨(R u49 Z2706 49),Z7105,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3506⟩,⟨⟨Z917,(R Z5379 u86 86),Z917,Z917⟩,⟨(R u102 Z1969 102),Z6556,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2940 113),Z7444,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26946 ok26946)
