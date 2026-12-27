import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s38902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658067521) (lf 1044957723190165586) (lf 57349)) (node (lf 1319055) (lf 136352529055784) (lf 9002812842170206535722) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 819750793317302312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258181) (lf 860288693293219852) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033517067) (lf 3162411) (lf 7453331357280361742344) (lf 5033517067)) (node (lf 7046766601) (lf 1080981571400237142) (lf 8560262128882793775160) (lf 7046766601)) (node (lf 62127843434513) (lf 8855392014166615818286) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 1062972117538930708) (lf 16980517101) (lf 16980517101))) (node (node (lf 5570207763) (lf 3490133) (lf 7305793435686459179020) (lf 5570207763)) (node (lf 12685041813) (lf 8855391997673941401616) (lf 9002956974950468698186) (lf 12685041813)) (node (lf 134704470319253) (lf 9150666030031676768320) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867109) (lf 1004418177570586674) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 84122774184073) (lf 3383707) (lf 7305793440084505690132) (lf 84122774184073)) (node (lf 7010609527555859234970) (lf 8265096191712208519192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1794139) (lf 122604673818632) (lf 1794139) (lf 1794139)) (node (lf 9445854496202495295672) (lf 1004417079266902084) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597587) (lf 17248821441) (lf 1062977062656868447) (lf 1597587)) (node (lf 4362346525) (lf 981891933365026870) (lf 7969840214434912895026) (lf 4362346525)) (node (lf 15772278987) (lf 864793387331960872) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1004417075508805644) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731940491) (lf 3424567) (lf 8707800026287440527368) (lf 9731940491)) (node (lf 12684976269) (lf 684626310882066448) (lf 7748542341442337062972) (lf 12684976269)) (node (lf 132506252353681) (lf 117659958689846) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040943823) (lf 1004413778718703654) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 3408225) (lf 9002956940865608237068) (lf 15944596496389)) (node (lf 1499191) (lf 8264843990133075312664) (lf 8707908156658962727000) (lf 1499191)) (node (lf 65426915254343) (lf 119861129461846) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 1004411580903374904) (lf 2023543) (lf 2023543))) (node (node (lf 7969822186296669536392) (lf 954870333050617872) (lf 8560199058696801173524) (lf 7969822186296669536392)) (node (lf 16980091067) (lf 819740897712603164) (lf 16980091067) (lf 16980091067)) (node (lf 14698586269) (lf 1004379691844468744) (lf 14698586269) (lf 14698586269)) (node (lf 68727732084845) (lf 909835989198389318) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4765048839) (lf 3326217) (lf 8707493781512778776584) (lf 4765048839)) (node (lf 15100813457) (lf 13087801408) (lf 8560226096787239862322) (lf 15100813457)) (node (lf 15906513093) (lf 15033172008) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803303) (lf 860278798225293332) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956875) (lf 3178821) (lf 7969660049559096819724) (lf 9731956875)) (node (lf 1071961176664260750) (lf 864770297587630096) (lf 9003056046445689634876) (lf 1071961176664260750)) (node (lf 118211795902611) (lf 8855301948771138011194) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192107241) (lf 860290894329774122) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954848893111279762) (lf 3309929) (lf 6936741465019331723284) (lf 954848893111279762)) (node (lf 1515577) (lf 8855220865286147522584) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 8855392031758801862734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393833) (lf 1099000916973879352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 9003056024455457079316) (lf 12550627467)) (node (lf 1564847) (lf 7084369465202851627036) (lf 1564847) (lf 1564847)) (node (lf 1827035) (lf 1004406080123928584) (lf 1827035) (lf 1827035)) (node (lf 16980549821) (lf 1099000917913403462) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 9740061023700435124228) (lf 3522841) (lf 8707628889501600137224) (lf 9740061023700435124228)) (node (lf 100617059360903) (lf 963883583041880142) (lf 9002857885863061717048) (lf 100617059360903)) (node (lf 43435743043599) (lf 8855274920576303972398) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3342667) (lf 7231952416195958210572) (lf 5435957261)) (node (lf 1369155863667081232) (lf 8855274904083629555728) (lf 8707809066472044118084) (lf 1369155863667081232)) (node (lf 46734814781461) (lf 119859653066816) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 1062954526829281322) (lf 7986896979) (lf 7986896979))) (node (node (lf 14429905047) (lf 3252619) (lf 9002812830075578630164) (lf 14429905047)) (node (lf 136901614297241) (lf 9150449835259330035736) (lf 136901614297241) (lf 136901614297241)) (node (lf 12691900407449987498008) (lf 8855446078252865290324) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 136905775325369) (lf 1044957721713770556) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 88521223348365) (lf 1008913529384468508) (lf 9002857875967457067046) (lf 88521223348365)) (node (lf 1663171) (lf 9298023790048298139676) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 1044940126038065160) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 945870277333106768) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 548869) (lf 8657969249) (lf 1099000918718709842) (lf 548869)) (node (lf 1269903) (lf 954870335063883822) (lf 8560172049193664806954) (lf 1269903)) (node (lf 963883583311200390) (lf 954858784151683112) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 1004406080392364044) (lf 1892455) (lf 1892455))) (node (node (lf 11476885643) (lf 3309867) (lf 8560136001704948105224) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 1080983770423492698) (lf 9003056044246666379320) (lf 10994736881380318601250)) (node (lf 1513271052884099088) (lf 8855446057362144362542) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1957999) (lf 1004396186532397094) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3490135) (lf 8560172032700990390284) (lf 10134659219)) (node (lf 16443138197) (lf 8265123208911926280208) (lf 9003074068540780544074) (lf 16443138197)) (node (lf 134704738771141) (lf 117661569302606) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724936103172250681428) (lf 1044940128856637490) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 119309428007063) (lf 3539327) (lf 7969876226739257507860) (lf 119309428007063)) (node (lf 9224227823600260169882) (lf 8043744270026546003992) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844703002650) (lf 122608163479612) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255135803) (lf 972885278027612228) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 1099005867393450088) (lf 4630585349)) (node (lf 6509830169) (lf 1135014320695902262) (lf 7305793456577180106802) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 1116994970222805032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 972882532268441612) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537279629) (lf 3359035) (lf 8560262102494514708488) (lf 10537279629)) (node (lf 1941693) (lf 7895891089861657165840) (lf 7748569363040101335100) (lf 1941693)) (node (lf 63228026200147) (lf 136351656640566) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040714415) (lf 972868785353195558) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 8707908114877520871436) (lf 83418980732527781374738436)) (node (lf 31339772698647) (lf 819738698689347608) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 123159932829786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1004417078461595704) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 1116999919636250640) (lf 7969930269934786052116) (lf 1946378251)) (node (lf 16980123837) (lf 954848888546983964) (lf 16980123837) (lf 16980123837)) (node (lf 2072801) (lf 860278797419986952) (lf 2072801) (lf 2072801)) (node (lf 70926889492541) (lf 936857580520210502) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 6936642379230459625480) (lf 13355786375)) (node (lf 417827) (lf 14228676692) (lf 8707809056576439468082) (lf 417827)) (node (lf 15906513037) (lf 1008922871206674472) (lf 15906513037) (lf 15906513037)) (node (lf 16644907238) (lf 1004396185324437524) (lf 16644907238) (lf 16644907238))) (node (node (lf 11745222795) (lf 3293509) (lf 6789149493632830849036) (lf 11745222795)) (node (lf 3154452497) (lf 1080943082922639376) (lf 8707755023276515573828) (lf 3154452497)) (node (lf 120410953375891) (lf 123157785346106) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303419314385) (lf 891817740988891178) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 3244397) (lf 8560054943508725055508) (lf 3691192343)) (node (lf 31339772715033) (lf 8043600154838469885976) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106603545) (lf 8265123242996786741326) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077753) (lf 1004411581171810364) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1116999920173121560) (lf 8707664934791293583398) (lf 1286173)) (node (lf 869299194305118368) (lf 7084387479601361141788) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 12987084341976450662480) (lf 891817738707189768) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1056887) (lf 1004418179181199434) (lf 1056887) (lf 1056887)))) (node (node (node (lf 83572548509830) (lf 3490077) (lf 8560090965708674318344) (lf 83572548509830)) (node (lf 126456052433063) (lf 1080977173353726030) (lf 7674737348549831868472) (lf 126456052433063)) (node (lf 114912858300615) (lf 7896071250339426730030) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 909808494965243924) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3178833) (lf 7748461250260765179916) (lf 114908697043081)) (node (lf 11289920815357025861650) (lf 9150449830861283524624) (lf 9002983993249698086980) (lf 11289920815357025861650)) (node (lf 64327403610133) (lf 138551351017536) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896691) (lf 1098971775352168490) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301653) (lf 3449251) (lf 7969822183543728963604) (lf 31337759301653)) (node (lf 136902151184537) (lf 117657945423896) (lf 136902151184537) (lf 136902151184537)) (node (lf 136904298930391) (lf 8265123247394833252438) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905641238745) (lf 1062972120223285308) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12684861581) (lf 107214597963816) (lf 8707745999584586399782) (lf 12684861581)) (node (lf 1459212463387459588) (lf 123155772080156) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 876611) (lf 1062924286098661384) (lf 876611) (lf 876611)) (node (lf 2056383) (lf 1044949475577888848) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 17249050865) (lf 1062968272133914712) (lf 155659)) (node (lf 1564823) (lf 1080971124630487086) (lf 9002956957358282653738) (lf 1564823)) (node (lf 1663051) (lf 837769590141796392) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 891817738975625228) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3244337) (lf 7453367386077380771848) (lf 1155085)) (node (lf 11745452171) (lf 1080987068958376032) (lf 7748515319844572790844) (lf 11745452171)) (node (lf 16174948559) (lf 9297996782744185028662) (lf 16174948559) (lf 16174948559)) (node (lf 7449960495) (lf 1004403883113906214) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 3277145) (lf 9002920912068589207564) (lf 12013723795)) (node (lf 1515669) (lf 9150666003643397701648) (lf 8707836094666878156880) (lf 1515669)) (node (lf 14295802005) (lf 136353267253326) (lf 14295802005) (lf 14295802005)) (node (lf 136905641320661) (lf 1098983324385181746) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 119307280490633) (lf 119859854393379) (lf 7453376399873705295892) (lf 119307280490633)) (node (lf 68723570860061) (lf 8265123213309972791320) (lf 68723570860061) (lf 68723570860061)) (node (lf 16846119123) (lf 122609640030271) (lf 16846119123) (lf 16846119123)) (node (lf 16980598971) (lf 1044942872669577284) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3293443) (lf 5460866824533992112136) (lf 1105927)) (node (lf 10805813401) (lf 954870335869190202) (lf 8560172053591711318066) (lf 10805813401)) (node (lf 14027415693) (lf 954868679756480552) (lf 14027415693) (lf 14027415693)) (node (lf 66527500754985) (lf 1044912086343999500) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1171471) (lf 3522875) (lf 9003056017858387312648) (lf 1171471)) (node (lf 3154468903) (lf 9297843639466133225488) (lf 9002947960054632546364) (lf 3154468903)) (node (lf 63228026183699) (lf 8265105215404137693238) (lf 63228026183699) (lf 63228026183699)) (node (lf 62129856946257) (lf 1062954526560845862) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10182981046451145187332) (lf 3228003) (lf 6936723450620822208532) (lf 10182981046451145187332)) (node (lf 101717107957927) (lf 927825091356852248) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 131956428636256) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130743) (lf 972882535221231672) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644171) (lf 878297595049787416) (lf 7969939277134040809492) (lf 3959644171)) (node (lf 1564735) (lf 1134992876326158364) (lf 1564735) (lf 1564735)) (node (lf 2072733) (lf 1004396184519131144) (lf 2072733) (lf 2072733)) (node (lf 14020102025499227553852) (lf 1004421477447696454) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 8707529810309797806088) (lf 13355901063)) (node (lf 56628540153895) (lf 14631329882) (lf 8707908135768241799218) (lf 56628540153895)) (node (lf 1941645) (lf 1080981565829988392) (lf 1941645) (lf 1941645)) (node (lf 8255283307) (lf 828743701672427540) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892968591) (lf 3227975) (lf 7231925394598193938444) (lf 13892968591)) (node (lf 7583686673) (lf 95667175669776) (lf 8707773037675025088580) (lf 7583686673)) (node (lf 8929188018558074372242) (lf 8043744288718243676218) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837136) (lf 936853737262678058) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268893331) (lf 3285391) (lf 7231925398996240449556) (lf 10268893331)) (node (lf 66524816023593) (lf 7084387477402337886232) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 9298167932724164952142) (lf 66526963769429) (lf 66526963769429)) (node (lf 66527500640313) (lf 936852082962071612) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477269) (lf 107212853018652) (lf 7453313359374526644262) (lf 33537319477269)) (node (lf 1153027620231119008) (lf 8855274910680699322396) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 106390194929471083827036192) (lf 909801897895477256) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007711) (lf 1044946177043005514) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10201727113) (lf 3440927) (lf 7231952413996934955016) (lf 10201727113)) (node (lf 3825541159) (lf 981901280086278228) (lf 9002920936257845018680) (lf 3825541159)) (node (lf 8781650092566125297862) (lf 113261375242286) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 945837291984273428) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 936828446616682632) (lf 3293521) (lf 9002839847275296391180) (lf 936828446616682632)) (node (lf 12550824083) (lf 117657408552976) (lf 9002920943954426413126) (lf 12550824083)) (node (lf 119311307530437) (lf 8855392024062220468288) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 882810542271004722) (lf 16577880275) (lf 16577880275))) (node (node (lf 48932092846101) (lf 3219847) (lf 7305757411287486660628) (lf 48932092846101)) (node (lf 67624059232307) (lf 136349643374616) (lf 67624059232307) (lf 67624059232307)) (node (lf 136903762026649) (lf 9150593984532266614870) (lf 136903762026649) (lf 136903762026649)) (node (lf 141303956185273) (lf 891820484734795844) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221207) (lf 107215269134376) (lf 7969930279830390702118) (lf 221207)) (node (lf 14228693186) (lf 8043708243428550230044) (lf 14228693186) (lf 14228693186)) (node (lf 1990887) (lf 1099000913752653832) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1062963868517261392) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204359) (lf 17249018081) (lf 1098997069152944216) (lf 1204359)) (node (lf 8191210140627507527822) (lf 13087719478) (lf 7969822200036403380274) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 1008906378532012072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040927463) (lf 909804096918732812) (lf 16040927463) (lf 16040927463))) (node (node (lf 1206980094371930122) (lf 3277107) (lf 9002893888271801679880) (lf 1206980094371930122)) (node (lf 1053944579064422538) (lf 1117024662070427760) (lf 9002893916859104002108) (lf 1053944579064422538)) (node (lf 132505178595473) (lf 8265006136212335362102) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 882796792805621798) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161436819) (lf 3490139) (lf 8707800028486463782924) (lf 14161436819)) (node (lf 2007229) (lf 6862891440528599253016) (lf 9003074071839315427408) (lf 2007229)) (node (lf 1761367) (lf 123159530176596) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 882810542673657912) (lf 16980582645) (lf 16980582645))) (node (node (lf 119309428007049) (lf 878301992559493136) (lf 9002902902068126203924) (lf 119309428007049)) (node (lf 12953559227) (lf 9298167903037351002136) (lf 12953559227) (lf 12953559227)) (node (lf 16846119067) (lf 127558314950719) (lf 16846119067) (lf 16846119067)) (node (lf 16846250171) (lf 1062972120760156228) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764803079) (lf 3211529) (lf 7231754255613330292744) (lf 4764803079)) (node (lf 10805780625) (lf 1080971125435793466) (lf 9002902918560800620594) (lf 10805780625)) (node (lf 1941707) (lf 1135012667535654952) (lf 1941707) (lf 1941707)) (node (lf 13282160193960349040680) (lf 1062972117002059788) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3154239499) (lf 3408193) (lf 7231790286609372577804) (lf 3154239499)) (node (lf 96218744414351) (lf 85771570872336) (lf 8560262131081817030716) (lf 96218744414351)) (node (lf 102158438020455122562727954) (lf 105565599039546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584194665) (lf 1098969576328912934) (lf 7584194665) (lf 7584194665))) (node (node (lf 10537312403) (lf 3178857) (lf 7969741118750436147220) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1134990677302902808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061571270) (lf 138554572243056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 1062954527768805432) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 10200834072) (lf 8560262109091584475156) (lf 12550643867)) (node (lf 516143) (lf 8043564128240474112028) (lf 516143) (lf 516143)) (node (lf 778331) (lf 828737104602660872) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 1062958370959122502) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 13745036271623) (lf 3326229) (lf 7231871349203642138632) (lf 13745036271623)) (node (lf 56628540137479) (lf 16107724912) (lf 7674692312553558081592) (lf 56628540137479)) (node (lf 61028331806795) (lf 1135039055815114792) (lf 61028331806795) (lf 61028331806795)) (node (lf 7181262891) (lf 846758100181942292) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973577) (lf 3195211) (lf 8560090967907697573900) (lf 1140973577)) (node (lf 7583834129) (lf 7084369458605781860368) (lf 8707800059272789360708) (lf 7583834129)) (node (lf 48933972369477) (lf 9298239979323086733370) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986913395) (lf 972882534281707562) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282159251) (lf 3228021) (lf 7748434233061047418900) (lf 12282159251)) (node (lf 12953526455) (lf 7896071238244798824472) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987498068) (lf 9150548947436481200212) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955257345633878072) (lf 1004418178241675324) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478020867438799962132) (lf 927848736091652124) (lf 8707691956389057855526) (lf 10478020867438799962132)) (node (lf 614467) (lf 7822284264148849655836) (lf 614467) (lf 614467)) (node (lf 843877) (lf 1004418174752014344) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 1062972121162809418) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2885787659) (lf 3162407) (lf 8560117987306438590472) (lf 2885787659)) (node (lf 57728185999399) (lf 1117009268907638868) (lf 8707800052675719594040) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 131953073193006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 1044940126843371540) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 3227987) (lf 7969840193544191967244) (lf 1204243)) (node (lf 1515699) (lf 136349106503696) (lf 9002956972751445442630) (lf 1515699)) (node (lf 16443416787) (lf 9150548936441364922432) (lf 16443416787) (lf 16443416787)) (node (lf 16309182643) (lf 1004413779524010034) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210772) (lf 3441021) (lf 7969840197942238478356) (lf 84628054252200188107210772)) (node (lf 94905178124558541550600218) (lf 8855364980474223640600) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9150593986187843240088) (lf 9298167939321234718810) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445854497302812360888) (lf 1004413780731969604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 778263) (lf 117660831105064) (lf 8707836071577133973542) (lf 778263)) (node (lf 12027736550504854511682) (lf 8855419025868775440412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1990851) (lf 860278797688422412) (lf 1990851) (lf 1990851)) (node (lf 2105473) (lf 1099000918584492112) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 90117) (lf 8658034801) (lf 1062964968028889170) (lf 90117)) (node (lf 1564833) (lf 878301994572759086) (lf 7969822195638356869162) (lf 1564833)) (node (lf 127008023109831) (lf 837765192095219752) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 1004403881369075724) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 3195179) (lf 7674692286165279014920) (lf 9597722763)) (node (lf 57728185999369) (lf 1117010368419266646) (lf 8707836081472738623544) (lf 57728185999369)) (node (lf 62128917192721) (lf 8265105211006091182126) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980517101) (lf 1098959680724262932) (lf 16980517101) (lf 16980517101))) (node (node (lf 3422740499) (lf 3359063) (lf 7453367388276404027404) (lf 3422740499)) (node (lf 16443220147) (lf 8265105194513416765456) (lf 8560262138778398425162) (lf 16443220147)) (node (lf 14564368581) (lf 9298239982621621616704) (lf 14564368581) (lf 14564368581)) (node (lf 68727597867093) (lf 972882534818578482) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119307280507029) (lf 3408255) (lf 7453367392674450538516) (lf 119307280507029)) (node (lf 9224227824150620029098) (lf 8855392002071987912728) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 67626072694859) (lf 122605479125012) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 945863686705791044) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 106662426919046) (lf 9482761497348356702400) (lf 1062977070374420584) (lf 106662426919046)) (node (lf 6509830173) (lf 1008913531129298998) (lf 8560136024794692288562) (lf 6509830173)) (node (lf 15772377291) (lf 12482723880) (lf 15772377291) (lf 15772377291)) (node (lf 16040911015) (lf 945860934504169484) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940491) (lf 3506487) (lf 9002947931467330224136) (lf 9731940491)) (node (lf 15906349227) (lf 6420151563962208682000) (lf 7969903270327254335548) (lf 15906349227)) (node (lf 1080987069898670224) (lf 119858981978166) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 936839988334166054) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190542357) (lf 3440993) (lf 8560262104693537964044) (lf 46731190542357)) (node (lf 31339772796967) (lf 8855139800492854706200) (lf 9003056061838852423768) (lf 31339772796967)) (node (lf 48934106488855) (lf 123159664394326) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 909828286174543928) (lf 8121147479) (lf 8121147479))) (node (node (lf 7969822190145161576584) (lf 963877532305375248) (lf 8707773011286746021908) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 837755296490520604) (lf 12685107357) (lf 12685107357)) (node (lf 2072795) (lf 860268901815189512) (lf 2072795) (lf 2072795)) (node (lf 68727732084797) (lf 909835982755938374) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 9002641686692668473352) (lf 9597689991)) (node (lf 15101075617) (lf 1116999922857476160) (lf 8707800049377184710706) (lf 15101075617)) (node (lf 14027366541) (lf 16107044904) (lf 14027366541) (lf 14027366541)) (node (lf 136355549880550) (lf 747678908379611156) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 9731956871) (lf 3195205) (lf 8559955859918876213260) (lf 9731956871)) (node (lf 1071961176664227982) (lf 9664004112) (lf 9003074060844199149628) (lf 1071961176664227982)) (node (lf 133605361361107) (lf 9150449853951027707962) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107217) (lf 1004406082405629994) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1237015) (lf 3342697) (lf 7231889370199221420052) (lf 1237015)) (node (lf 35737953558569) (lf 6863008534118911098904) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 9150539936938691559502) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 882810542942093372) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14698111115) (lf 981891931351760920) (lf 9003074038853966594068) (lf 14698111115)) (node (lf 1581121) (lf 100066027552796) (lf 1581121) (lf 1581121)) (node (lf 1827031) (lf 882810539452432392) (lf 1827031) (lf 1827031)) (node (lf 16980484285) (lf 936859779543466058) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9740061028098481635332) (lf 3375389) (lf 6936777487219280986120) (lf 9740061028098481635332)) (node (lf 127005875364007) (lf 981897981551394894) (lf 7748515317645549535288) (lf 127005875364007)) (node (lf 61028197523471) (lf 9297996778346138517550) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943787) (lf 1004410478975811604) (lf 16040943787) (lf 16040943787))) (node (node (lf 2214731785) (lf 3359055) (lf 7305739392490930634764) (lf 2214731785)) (node (lf 1466419) (lf 105562780467216) (lf 9002956971651933814852) (lf 1466419)) (node (lf 64327135158293) (lf 123158187999296) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332435) (lf 1062942977796333610) (lf 8255332435) (lf 8255332435))) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 7231952420594004721684) (lf 7896026202252887867526)) (node (lf 12953526425) (lf 9298023787849274884120) (lf 12953526425) (lf 12953526425)) (node (lf 123709622509781) (lf 9150593983432754987092) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956283625) (lf 1062952873400721468) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805813397) (lf 1080971123422527516) (lf 7453367402570055188518) (lf 10805813397)) (node (lf 1728707) (lf 116558702215196) (lf 1728707) (lf 1728707)) (node (lf 942183) (lf 1044909887320743944) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 1004418179583852624) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 90119) (lf 8657969217) (lf 1044953873624399960) (lf 90119)) (node (lf 1564827) (lf 963877534318641198) (lf 8707746001783609655338) (lf 1564827)) (node (lf 1035941177349128326) (lf 1008901980485435432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449944167) (lf 882810539720867852) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624369291) (lf 3326251) (lf 8707709954294892953608) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 1117012567442522202) (lf 7305793462074738245692) (lf 10994736874783047434250)) (node (lf 12396716473473078771728) (lf 9150666020136072118318) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 860285396503117862) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 3178841) (lf 8707745985290935238668) (lf 10403094675)) (node (lf 1548473) (lf 8855419019271705673744) (lf 7969939310119389642832) (lf 1548473)) (node (lf 119311307415701) (lf 119860592590926) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724918087124272316500) (lf 1044957721042681906) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88520954912905) (lf 107212852977692) (lf 8560172037099036901396) (lf 88520954912905)) (node (lf 1548349) (lf 8265105198911463276568) (lf 1548349) (lf 1548349)) (node (lf 12765696389844702937114) (lf 122608700391487) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599027) (lf 1004421477313478724) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 1099008064269221996) (lf 1409392645)) (node (lf 4362346513) (lf 12482797626) (lf 7453367409167124955186) (lf 4362346513)) (node (lf 14027415749) (lf 1135009369000722472) (lf 14027415749) (lf 14027415749)) (node (lf 9076870068535266164902) (lf 972854491702034444) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537279629) (lf 3391803) (lf 8707836055084459556872) (lf 10537279629)) (node (lf 1941645) (lf 8264825971336519286800) (lf 7969930291925018607676) (lf 1941645)) (node (lf 50033483997203) (lf 138550679928886) (lf 50033483997203) (lf 50033483997203)) (node (lf 8855513644349823500462) (lf 1004421475300212774) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046451145187346) (lf 3539297) (lf 9003056020057410568204) (lf 10182981046451145187346)) (node (lf 30239992635415) (lf 837753097467265048) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 131956025983066) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 945860937456959544) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 1135014318145765392) (lf 8560226080294565445652) (lf 3959660571)) (node (lf 16980123837) (lf 1008892084880736284) (lf 16980123837) (lf 16980123837)) (node (lf 1843357) (lf 747672311309844488) (lf 1843357) (lf 1843357)) (node (lf 68727329366077) (lf 1004417079401119814) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3293453) (lf 7231790284410349322248) (lf 11208351879)) (node (lf 1368103) (lf 14362001443) (lf 9002956961756329164850) (lf 1368103)) (node (lf 1941701) (lf 1080980466318344232) (lf 1941701) (lf 1941701)) (node (lf 16644964585) (lf 801722103908155412) (lf 16644964585) (lf 16644964585))) (node (node (lf 13892706443) (lf 3342661) (lf 7231871351402665394188) (lf 13892706443)) (node (lf 7583686697) (lf 1116971880478474256) (lf 9002902928456405270596) (lf 7583686697)) (node (lf 133605092909203) (lf 131953878499386) (lf 133605092909203) (lf 133605092909203)) (node (lf 9445818464107210014928) (lf 1004411579963850794) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5838675991) (lf 3260781) (lf 8707628896098669903892) (lf 5838675991)) (node (lf 66524279136297) (lf 8855256894083166552088) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 9150566958536455831630) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 909832140706365500) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15944730714125) (lf 1134990677302861848) (lf 9002812839971183280166) (lf 15944730714125)) (node (lf 1153027620231151800) (lf 102265050841116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738332016672) (lf 891787499385962504) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1056879) (lf 972888583004946506) (lf 1056879) (lf 1056879)))) (node (node (node (lf 83572548509830) (lf 3522845) (lf 8707664918298619166728) (lf 83572548509830)) (node (lf 126455515504774) (lf 1117005970372755534) (lf 7969885253729721565240) (lf 126455515504774)) (node (lf 131405532717255) (lf 8265006131814288850990) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 1004413777510744084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114909770817673) (lf 3211601) (lf 7969822179145682452492) (lf 114909770817673)) (node (lf 12550856883) (lf 9298023783451228373008) (lf 8707908145663846449220) (lf 12550856883)) (node (lf 64327135043605) (lf 8043708263219759530048) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1099000916034355242) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143619751945) (lf 3506553) (lf 8560117993903508357140) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 119856968712216) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 123709622509721) (lf 9150566962934502342742) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905641238713) (lf 1098983325056270396) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6936696433977169445004) (lf 107214866432040) (lf 9002893904764476096550) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 131951865233436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 876579) (lf 1062972116733624328) (lf 876579) (lf 876579)) (node (lf 2023663) (lf 1044949469739343952) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 286731) (lf 17249050849) (lf 1062968266563772504) (lf 286731)) (node (lf 1826967) (lf 1116999921649516590) (lf 8707908131370195288106) (lf 1826967)) (node (lf 50033081278475) (lf 864791188308672552) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927719) (lf 891789698409218060) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 3326257) (lf 7674728314962298044424) (lf 15944059559947)) (node (lf 15772016811) (lf 1117015865977405536) (lf 7969876248729490063420) (lf 15772016811)) (node (lf 14027448465) (lf 105565330604086) (lf 14027448465) (lf 14027448465)) (node (lf 7449927759) (lf 860290894061338662) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161207443) (lf 3359067) (lf 7748569336651822268428) (lf 14161207443)) (node (lf 2007225) (lf 9298239956233342550032) (lf 9002983999846767853648) (lf 2007225)) (node (lf 16443416725) (lf 138552290541646) (lf 16443416725) (lf 16443416725)) (node (lf 16712114419) (lf 1099000916571226162) (lf 16712114419) (lf 16712114419))) (node (node (lf 119309428007061) (lf 136352529055779) (lf 7674737328758622568468) (lf 119309428007061)) (node (lf 68723839311901) (lf 9150566928849641881624) (lf 68723839311901) (lf 68723839311901)) (node (lf 14698569883) (lf 115461539487826) (lf 14698569883) (lf 14698569883)) (node (lf 16846315739) (lf 1044957722250641476) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 6567671468958578475016) (lf 1006706695)) (node (lf 10805813393) (lf 963877535123947578) (lf 8707746006181656166450) (lf 10805813393)) (node (lf 1663173) (lf 1008911876090232872) (lf 1663173) (lf 1663173)) (node (lf 66528037642281) (lf 1044957718492545036) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973575) (lf 3244349) (lf 9003074032256896827400) (lf 1140973575)) (node (lf 3154468879) (lf 702640709391581200) (lf 7969939299124273365052) (lf 3154468879)) (node (lf 102158438020456222141603906) (lf 9298122883533751631926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211049) (lf 1062940778773078054) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 3260771) (lf 7231871355800711905300) (lf 86321931657363)) (node (lf 100617327796375) (lf 1008889885857480728) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 136354475212896) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1004421476508172344) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 878301993096364056) (lf 8560235087493820203028) (lf 6107389979)) (node (lf 532543) (lf 6862972507520915324956) (lf 532543) (lf 532543)) (node (lf 1135030266031145116) (lf 860285394489851912) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 14020088513050675347516) (lf 1044943978019749958) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 9002677715489687502856) (lf 13356032135)) (node (lf 30239724199943) (lf 15033983072) (lf 9003056040948131495986) (lf 30239724199943)) (node (lf 1062963874826322060) (lf 1080987063388209192) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742795) (lf 1004403881905946644) (lf 7315742795) (lf 7315742795))) (node (node (lf 1187857) (lf 3293511) (lf 7453286323483111211020) (lf 1187857)) (node (lf 4362412049) (lf 7822203192758487072784) (lf 9002920942854914785348) (lf 4362412049)) (node (lf 8929206032956583854226) (lf 8265105217603160948794) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804368) (lf 936842187357421610) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268893319) (lf 3457393) (lf 7305712375291212873748) (lf 10268893319)) (node (lf 66524816023577) (lf 7896044216647034552344) (lf 66524816023577) (lf 66524816023577)) (node (lf 53332287332377) (lf 9298239990318203011150) (lf 53332287332377) (lf 53332287332377)) (node (lf 113643749955258445950943320) (lf 1004417078730031164) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 33537319477261) (lf 878301993364799516) (lf 7674674288259443916838) (lf 33537319477261)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 15101272273) (lf 936853734980976648) (lf 15101272273) (lf 15101272273)) (node (lf 974959) (lf 1044957722653294666) (lf 974959) (lf 974959)))) (node (node (node (lf 1138699) (lf 3473695) (lf 7453313342881852227592) (lf 1138699)) (node (lf 2751782921) (lf 1008922877850550356) (lf 7748569360841078079544) (lf 2751782921)) (node (lf 8191291231262545068174) (lf 116559910174766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441600868458) (lf 1004418175557320724) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 936836693155233932) (lf 3342673) (lf 7231970430594467725324) (lf 936836693155233932)) (node (lf 16308986035) (lf 119856431841296) (lf 7969930297422576746566) (lf 16308986035)) (node (lf 134704738771155) (lf 9298113881832055013440) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880243) (lf 882803389875388466) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846089) (lf 3375485) (lf 7453331363877431509012) (lf 48932092846089)) (node (lf 67623924949035) (lf 138548666662936) (lf 67623924949035) (lf 67623924949035)) (node (lf 136904298930329) (lf 9298167937122211463254) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303956054201) (lf 1004411581708681284) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221199) (lf 327715) (lf 9002947947960004640806) (lf 221199)) (node (lf 1630279) (lf 9298113862040845713436) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 860268902083624972) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 1062972121565462608) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1597575) (lf 17249018049) (lf 1098997064119607384) (lf 1597575)) (node (lf 1318945) (lf 927848737836482614) (lf 9002839868166017318962) (lf 1318945)) (node (lf 12175328519691862294538) (lf 1080963973643681832) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577798375) (lf 936825693676232716) (lf 16577798375) (lf 16577798375))) (node (node (lf 1206980094170578948) (lf 3309875) (lf 9002920909869565952008) (lf 1206980094170578948)) (node (lf 1548459) (lf 1135039060579942512) (lf 7969885255928744820796) (lf 1548459)) (node (lf 16175079633) (lf 8855301946572114755638) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 1004410480183771174) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 9002947933666353479692) (lf 7748434236364146507923)) (node (lf 16443220117) (lf 7084252369413516525592) (lf 9002984000946279481426) (lf 16443220117)) (node (lf 48934106587207) (lf 131955623329876) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114389) (lf 882806688410271800) (lf 16712114389) (lf 16712114389))) (node (node (lf 6789122479188201341064) (lf 878304191582781456) (lf 7674755343157132083220) (lf 6789122479188201341064)) (node (lf 12953559227) (lf 9298239960631389061144) (lf 12953559227) (lf 12953559227)) (node (lf 9224371956382669815962) (lf 134155384815679) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 1098986074036666436) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617368583) (lf 3227913) (lf 7674476113383164837896) (lf 2617368583)) (node (lf 12953329817) (lf 1135014320964337722) (lf 8707773027779420438578) (lf 12953329817)) (node (lf 1663117) (lf 13825065000) (lf 1663117) (lf 1663117)) (node (lf 13282196222757368004648) (lf 1098983321835044876) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723147) (lf 3506497) (lf 7453151215494289850380) (lf 5301723147)) (node (lf 131403384971431) (lf 7600761199080276983824) (lf 8707836083671761879100) (lf 131403384971431)) (node (lf 102158438020456222074355730) (lf 7600923351756606799930) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584194641) (lf 1099000915765919782) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537345173) (lf 3211625) (lf 8707610881700160389140) (lf 10537345173)) (node (lf 9076653869361651925142) (lf 7084333434206809341976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8191327264458147414166) (lf 7896161339924160348238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 1062972119954849848) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 13087473688) (lf 8707836061681529323540) (lf 14698127515)) (node (lf 1581247) (lf 8855220867485170778140) (lf 1581247) (lf 1581247)) (node (lf 778327) (lf 1004403881100640264) (lf 778327) (lf 778327)) (node (lf 17249050869) (lf 1062972120894373958) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 7969741112153366380552) (lf 22541666230281)) (node (lf 88859811120685952419553314) (lf 16644595832) (lf 7969840217733447778360) (lf 88859811120685952419553314)) (node (lf 61028331806791) (lf 1135043453861691432) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1004406080929234964) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 3244363) (lf 8707664920497642422284) (lf 18143082815497)) (node (lf 1369129474180055056) (lf 100065222246416) (lf 9002947964452679057476) (lf 1369129474180055056)) (node (lf 64327403610195) (lf 9298276008120105762874) (lf 64327403610195) (lf 64327403610195)) (node (lf 8255348851) (lf 1004421475568648234) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429642899) (lf 3277173) (lf 7969795161945964691476) (lf 14429642899)) (node (lf 12416639129) (lf 8043645190834743672856) (lf 12416639129) (lf 12416639129)) (node (lf 12691792317210438565912) (lf 8265123246295321624660) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905775554793) (lf 972882535489667132) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020867438799962124) (lf 954870333855924252) (lf 7231970444888118886438) (lf 10478020867438799962124)) (node (lf 680003) (lf 8265006121918684200988) (lf 680003) (lf 680003)) (node (lf 876645) (lf 972882532000006152) (lf 876645) (lf 876645)) (node (lf 2105591) (lf 1098989367538040895) (lf 2105591) (lf 2105591)))) (node (node (node (lf 5033271307) (lf 3211559) (lf 8707691939896383438856) (lf 5033271307)) (node (lf 57727112241161) (lf 981902379597906006) (lf 9002947957855609290808) (lf 57727112241161)) (node (lf 1712209) (lf 136351119769646) (lf 1712209) (lf 1712209)) (node (lf 16175177963) (lf 1044916484390510612) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 3277139) (lf 8560136003903971360780) (lf 1543675923)) (node (lf 12416606357) (lf 138548129792016) (lf 9002983994349209714758) (lf 12416606357)) (node (lf 14295916693) (lf 8855446067257749012544) (lf 14295916693) (lf 14295916693)) (node (lf 9224480056519836713138) (lf 936853737799548978) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 84628054252196339615170568) (lf 3506557) (lf 8560136008302017871892) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 9298086838244058185752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1117012018962530456) (lf 9298239996915272777818) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 9445854497302812229816) (lf 936856480001851455) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614215221262) (lf 119859854393384) (lf 9002983976757023670310) (lf 86441664369572614215221262)) (node (lf 12027664488512300269574) (lf 9298167905236374257692) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 133056612319426) (lf 1004393985764278284) (lf 133056612319426) (lf 133056612319426)) (node (lf 8658067577) (lf 972892981051457618) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 155653) (lf 8658034785) (lf 1062972121699680338) (lf 155653)) (node (lf 1826977) (lf 13087653934) (lf 7453367404769078444074) (lf 1826977)) (node (lf 118211393151111) (lf 864786790262095912) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 860290892316508172) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3244331) (lf 7748479262460251439112) (lf 11476770955)) (node (lf 1400875) (lf 1135024766928781398) (lf 9002983986652628320312) (lf 1400875)) (node (lf 1513271053890756686) (lf 8265123225404600696878) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974509) (lf 1099000914557960212) (lf 1974509) (lf 1974509))) (node (node (lf 3422773267) (lf 3408215) (lf 7674728317161321299980) (lf 3422773267)) (node (lf 1466517) (lf 8855401004873196158992) (lf 9002983996548232970314) (lf 1466517)) (node (lf 16443449557) (lf 9298276011418640646208) (lf 16443449557) (lf 16443449557)) (node (lf 112434676557187077582389332) (lf 1004421476105519154) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 101715094462601) (lf 3441023) (lf 7674728321559367811092) (lf 101715094462601)) (node (lf 9224227824150620029082) (lf 9150539907251877609496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 50033349713947) (lf 122606687084582) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 945863680263340100) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 872488965) (lf 3162371) (lf 1099005865245966440) (lf 872488965)) (node (lf 2214797329) (lf 1080971125167358006) (lf 8707709977384637136946) (lf 2214797329)) (node (lf 14698504331) (lf 954865381221548072) (lf 14698504331) (lf 14698504331)) (node (lf 16577781959) (lf 945832893937762316) (lf 16577781959) (lf 16577781959))) (node (node (lf 10537246859) (lf 3522871) (lf 8707809033486695284744) (lf 10537246859)) (node (lf 15906201741) (lf 7084234350616960499728) (lf 8560199080687033729084) (lf 15906201741)) (node (lf 1728595) (lf 123157516910646) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 1004417077253636134) (lf 16040911055) (lf 16040911055))) (node (node (lf 46731190509573) (lf 3473761) (lf 8707836057283482812428) (lf 46731190509573)) (node (lf 31339772796951) (lf 9297861658262689251352) (lf 9003074076237361938520) (lf 31339772796951)) (node (lf 65426781003847) (lf 131955757547606) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 1004413779926663224) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161560200) (lf 981891930814890000) (lf 9002920916466635718676) (lf 7969822190145161560200)) (node (lf 1581245) (lf 864776894657396764) (lf 1581245) (lf 1581245)) (node (lf 1794205) (lf 666607518017028104) (lf 1794205) (lf 1794205)) (node (lf 70926889558125) (lf 1004413780866187334) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 6567707497755597504520) (lf 10134560903)) (node (lf 319523) (lf 13825064995) (lf 9002947954557074407474) (lf 319523)) (node (lf 1941713) (lf 16643981352) (lf 1941713) (lf 1941713)) (node (lf 136355549880550) (lf 1004393986301149204) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 11745239183) (lf 3227973) (lf 8707529812508821061644) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 954842291477217296) (lf 7453376426261984362564) (lf 8781505959233624260750)) (node (lf 133604958691475) (lf 9298023806540972556346) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507192074449) (lf 882810541734133802) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1677910035) (lf 3178861) (lf 7453250299084138692628) (lf 1677910035)) (node (lf 35737953558553) (lf 7084369463003828371480) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348821) (lf 8265105228598277226574) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122665) (lf 882808887433527356) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 1008913529116033048) (lf 6789167522324991524902) (lf 14698373275)) (node (lf 4362575929) (lf 9150404801462079504412) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 882780300131205128) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 1004417079669555274) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9740061028098951421956) (lf 3391773) (lf 7231925392399170682888) (lf 9740061028098951421956)) (node (lf 127005338427527) (lf 1008919579315667022) (lf 7969876246530466807864) (lf 127005338427527)) (node (lf 100949364644900102929465358) (lf 105564793733166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 891794096455729172) (lf 16846250187) (lf 16846250187))) (node (node (lf 5435957257) (lf 3457359) (lf 7453313345080875483148) (lf 5435957257)) (node (lf 11289668611578869858322) (lf 7822284257551779889168) (lf 8560262135479863541828) (lf 11289668611578869858322)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332403) (lf 1062972119015325738) (lf 8255332403) (lf 8255332403))) (node (node (lf 1253401) (lf 3408249) (lf 7674674278363839266836) (lf 1253401)) (node (lf 16711688377) (lf 113259898847256) (lf 16711688377) (lf 16711688377)) (node (lf 136903762043093) (lf 9298167936022699835476) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956283609) (lf 1062954528037240892) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10537312397) (lf 1116999920441557020) (lf 7748515307749944885286) (lf 10537312397)) (node (lf 1613893) (lf 117658213859356) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 1044957718224109576) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 972891875097378896) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155655) (lf 8657838145) (lf 1044953867785855064) (lf 155655)) (node (lf 1826971) (lf 981891932828155950) (lf 9002893906963499352106) (lf 1826971)) (node (lf 1035945575395639430) (lf 1116988373152940072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 882782499154460684) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624500363) (lf 3178801) (lf 9002857859474782650376) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 1135026965952036954) (lf 7453367414664683094076) (lf 10994736881380117200906)) (node (lf 1513271053890756624) (lf 9298239972726016966702) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 7584210991) (lf 1004400584578973734) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 3211609) (lf 9002893890470824935436) (lf 12013707411)) (node (lf 12685090965) (lf 9298140877041540218896) (lf 9002956978249003581520) (lf 12685090965)) (node (lf 134704738771093) (lf 123159127523406) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101522781798484) (lf 1062947375842582578) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 119307817394325) (lf 107214061027363) (lf 8707745989688981749780) (lf 119307817394325)) (node (lf 35738222026781) (lf 9150548914451132366872) (lf 35738222026781) (lf 35738222026781)) (node (lf 104576584825607806998102042) (lf 107764958093380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 1044942872669356095) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 1099008059235991647) (lf 4630618117)) (node (lf 6509830161) (lf 13087752250) (lf 7674728338052042227762) (lf 6509830161)) (node (lf 1712331) (lf 12885426216) (lf 1712331) (lf 1712331)) (node (lf 1908841) (lf 1004421473555382284) (lf 1908841) (lf 1908841))) (node (node (lf 1187981) (lf 3440955) (lf 9002983960264349253640) (lf 1187981)) (node (lf 129754989936780) (lf 8855121781696298680336) (lf 8560226102284798001212) (lf 129754989936780)) (node (lf 63228026216531) (lf 7896161326730020814902) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1044926379995160614) (lf 1974385) (lf 1974385))) (node (node (lf 10182981044251920580612) (lf 3162467) (lf 9003074034455920082956) (lf 10182981044251920580612)) (node (lf 93696104730989123407855638) (lf 864774695634141208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 136354072559706) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130791) (lf 1004418177973239864) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 878287699444989976) (lf 8707800032884510294036) (lf 6107144219)) (node (lf 1548445) (lf 1080949679992406044) (lf 1548445) (lf 1548445)) (node (lf 2072789) (lf 1004393985495842824) (lf 2072789) (lf 2072789)) (node (lf 14020102025499227619436) (lf 1004418178912763974) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13355835527) (lf 3326221) (lf 7453151213295266594824) (lf 13355835527)) (node (lf 30239724216359) (lf 14362894422) (lf 8707836078174203740210) (lf 30239724216359)) (node (lf 1613965) (lf 1135023662652096552) (lf 1613965) (lf 1613965)) (node (lf 1925227) (lf 1004400583371014164) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3162439) (lf 7969741114352389636108) (lf 11745222791)) (node (lf 4362461201) (lf 1134986279256391696) (lf 7674755369545411149892) (lf 4362461201)) (node (lf 8929206034056162730178) (lf 138550948364346) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 909820589593149482) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691175955) (lf 3309933) (lf 9002776801278559600660) (lf 3691175955)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332287348761) (lf 9298140911126400680014) (lf 53332287348761) (lf 53332287348761)) (node (lf 70926621024345) (lf 909830485197799484) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 33537051025429) (lf 1134990677303123992) (lf 6936804525309719674918) (lf 33537051025429)) (node (lf 9445602264933595545760) (lf 7822257242551085383708) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12987084341976450662432) (lf 1004411577682149384) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 972888576562495562) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9664798854) (lf 3359007) (lf 9002812823478508863496) (lf 9664798854)) (node (lf 126456052375686) (lf 1135020368882270286) (lf 7674755362948341383224) (lf 126456052375686)) (node (lf 113813078204559) (lf 9150449847353957941294) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 936830092729516052) (lf 1941613) (lf 1941613))) (node (node (lf 720655664502898824) (lf 3244369) (lf 8560117989505461846028) (lf 720655664502898824)) (node (lf 12282388627) (lf 113259361976336) (lf 9003056050843736145988) (lf 12282388627)) (node (lf 12544182333624451366932) (lf 9298086860234290741312) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443662547) (lf 1004403883919212594) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759285257) (lf 3539321) (lf 9002839851673342902292) (lf 31337759285257)) (node (lf 1531963) (lf 123155503644696) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 9298140915524447191126) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905641107641) (lf 1099000917242314812) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270359) (lf 105557411561507) (lf 8707755006783841157158) (lf 270359)) (node (lf 11953940565910645915652) (lf 136349911810076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 1098983321566609416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 1044957723055947856) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050817) (lf 1062972122102333528) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 878304194132918326) (lf 9003056036550084984874) (lf 1564815)) (node (lf 12175328519692063694914) (lf 12214255656) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798631) (lf 1004411577950584844) (lf 7986798631) (lf 7986798631))) (node (node (lf 9887580933094851559428) (lf 3162419) (lf 8560172030501967134728) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 1135030264486920288) (lf 8560172059089269456956) (lf 12550758539)) (node (lf 132506252353743) (lf 7896071254737473241142) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449927727) (lf 1004406082137194534) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013756563) (lf 3391835) (lf 7969930265536739541004) (lf 12013756563)) (node (lf 16443187349) (lf 702645107438092312) (lf 8707908152260916215888) (lf 16443187349)) (node (lf 134704470204565) (lf 117661971955796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549875) (lf 860290895269298232) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715631349897) (lf 878285499884830736) (lf 7748524305053594992660) (lf 101715631349897)) (node (lf 1423205656064114716) (lf 9298140881439586730008) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16846119115) (lf 122610042732607) (lf 16846119115) (lf 16846119115)) (node (lf 16846315707) (lf 1062957277017636932) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 6789032397843495747592) (lf 1543577607)) (node (lf 12953329821) (lf 981891933633462330) (lf 9002893911361545863218) (lf 12953329821)) (node (lf 15906463941) (lf 1080969471201902632) (lf 15906463941) (lf 15906463941)) (node (lf 13282196226605860044900) (lf 1062954524816015372) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3154255887) (lf 3326269) (lf 6567707499954620760076) (lf 3154255887)) (node (lf 7449468971) (lf 6862891436130552741904) (lf 8707809062073997606972) (lf 7449468971)) (node (lf 102157552558725185994768402) (lf 9150593966940080570422) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 1062972118746890278) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268876947) (lf 3309923) (lf 7674593213570546450452) (lf 10268876947)) (node (lf 135801968418983) (lf 1080947480969150488) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 138553498501216) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 1044940129259290680) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 878304192119652376) (lf 8707809040083765051412) (lf 10537361555)) (node (lf 516155) (lf 7084333436405832597532) (lf 516155) (lf 516155)) (node (lf 1826911) (lf 1004400582565707784) (lf 1826911) (lf 1826911)) (node (lf 14020102025498824900668) (lf 1044957722384859206) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 6789149491433807593480) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 16107044899) (lf 9003074055346641010738) (lf 56628540203047)) (node (lf 1695823) (lf 1117015860944044072) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 846758098034458644) (lf 7315742763) (lf 7315742763))) (node (node (lf 9346855575561) (lf 3342663) (lf 7748434228663000907788) (lf 9346855575561)) (node (lf 7583834153) (lf 9150368766067990708240) (lf 7748569367438147846212) (lf 7583834153)) (node (lf 8929206034056095482002) (lf 9150566947541339553850) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011597586640) (lf 945860936517435434) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12282175639) (lf 3482023) (lf 7453286327881157722132) (lf 12282175639)) (node (lf 66524279021593) (lf 9297996766251510611992) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426865689) (lf 8265105231896812109908) (lf 66526426865689) (lf 66526426865689)) (node (lf 113643749955258445950812216) (lf 945860937725395004) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537050976269) (lf 878304192388087836) (lf 7969822193439333613606) (lf 33537050976269)) (node (lf 565315) (lf 105563585773596) (lf 565315) (lf 565315)) (node (lf 15101272225) (lf 936823495659749384) (lf 15101272225) (lf 15101272225)) (node (lf 974943) (lf 1062960575552520266) (lf 974943) (lf 974943)))) (node (node (node (lf 1006739467) (lf 3490079) (lf 7674674271766769500168) (lf 1006739467)) (node (lf 7046766631) (lf 1080980466318344227) (lf 7969930289725995352120) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 117659421818926) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441399517284) (lf 972882532805312532) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 936836693155233928) (lf 3162451) (lf 7453331359479384997900) (lf 936836693155233928)) (node (lf 133602945163411) (lf 123154966773776) (lf 9002947965552190685254) (lf 133602945163411)) (node (lf 119311307530389) (lf 8043744292016778559552) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 1004410480989077554) (lf 16846315731) (lf 16846315731))) (node (node (lf 84626873552489231146975240) (lf 3391869) (lf 7674692292762348781588) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665770) (lf 7822347312344609701912) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117015867454570708) (lf 8855446081551400173658) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136904835801273) (lf 909834889686761540) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 778267) (lf 1597480) (lf 9002956955159259398182) (lf 778267)) (node (lf 47834057990151) (lf 8043744272225569259548) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 666609717040283660) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 1098992666072973375) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204363) (lf 17248952545) (lf 1099000919121363032) (lf 1204363)) (node (lf 2214830105) (lf 954870335600754742) (lf 7231970451485188653106) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 1116992771199516712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 936853735249412108) (lf 15638257863) (lf 15638257863))) (node (node (lf 1206980094371930116) (lf 3326259) (lf 7969930263337716285448) (lf 1206980094371930116)) (node (lf 1400973) (lf 1135043458626453624) (lf 8707755018878469062716) (lf 1400973)) (node (lf 15101206673) (lf 9150449851752004452406) (lf 15101206673) (lf 15101206673)) (node (lf 16175194319) (lf 1004411579695415334) (lf 16175194319) (lf 16175194319))) (node (node (lf 1220629) (lf 3318163) (lf 8560235083095773691916) (lf 1220629)) (node (lf 2007189) (lf 85772107743256) (lf 9003056058540317540434) (lf 2007189)) (node (lf 65426915254355) (lf 136353669906516) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549845) (lf 1004410481391730744) (lf 16980549845) (lf 16980549845))) (node (node (lf 7969714099905612644488) (lf 13087408144) (lf 7748542319452104507412) (lf 7969714099905612644488)) (node (lf 1548475) (lf 9298275989428408090648) (lf 1548475) (lf 1548475)) (node (lf 1843419) (lf 860264503768612872) (lf 1843419) (lf 1843419)) (node (lf 9298289549712696230074) (lf 1098986069003329604) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764852231) (lf 3260681) (lf 7969624018563054534664) (lf 4764852231)) (node (lf 15100813465) (lf 12885426211) (lf 9002920932959310135346) (lf 15100813465)) (node (lf 15906463885) (lf 14227767336) (lf 15906463885) (lf 15906463885)) (node (lf 13282196226605860044840) (lf 1098955282677751820) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5301723143) (lf 3522881) (lf 7674512144379207122956) (lf 5301723143)) (node (lf 855780147877691534) (lf 783705503087001616) (lf 9002983988851651575868) (lf 855780147877691534)) (node (lf 120410953392339) (lf 7822284280641524072506) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584161873) (lf 1004400584847409194) (lf 7584161873) (lf 7584161873))) (node (node (lf 14295441557) (lf 3228009) (lf 9002758786880050085908) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 95667712540696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 8043735292514105196622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9150697582724241866934) (lf 1098983324787834936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 9002983966861419020308) (lf 12550627475)) (node (lf 1564859) (lf 9297942725255005323292) (lf 1564859) (lf 1564859)) (node (lf 778319) (lf 860290892048072712) (lf 778319) (lf 778319)) (node (lf 17249050861) (lf 1098987168514752575) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 8560036922513145774088) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 16913031292) (lf 8560136028093227171896) (lf 88859811084653856798556166)) (node (lf 44535523106831) (lf 6863008546213539004462) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846266603) (lf 882786895388991508) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 3260747) (lf 9002812825677532119052) (lf 1140957193)) (node (lf 1369155863667130408) (lf 7084387473004291375120) (lf 7969939303522319876164) (lf 1369155863667130408)) (node (lf 48933972369429) (lf 116561118134336) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 1044940128319766570) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159239) (lf 3309941) (lf 8560090972305744085012) (lf 12282159239)) (node (lf 16711622839) (lf 8265006119719660945432) (lf 16711622839) (lf 16711622839)) (node (lf 103972048137830297584173080) (lf 8855419056655101018196) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905775456473) (lf 1004421476776607804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 963877533110681628) (lf 7969840207837843128358) (lf 86322065875085)) (node (lf 1614019) (lf 8855301932278463594524) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 972852292678778888) (lf 942181) (lf 942181)) (node (lf 2105583) (lf 1098989367538212938) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2885804043) (lf 3227943) (lf 9002839845076273135624) (lf 2885804043)) (node (lf 3825541129) (lf 1008923977362178134) (lf 7969939296925250109496) (lf 3825541129)) (node (lf 62128917192783) (lf 138550143057966) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 1044957719029415956) (lf 16980484331) (lf 16980484331))) (node (node (lf 1812111379) (lf 3293523) (lf 8707709956493916209164) (lf 1812111379)) (node (lf 16443187379) (lf 8855364976076177129488) (lf 9003074066341757288518) (lf 16443187379)) (node (lf 134704470319301) (lf 9150593972437638709312) (lf 134704470319301) (lf 134704470319301)) (node (lf 2007157) (lf 936846585403932722) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252200188107210760) (lf 3539325) (lf 8707709960891962720276) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 7896161310237346398232) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117015867454570648) (lf 9298240000213807661152) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 9187586568371679461560) (lf 936856487451033668) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319067) (lf 123158389325864) (lf 9003074048749571244070) (lf 1319067)) (node (lf 12027736546106338197510) (lf 9298239962830412316700) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 860280996711710732) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 1004421478253002834) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 286725) (lf 8658034753) (lf 1098993765584617535) (lf 286725)) (node (lf 1269911) (lf 927848737299611694) (lf 7674728333653995716650) (lf 1269911)) (node (lf 1035945575865442498) (lf 11677319208) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7852564549) (lf 846753702135431180) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 3260715) (lf 7969840191345168711688) (lf 11476787339)) (node (lf 32438747488267) (lf 1008926176385433690) (lf 8707908139066776682552) (lf 32438747488267)) (node (lf 1513262256791076880) (lf 9298140893534214635566) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2072813) (lf 860280998456541222) (lf 2072813) (lf 2072813))) (node (node (lf 5570453523) (lf 3424599) (lf 7748515293456293724172) (lf 5570453523)) (node (lf 2007219) (lf 9150548910053085855760) (lf 9003056054142271029322) (lf 2007219)) (node (lf 14564368533) (lf 116562057658446) (lf 14564368533) (lf 14564368533)) (node (lf 13724936103172250681444) (lf 1044932977064665138) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 119307280507017) (lf 3506559) (lf 7748515297854340235284) (lf 119307280507017)) (node (lf 9224227824150619963546) (lf 9298113859841822457880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765570287405265141786) (lf 105014501302310) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8255332443) (lf 1004418178778546244) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1099005860212703327) (lf 1409359877)) (node (lf 4362346521) (lf 1116999922186387510) (lf 9002857882564526833714) (lf 4362346521)) (node (lf 129207314800843) (lf 1080966172666970152) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1004418175020449804) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155211) (lf 3277113) (lf 9002956938666584981512) (lf 1155211)) (node (lf 1548429) (lf 83572547584016) (lf 9002920938456868274236) (lf 1548429)) (node (lf 50033618231379) (lf 131953610063926) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1004418176765280294) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182728842672787832836) (lf 3490145) (lf 9002983962463372509196) (lf 10182728842672787832836)) (node (lf 65424767508531) (lf 783709901133512728) (lf 9003074085033454960744) (lf 65424767508531)) (node (lf 47834326425623) (lf 136353804124246) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 936849883938816056) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 1080971122617221136) (lf 7748569341049868779540) (lf 1269787)) (node (lf 12953559197) (lf 10469310492) (lf 12953559197) (lf 12953559197)) (node (lf 1843413) (lf 1004384089891045384) (lf 1843413) (lf 1843413)) (node (lf 70926889558077) (lf 936857586962661446) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 6789068426640514777096) (lf 11208302727)) (node (lf 352291) (lf 13826023502) (lf 8560235103986494619698) (lf 352291)) (node (lf 1712269) (lf 16912449576) (lf 1712269) (lf 1712269)) (node (lf 16108036326) (lf 860280997248581652) (lf 16108036326) (lf 16108036326))) (node (node (lf 13892722831) (lf 3260741) (lf 9002677717688710758412) (lf 13892722831)) (node (lf 4362461225) (lf 1008885487810969616) (lf 7969885260326791331908) (lf 4362461225)) (node (lf 133605361377491) (lf 119859250413626) (lf 133605361377491) (lf 133605361377491)) (node (lf 132507057856721) (lf 1004410480452206634) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910023) (lf 3195245) (lf 7674611227969055965204) (lf 1677910023)) (node (lf 66524816023607) (lf 100065759117336) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 9150548944137946316878) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 1004410481660166204) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 1080971123154092056) (lf 7231925408891845099558) (lf 8043618171440365453450)) (node (lf 96718788228421268288241696) (lf 9297978754052024352796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 1004410478170505224) (lf 1843297) (lf 1843297)) (node (lf 1056891) (lf 945866978798223434) (lf 1056891) (lf 1056891)))) (node (node (node (lf 84122371432583) (lf 3440925) (lf 7674647250169005228040) (lf 84122371432583)) (node (lf 100067236438150) (lf 1080977167783411747) (lf 9002893914660080746552) (lf 100067236438150)) (node (lf 100949364644900102929432590) (lf 7822284274044454305838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 1004411578487455764) (lf 16846250155) (lf 16846250155))) (node (node (lf 114908697059465) (lf 3490127) (lf 7674674273965792755724) (lf 114908697059465)) (node (lf 11289920813158002606098) (lf 8265006115321614434320) (lf 8707836088069808390212) (lf 11289920813158002606098)) (node (lf 48933972254741) (lf 136352327729216) (lf 48933972254741) (lf 48933972254741)) (node (lf 7718199347) (lf 1098983323848310826) (lf 7718199347) (lf 7718199347))) (node (node (lf 13745439023113) (lf 3424633) (lf 7748461254658811691028) (lf 13745439023113)) (node (lf 16711622809) (lf 116558433779736) (lf 16711622809) (lf 16711622809)) (node (lf 119311441764505) (lf 9150666041026793046100) (lf 119311441764505) (lf 119311441764505)) (node (lf 141303956283577) (lf 1062952873400983612) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684861589) (lf 107214061027368) (lf 7969876236634862157862) (lf 12684861589)) (node (lf 1459221260487139394) (lf 119857237147676) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 942187) (lf 1062954524547579912) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 1004421478118785104) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 286727) (lf 17249050873) (lf 1044957723592818776) (lf 286727)) (node (lf 1237135) (lf 1008913530592428078) (lf 7969930282029413957674) (lf 1237135)) (node (lf 8486466157489704943750) (lf 1135002771930857512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 1004410478438940684) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3211569) (lf 7305793433487435923464) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1080987063388209187) (lf 7674728343549600366652) (lf 12550791339)) (node (lf 15101206735) (lf 7084387493895012302902) (lf 15101206735) (lf 15101206735)) (node (lf 7449960527) (lf 860288695038050342) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161191059) (lf 3227993) (lf 9002902897670079692812) (lf 14161191059)) (node (lf 16443220153) (lf 9150593946049359642640) (lf 8560262142076933308496) (lf 16443220153)) (node (lf 16443416773) (lf 131955220676686) (lf 16443416773) (lf 16443416773)) (node (lf 13724936103172250566740) (lf 1062972119552196658) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 101715094446217) (lf 116561319460899) (lf 9002893894868871446548) (lf 101715094446217)) (node (lf 68723839311931) (lf 9298122867041077215256) (lf 68723839311931) (lf 68723839311931)) (node (lf 14698569931) (lf 122608834625599) (lf 14698569931) (lf 14698569931)) (node (lf 16980599003) (lf 1044942878508122180) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1099008066416705644) (lf 4630683653)) (node (lf 6510092321) (lf 927848738104918074) (lf 7969876243231931924530) (lf 6510092321)) (node (lf 15906513099) (lf 927847081589604392) (lf 15906513099) (lf 15906513099)) (node (lf 66528037642343) (lf 1044940126306500620) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1286285) (lf 3506491) (lf 8707908112678497615880) (lf 1286285)) (node (lf 1433647) (lf 9150269686876188377104) (lf 8707800054874742849596) (lf 1433647)) (node (lf 50033618214931) (lf 8043744286519220420662) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1044957720237375526) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046450943836164) (lf 3195235) (lf 6567788569145960087572) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 10200875032) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415315) (lf 138553095848026) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130775) (lf 972878680487878712) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107127827) (lf 107212584583192) (lf 9002947938064399990804) (lf 6107127827)) (node (lf 2072765) (lf 1116978477548240924) (lf 2072765) (lf 2072765)) (node (lf 1745053) (lf 860280996443275272) (lf 1745053) (lf 1745053)) (node (lf 14020102025499227619388) (lf 972886383981690950) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 8559955857719852957704) (lf 11208417415)) (node (lf 30239321546759) (lf 14630469699) (lf 9002983983354093436978) (lf 30239321546759)) (node (lf 15906414733) (lf 1008923970718318632) (lf 15906414733) (lf 15906414733)) (node (lf 7449976939) (lf 860288693830090772) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706439) (lf 3211591) (lf 6936777489418304241676) (lf 13892706439)) (node (lf 7583834159) (lf 7084333429808762830864) (lf 8560199085085080240196) (lf 7583834159)) (node (lf 8043744303020015894674) (lf 9298113878533520130106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919587536) (lf 1004413778987139114) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 3342701) (lf 6936777493816350752788) (lf 5838921751)) (node (lf 35737953443865) (lf 9297978751853001097240) (lf 35737953443865) (lf 35737953443865)) (node (lf 66526426882073) (lf 9150593980134220103758) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024313) (lf 1004413780195098684) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 18143888187405) (lf 1135014318682636312) (lf 7231952430489609371686) (lf 18143888187405)) (node (lf 1153027620231151776) (lf 8264979100320919928860) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 12987084341976450596896) (lf 909832137216704520) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007727) (lf 1004421477716131914) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10201669766) (lf 3408159) (lf 6936804508817045258248) (lf 10201669766)) (node (lf 1035927981531652230) (lf 963886881576763476) (lf 7969903268128231079992) (lf 1035927981531652230)) (node (lf 131405532684431) (lf 9298023799943902789678) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429788193594314408036) (lf 1004417076045676564) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7674566190327676371080) (lf 3260753) (lf 8707691942095406694412) (lf 7674566190327676371080)) (node (lf 16308953267) (lf 116557896908816) (lf 9003074065242245660740) (lf 16308953267)) (node (lf 14564368595) (lf 7896161332227578953792) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 1004406082942500914) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945329673) (lf 3187075) (lf 7231970434992514236436) (lf 48929945329673)) (node (lf 33539064487979) (lf 131951596797976) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709622493337) (lf 8855446079352376918102) (lf 123709622493337) (lf 123709622493337)) (node (lf 141303956185305) (lf 891820491177246788) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 778273) (lf 105557613084712) (lf 7969903258232626429990) (lf 778273)) (node (lf 11953940565910645915652) (lf 138548935098396) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925351) (lf 1098953083654496264) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 1062963874087403600) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1138823) (lf 17249018097) (lf 1098997064119550015) (lf 1138823)) (node (lf 1826959) (lf 878307492667850806) (lf 9003074050948594499626) (lf 1826959)) (node (lf 12175256455500754599946) (lf 963870381587218472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6912794663) (lf 909832137485139980) (lf 6912794663) (lf 6912794663))) (node (node (lf 1206973497100812292) (lf 3227955) (lf 8707745983091911983112) (lf 1206973497100812292)) (node (lf 15772115115) (lf 1117024657037197347) (lf 8707746011679214305340) (lf 15772115115)) (node (lf 123709085573265) (lf 8043645207327418089526) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449731119) (lf 882810541465698342) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3440987) (lf 8560226075896518934540) (lf 14161240211)) (node (lf 1548437) (lf 6715317487938654404632) (lf 9003056057440805912656) (lf 1548437)) (node (lf 9002984002601856041108) (lf 119860995244116) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662549) (lf 1004406083345154104) (lf 16443662549) (lf 16443662549))) (node (node (lf 119307817394313) (lf 878297594512916496) (lf 8707754996888236507156) (lf 119307817394313)) (node (lf 1423205656265465884) (lf 9150593950447406153752) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 14698504347) (lf 118760074371160) (lf 14698504347) (lf 14698504347)) (node (lf 16846250203) (lf 1062957271447494724) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617319431) (lf 3178761) (lf 6936606350433440595976) (lf 2617319431)) (node (lf 15100813469) (lf 1008913531397734458) (lf 8707755013380910923826) (lf 15100813469)) (node (lf 13624713357) (lf 1116998268757737512) (lf 13624713357) (lf 13624713357)) (node (lf 108807751488355205487820840) (lf 1062926485121916940) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5301739535) (lf 3350935) (lf 6936642381429482881036) (lf 5301739535)) (node (lf 61026049777679) (lf 7084252365015470014480) (lf 9002956967253887303740) (lf 61026049777679)) (node (lf 102158438002440724053245970) (lf 9298276005921082507318) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 1098983323579875366) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117108257235091) (lf 3342691) (lf 7748380189865518874644) (lf 117108257235091)) (node (lf 7010591510958326464662) (lf 1116976278524985368) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 136355548954736) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 1044957721445335096) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 878307490654584856) (lf 9002956945263654748180) (lf 10537361547)) (node (lf 516151) (lf 95667980976156) (lf 516151) (lf 516151)) (node (lf 794719) (lf 860288693024784392) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 1062958376529264710) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1122313) (lf 3293461) (lf 6936723444023752441864) (lf 1122313)) (node (lf 56628003266567) (lf 16107044931) (lf 7231970454783723536440) (lf 56628003266567)) (node (lf 44535523139655) (lf 1117024657037197352) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255266891) (lf 860290892853379092) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973581) (lf 3162443) (lf 7969795157547918180364) (lf 1140973581)) (node (lf 7583637521) (lf 9297942718657935556624) (lf 8560226106682844512324) (lf 7583637521)) (node (lf 1744981) (lf 9298167921729048674362) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1004418177033715754) (lf 1990771) (lf 1990771))) (node (node (lf 14429659287) (lf 3178869) (lf 7674647256766074994708) (lf 14429659287)) (node (lf 11511056563710617518104) (lf 105563317338136) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 66526963769369) (lf 8855401042256591503444) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 945859282216828988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10477894764999764770828) (lf 13087506460) (lf 8560118003799113007142) (lf 10477894764999764770828)) (node (lf 581699) (lf 7600923335263932383260) (lf 581699) (lf 581699)) (node (lf 9445746397715736690848) (lf 945830694914506760) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 115457138689183988937637950) (lf 1062960569982378058) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1812045835) (lf 3522847) (lf 7969822176946659196936) (lf 1812045835)) (node (lf 31338833174537) (lf 1080980471888609364) (lf 8560226100085774745656) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 123156980039726) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639378441600868452) (lf 1004421474092253204) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 936836693155217544) (lf 3195219) (lf 7674692288364302270476) (lf 936836693155217544)) (node (lf 1089973376620322962) (lf 131951059927056) (lf 7969939304621831503942) (lf 1089973376620322962)) (node (lf 14295916741) (lf 8265105220901695832128) (lf 14295916741) (lf 14295916741)) (node (lf 16846315699) (lf 1004411580500721714) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054144109948558278664) (lf 3416479) (lf 7748479269057321205780) (lf 84628054144109948558278664)) (node (lf 94905178124558541550665754) (lf 8043708241229526974488) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008925627905638552) (lf 9150593986731289870426) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 9445854497302812360920) (lf 909834883244310596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 188431) (lf 113262784528424) (lf 8560262118987189125158) (lf 188431)) (node (lf 56630151012359) (lf 8265105201110486532124) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925315) (lf 1004384090159480844) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 1098992666073096272) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1597579) (lf 17248952513) (lf 1062977068226936936) (lf 1597579)) (node (lf 2214830097) (lf 963877534855512118) (lf 7748479285549995622450) (lf 2214830097)) (node (lf 14698537163) (lf 1135007169977434152) (lf 14698537163) (lf 14698537163)) (node (lf 15638257831) (lf 936825694683004940) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720907) (lf 3359031) (lf 8560226073697495678984) (lf 86321394720907)) (node (lf 1941675) (lf 5756068777307456864272) (lf 9002902924058358759484) (lf 1941675)) (node (lf 16174948497) (lf 9298023804341949300790) (lf 16174948497) (lf 16174948497)) (node (lf 16175194287) (lf 909818390569893926) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944596496403) (lf 3375457) (lf 8707809035685718540300) (lf 15944596496403)) (node (lf 1098981675520901268) (lf 7822122132363240767512) (lf 9003074072938827055186) (lf 1098981675520901268)) (node (lf 48934106587159) (lf 138552693194836) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863572) (lf 891813887665029176) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7969822190145161576596) (lf 927848735286345744) (lf 7969903248337021779988) (lf 7969822190145161576596)) (node (lf 12685107357) (lf 783712100156768284) (lf 12685107357) (lf 12685107357)) (node (lf 1794261) (lf 630578720997998600) (lf 1794261) (lf 1794261)) (node (lf 2072701) (lf 1099000917779185732) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4764917767) (lf 3293449) (lf 8559919828922833928200) (lf 4764917767)) (node (lf 12953329809) (lf 12885450816) (lf 7969930286427460468786) (lf 12953329809)) (node (lf 1712325) (lf 14362001448) (lf 1712325) (lf 1712325)) (node (lf 13282196226605860028456) (lf 1099000914021089292) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 5301985295) (lf 3547567) (lf 7748299120674179547148) (lf 5301985295)) (node (lf 1071961176664260774) (lf 837748699420753936) (lf 8707908141265799938108) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 8265006138411358617658) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184976) (lf 1004403883382341674) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14295474325) (lf 3260777) (lf 6567806583544469602324) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 7822203197156533583896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061472918) (lf 8265096221399022469198) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 1098979471933562936) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 954870333587488792) (lf 8707908119275567382548) (lf 14698111123)) (node (lf 1564855) (lf 6863008536317934354460) (lf 1564855) (lf 1564855)) (node (lf 1843423) (lf 846751503112175624) (lf 1843423) (lf 1843423)) (node (lf 16980549869) (lf 1098987168514957382) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 6789167505832317108232) (lf 9739988966106397196292)) (node (lf 88859811120682653817520134) (lf 954876383787122766) (lf 8707709980683172020280) (lf 88859811120682653817520134)) (node (lf 61028197556295) (lf 7084387489496965791790) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726059) (lf 882810540257738772) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361882121) (lf 3293515) (lf 6936804511016068513804) (lf 44531361882121)) (node (lf 1369155863667130384) (lf 102264245534736) (lf 8560235113882099269700) (lf 1369155863667130384)) (node (lf 64327135158341) (lf 117660629778496) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852679219) (lf 1044957720505810986) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642887) (lf 3342709) (lf 8707664924895688933396) (lf 14429642887)) (node (lf 136902151184567) (lf 8855301930079440338968) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900403601495457816) (lf 9150566961834990714964) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905775456441) (lf 1044940129527726140) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361557) (lf 981891931620196380) (lf 8560136018197622521894) (lf 10537361557)) (node (lf 1630403) (lf 9150449837458353291292) (lf 1630403) (lf 1630403)) (node (lf 827427) (lf 1004421473286946824) (lf 827427) (lf 827427)) (node (lf 2105567) (lf 1099000918181838922) (lf 2105567) (lf 2105567)))) (node (node (node (lf 5033287691) (lf 3309863) (lf 7231970428395444469768) (lf 5033287691)) (node (lf 7046897705) (lf 1080981565829988387) (lf 9002956965054864048184) (lf 7046897705)) (node (lf 53331750412305) (lf 8265096203806836424750) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941739) (lf 1062930883168428052) (lf 1941739) (lf 1941739))) (node (node (lf 3422724115) (lf 3342675) (lf 9002857861673805905932) (lf 3422724115)) (node (lf 1548467) (lf 8265096187314162008080) (lf 9002947967751213940810) (lf 1548467)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867123) (lf 1004417078058942514) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107194376) (lf 3359103) (lf 9002857866071852417044) (lf 84628054252200188107194376)) (node (lf 138001260044443) (lf 8043735262827291246616) (lf 138001260044443) (lf 138001260044443)) (node (lf 1117015867454554264) (lf 9298276037806919712880) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 9445854497302006923448) (lf 936856481008582724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319063) (lf 131954482479144) (lf 7231925411090868355114) (lf 1319063)) (node (lf 12027736550504384708614) (lf 9298275991627431346204) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 1004400582834143244) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 1044950569250971730) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p38902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x524e27184df226552461e080c526e1523e110838d291b06ac0ec52df89d6138c96f548b8386030410c4905900a16eca4384a7122624544c08977123e2414a0581ed0a515226111892b03b221ae45f886aa90f06cc3c484a70b1117462db85d0a90b170c2df8574a273187c32450cda27247740ea90cca90715542a885471715520634d86990bf551fe1df8155066d413e491896792d2259a5a2c5b704461732594cb45209e2cb41a38b28a09f0d4c1a68c12968b0d541a58351168927c682789af06a627c2827c35506a226da81fd089207e0754827547d8c3e1912a3dd18f25d21374971547987aa00bc096940f07d92d8661b8baf071a30a2268c6f909a12cde5b08b36a8ef0f8c1ee8516a8eb204434187c4a3eb44f48fa84e123d551ce742900909c23e7aa38d17f256e138494c44d182321342a37cc4528db2dc402d8af8a8d72804521834f139151a61f086690bf5519e2f9801b04d90e161de8384993b07f4103819a983b011c034488b916e222a5b0cb61069e0d1460e4b61986e0d2464e4b4d840a084c0cd4b37969a2cdc1a18b60a65b4cd499684a71ae1519608784d2a8c75164a2e5461803201a2a2fc5c30b7e15e2a2ec04704d9516e2e085c30999516631386230fed515e147838285cf092417354558462066aa29c3e3021e1342a28c7910709513e32a824727554f3640893cca89b20541e6544b87c61342a24cb4706862d5aa23c60f007218ec0319445928220fe48e883ea88708e40d15441832201baa1fc33d02aa0574037543d87be1874205543ba5964b4c22b92daa873187c1345437877608ec1d483cc870f0ef41c35435846602a407942c387820b0aa19c3bb046a0f22a10d421284d50c6300863aa85f0374a16cabd15820b3c564542b8caa19649685429857e1a8e35386a30bf5157e28d855e87d30f541f45427848e01e414654258a9e153469943d190420f42a11c60107d950869af8842a83f03840729034a83b1ff43d7541b82ae14f29a7c3d90cb24d3ca0a5419805a0fbaa0bc3bd0dd61bbc1c15415848e020414643ef8c0a0fba464c91d1191504e0fe82070345215e48e8856a8230d54385540f9196216645b8858a81b17bc2f8879ca67718a499d540b8aa21732a04c3bb1042090c1e654079042090c1e75405818a03caa01c815079d500640083c6a7ff16dc40484830b9d4ff611f83cea7f70f5430283eaa7f301e49d853598c064d629fbc0f7109d4fd63c5880f0fed4fce1ef85c50b86103a2ebc8210bad4fc63af87710fed4fbe0b784e902592256040828a81ef25bc44a40f181ee08040784acf85960b5456745d78b7e090c2eb41a58c06181496d41a1834207fc0d253ed82321352196c3b706594fae01483eb00be4fa641c88c2a7cf00a41f542f580464cfc17a833aa7cb13042648d3ca7c7080c10a80eea7c316dc2e781d727bf2484432c97710c94f760ab81a2a7b7155c4b1478b8f1a1e2c2fd53d987760f429ebc23f01ed4f560d6858a88eb17140688474a7a722ec493c929124d4f463c481b306ed4f3e1de8799279b1a643fb53cb8b820ef43cd87f6a79303149e3c23f01d94eae2f693ab0ce94f1627593c381fe04ba9e0c61700820ffa9dfc0890be617bc14c81bd004520e64b88838a77b03a403653bb8d3e1b429dcc65324dd1e0635c866e8efb1e043ed877ca76f19bc9dac5e70e194ece1409076a763009406f8096a75f209c46053ad8bda4eae4a2896f12594ea6219926ea74f034c03553a58d6e4e8e3298670a743195433848558f5619ca417c8c7105e2154097539f87d64e7633a939b918a25264b08948a7330ac490153978f561c329cac6b90c714e4e417895b0e194e4639d81610675235e46b896f11814e3e06e9076a71b1ae4338418b8316060410c538b8c0e00bc27583eea713138c080812ea70f1cec0b0853ca70b088c0fd85cd10da260448f538392a221529c0c1fb122a25dc437537f81364df646b896f10854dee3ad87630fed4de60a5872302fa1d5c9bbc85f125225aa9bac49126e71a7436853718d3e0b0a4b1c3b702921c94197889f8eae227c4c08962a6df16fc2eb536d8c861b563ae876f0fed19de027826c8ce719dc2ed86728d9f1b3c3ee86d4a6d7194c33a53658f320e0a085c007000a4d92084c10b021208629b0c89512de255a43cd36110f111d63548474a6d30f0416053678b8a1aa423c53518012000c9a853658dbe0b9a9b1c15506b6066a46fc5c508e9234e48e88d29103237c44048cd92de235a413c82711994d4e003800526a54d864b78938a6bf25bc440535d919e23629adc0070006195414553598f5619d29abc1570431481632a8653240923ee41788faa6ab0024000893b8c1e0ff2414c82912754d4e1b786df05d122664178898919f20a446753518ca610629a7c419269b20cc444534b8cea4d2646b88df92de251243dc97110f50af61e082bc906720cc46f450b8a160fc29a3c96f10f10fc61ee83f0a68b225c442c96111094d0e308863aa683056c0af8022a67f05740ac8022a67b054c0a88022879f0eec1e7533b80a609b299cc5c10922107c23a5337915226044b953358aa615442a28b8ca50f1af435d9286a6671f843ec81b907094cc635d86bd257d4cbe35d86bd24a14cb699685510a8e35a2996cd770a8a35aa995c3d509ce0fa2994c22f078d) (ReplayFast.packedGroup 6 0x54763ff85ceaa370a3c3ec87dd070e0824a7e5519a9fa1f941c35517835654563c28378a6af170c9ab5513903e1b4aa88c8b70b11239e4738936a9bb15ac9ee41f3816207cca6e550f8ba252cc0be550d9052251aa85c20f0335542699f833caa0f1e6c2cd40a18142008aa82c14f0a551c9e34286ce8d2b1e140d583b50ffe088c2db891f124222a4432895b06f20ddc0ec81db0f621ebc9ea80790caa1b7c07f8671128a4d7c07b892d05160b9c39386951265540e11c80ecaa03055419d54ff818a53f61479368a9f7219443754f98852114aa7bc86b12f9162e0d9858aa9eb0314a1a54f38402083c0ce54f182aa0cf2a77c04704d552e6a5c85cea9db187c13544658d161192a75c20901dd53a63c1858aa9cf107c23a54e5833201c2a71c12303b153863f5853ea9bf02b4079486190c2246aa6ec379050a4da2a6dc0c526d153669ef81daa9af0314a6354d5a7a6173aa69d49f0e1d534641288c0a99f219442d54cd868205f2a65d45700d953260d68783094e1622a63c69f26d153163549368a987187432454c191f6231aa5fc7830b1152f64ad897ea977083c0d154b98f62529e4ad892087a30eec1e8548b919221d2445c88b10ed521e499891ea8f720d448f546b846a4f62a2bc043008a0862a1fc83110e950a611d93d8a84707ec49b540b8d3a11daa00c607294524ee3c1893aa7df1ffc2e653eb8d0a4eea9f3c02f29454f8634f82bea7b722c449553d58f5e180c3d842f5877e0bd29c2c5b727094e7e1ea939e920b1c8c48253cd877e50fa996d48326594f161e09428a6f3088c9f0534f87aa4faa995c54f26f14ca68c3947a966f009c9f74acf900a502a4b1c34d12c527c61a693da93130ef4a5349878b82522a4c2c5b9290d260e01494228f1b1e349e6498181024d3a4bbc9f128d525d61e0945692e32ca459b496f85ae2b3a4b4c3b328010fbe1ea83ee92c30f549f348958cb222524aac81f0da124ee2dc93d492530f5c49d491d805e4f12172c24905c90a261238288851b091c146428b848e0a2a20ec3d90839173e2db85ce87f30f5c1fc43ff87ae0ffa197c3b7065d097e122825e84b7091412d425d848a097220cc3d908310dd61da837485d30924174491987664ca21e3c3b3078d0fae1ea83ea917f00bc99543e787aa0f9a25bc3db096d0fee1eb83fa87fb0f5c1fe440187ae1002259c3db096512ee1ed84ba896b0f6c25a45878b72161a2c5c5b90b1511962de846490e322fc43848bd917e22f2458c8bf1161229645f88a490c322fc43041fb925207ea480c929120121a6494886891cf24a447348b79252246242fc92910bd005645b8014916b22dc45a4893916e224a426c8b71099210645b8840913b22dc44e4831923a20c2478c91d11e1212e48e884a91fb247447e495392aa254a472c95511c9241e4b4890692b725dc4ba491592ee2452455c977115524ce4c08932906b260441a49139302244a481c9811205238e4c088e291532604454495192a2256a488c9511221229e4a888a691db258447648db92c2236a459c961116522464b08890908f2584423490d92e22432475c97111d5223e4b8888e925b25bc496482592de209247ac96f11e91f5e4c487d692ff260c3eb4937930e1f5a49ac9850fad24ce4bf87d68bdb24cc2f64931926217b2497c92f0bd924b649685ec90ef24dc2f64875926a17b20fdc87503f521ce43981fa90e321dc0fd486d90e207ea41ac86d03f5005641a8014906320c400a482d905a0052415c82b00292096412801486ef0ed41bb4379876a0de22c6c5b90b1916262dc85888a5316ec294452b8b7614aa233c5bd08cd105e1ec841688370f6420d441587b2105225cc3db097117362db85cc8b9316dc2e445cb8b6e172a96ec22f25b951361dd944c87a3090c1e8541b8b86506aa28c3bd28a151961f19464a86f0d8ca1b53ff845a4ffaa0ac65928294fb637c93eca7170f549c553d1876a4f429e0c3d727814dc61e09370a6cb0ef49b242bf87820afa162c3c1058911e62e2847888530f8421444738b8a11ca238c5c508e111de2e2847686730efc19c433d877e0cf219fc3bf067d13361f184cc87130ef41c44383877a0e0a1c0c3bd070113561f184d4899f0f8c267440d87be10322a0c5c30a8114fe2e1853e8a7b170c29e4337877e0cda19dc3bf0675103e1ef840e88170f7c205440787be101a204c3df0811134e1f184d28a73170c29c453b8b8614ea1e5c3bb07950f361dd83cc87930eec1e453398d3a4ce22cdc5c10b3552561ef9494a8930d84a24545b87c6516a9c3c5c3270d4e461df9390a7ef03fc17393f7025d52de07a804b04d552d60bc94b3924621764b4885c8583099c1368623058121be43781faa96300bc1f654af825e52b6a0783eca957228c484c929121122864b488a0a9531a7c36654a7851e0e02a52c23901e9528e38594a187da527e464895ca3eb03fca3c5137a26e47d2a4ec235079d526e42b895ca933012c064826aa92f189c30f8778a92b014c314840e81930334064802287db0f541f654938be6006c1355449877e1cc40aa833aa5bb16dc40685cca363135c2688579230f46c426d84e909ca461a8d8d1b109c6137c8c451b1a36213ac96e51e5a3ca51245978345182951261a79448a3cb2d5c6498349185913461f184d0a26f524c89b84eb23c9)) (q (ReplayFast.packedGroup 6 0x64b085623807205b4031562180f2025ab0fd5fd077e0f04304860f04de011c6e4561d91922582b0dc3bd07825866334808d0531585e4848936ac2b195449656138cb21062b08c5f105ed583e07f96052c1b526c59b560b8aae35a2b02c5ff2c0958262a7855716052c3e5838aaf0a9a2c3ab03c5bd017e07eab02c6df1b51580e3f987e108f61b4c10a84771c5e384470b84570d7a2bf2afec3bf078218a4029826eabf3038404b4eb782e6018a758c60f07f13a5e35b86709d2714b4747c04908193a2e040865908353a1e03d93b09c83174c2bb4df98d7230d26d4c74709d21c2a42fc8a310be05e26c3c6ed0e3d33161de83bf17c3046437c82f69793174c2bf4327929219d2159c7e9077a1f841e083bb05660a7415582a71d0e3ac474983271d1e0c4c17c8eb70f8a3a2c3d5836f1856318c1638cc4864f0acc1538e93053a3a1c15583bd0fe61f841e083bb078a2f241838e8b06de317c61082c9059609f456e832719812f2674983c51d621fa43f987e107820eec75b87c50f5631bc61c82c9059609f45758d03064f36a407486d0856737e4afc8e4100562f247478be11d260ebc17f831905520a6c1d68e8b1d6e3ac4743860305663a5c192c6df01fe0ad4173889b01ee215c4ab812d06a61c2a15ac347068a57fa159c60301fe37e40158d87077a0ec41df83c1077657f40e581cf1d2e58046108c13180a30e41b98325064e0ad415987a52845580636f80ff2c020b9c44d80f710ae255ca08d411025958061a4834b2bff04b4a4d870a9d2f135c74b55fd80560efc1dd95f5174a2f0442483492706049a5f0ce8f1c8237e410a820304160f041dd838b03aa0f140f58ba5176a0b241658ab717ba127c0794bc9abf239046fc87e9077a080c10583c107760c2c18982f91d2607ac75b8e8b03aa57f45d28bc9176a0dbc1658e8717ba0a7ca3a8be11d6157f674983bd078257f414f8e8706de2e8c1638bb2abfb3adc74987e90fc20f0475887c50f562ef41638bb097c31eac5f055f9862e3a4c1828e8b06223a3c18e83bd0fc20efc3f783bb078a57e4afe9601053e3a1c1b78c8f06920d2c5a895ff198558067498e8f1d6e1fa43f083bf0fde0eec75887c50f56327c1a4834b16c63414affc1910ef557f618b8e93060a3a2c18e8eb70fd20ef43f083bb18420dbc743829f1d6257ee3e287ab187157e66fc821504060eec6d480ed01ba09f456055f78bfa4e3274bc4eb07e23a5aafac079013557ce1b794278caa509aaf8c36f05d157be30795ed80720ffaaf5c60f286157a62969452abcf1b9c08384b6abcb14241f855e38dbe1c2aa55d4ab0a5557863769464abbf0d9caeec13d033d576e1df83c12ba7011c1334495892a574aa05c499281556ee2a795baabb30ed43c289328def1bdcaec8d0d09022bd2aecc48308fa2bb237bcaf71a1e11fc69844cb8be2102c26585408de71bdc37955d78f0a1ec2aa9c0230192554aaeac2410942574e40e936e8eb317348278758aba3081c2cd55cf82ae0672ae6c7db0fd61b32ae5c23b0791572601b802900c6571e9f483e8aadb1ffcab655c590321deaae1c0c10186008aae0c06700450dde0d5878506ed56fe39c833eab7b1ca40a7832eab77052c3918528ab1f02b4ac755b98c662dc2adbc36510364f62aafc1ab0722557ca8b47d3924624944b389530eae1f4c35f48a5914a24aaadad33f00460bb419d42f185e20e12ad9c5430aae152c29c8b68ab63088c0d694d9a9b21732accc34d2b3156be1a695ad82921c9419755ab8a9e15546aa55a996da569ea128d22ab2356445b8558fa792563c062823f2b4e0d8c1d283c8ab4f1f7416195a5808e01baad1d59b187d56860b08540aa1f08a4a87559f845205f2aced59b1a4e155c5b4559b8a9615345b855998292562aacbc117022608625cecb9d0a962e3aacac13f03d5564e2a98d1cab2315445b3558f847e0e941e7558d802e01baac5c8050452155ca8755898752500aac3c1b9073e07aaac2c3bd03720862ac1c6a901a211daac0c8ab11715526aa483eaaaff1e242c5557d95f211fc688555faabe076aabdc0cd04c20b0a09bc137004551ee2db854d029651ec2e85579806e097aab2c6a92ac955de3c187b090b722ac42d5575aabe0762ab7c2292add55ce0b0853eaae3055c29f556f8aa655b62e694a70f5d55ae1969569914a1f5aa5cc7ff2971559e06482c2aacb03441615563923e173aab0c1bf043133563c2878319a9557e43488aeaabb2174436555ba9f60762aacc60107d5555e01b8611287d5556a7b87aeaaa70a449b45551876a22a441a837702860b8c19d554f90ae2222a8cc62900a610321cdc39b2a31531606894c4aa9b00b41f5954b812e213446555498c76551e41488c2aa8b4af48bc84eb2525550ea5385ccaa831a0c36855318446154c0919531168954fe0aa819eaa7b14541f8553b818203caa9cc12303ad54de48a8920a7d720749f5553590221a0c9dd5519aa360a3c1e781fd04025462a99c7e529f9240e481891f0ba1051e40f93fc828b051c0a282e72a2b226441641b7835654520dac1b5036e008aa8ac3912a29500e11f9402aa6352cc0bf552f909a253aa96c7330fed1bce37987f6aa5708d4a94c81f079d549e3ee82c2aa4b22ec49385d0aa4700b404d5521809201aaa8fc1ab071a076a34ac3910d29) (q (ReplayFast.packedGroup 6 0x18141838e3b055640aa7d0c3071f353df61f68f5fa73619c279ac73f29453b761c88c8e9da323249c54ec98caa19d41c894149c5f138c36e93969c2f0ac41e282da9c230ac416e4de78e921c2a430c86102f9378627083ec9b9f0ac46024dc98c1e00e431c806109020ff2570c03915c136f641493949b67183c6d7c6b70c71368e3078afc9b3b0184a22863895fb1af431c4ae188ae0ff221ac17102590aceb2082b315c22bf421a8e2f2bb600946f044358566576c5708afd086a0accafe8d9d004e00946f98e110622183c70082831e6a24f44a495f70caa194c70b4d9d85662b8457e8dd31b3a00ac6d195fd1b920f9421a8fa11ebe24f44a495f70caa36ca57ec43515c259041598de715fa00a401786051bc2587c6d1829d1b5e3e8435c86551db92bf66f3843515fa10ec6de4afdac8208541018f8f088603d457e4dbd9bce10d43369641056657f43f982150fc2080c6e78ed11ede36f46e44dcf8cda59043f982150fc2080c7ba8dcf1b7b110c3658ec901ea36f2768c43515c237b42238ec99d920a747684ded88ae4d449ae93549bcf576c159443595c20accaed8f7d1bce10d46e9cdd3005200947054dd39b8600b46ce44358566576cb2095fd0fe61f84220843527c61b4c6f68de11ba636726f6d641056657f40128dec9bcf38d40128de69efb000cb2082b32bfa3df42218437089e3fbc7ea901f1f6e115c9aa88d111b6106432c829d1dc13df615995db1efa00a41558de69efb0accb2095fd0fe608543f08f6f1f1e3e5421e844908f23dd47be84570da61af46874afdac823e3c57e84371fa12bf63f982b32bfa085420884790fc2590433686cd1f1e3ecc6f084431fd21aec22b80e515f9385e6fe961b1c2d3d7e3078f358bfa4e52784c60f0c71387670e894c9df7011cb184edd8c7254343384e1d909658826f6ce1d01ca580a6e9c2150fe611dc6e48dd31b9e1af4070845715f92d0e36980f30d7a038457e4ae196860ef41e082b3077e09a42f78267002e0a64aed96410fe61f845708ec51dba36bc6d980ad0556110c3668ed11b7b03946f64db3877a0f0415983bf04d217bc13380170532590476e95db1e1236bc10a82030d0a03b479a4ae195c23b2415983c1077e0ef413485ef04ce005c14c96112bb65904afe8215040603b4784868505523cd46e48dc31b6636f422084351df53cd61e083bb050237b4a1780e51c16110470e4f09842a080c07682110fe61f841df87ef07761b341568319062e0c2c0cd877912e238046db80dd1bd93b2615996112bb65904afe87f30fc202b415582a70d9a3b246e48dc31b6636f422184371df70dbc6e98dcf08ae2602764cec91de2110c6f680e51df53b261de844d1f2a3d0c14086b906de309a6f6c3c107760a04a164ae185665844aed9641077a1fcc3f08f8f1bc23c246f68e2f0886113c05682a70da63fa480f8f5f01ca1aec1b78ae09bdb590415995fd1f660f5cb088f092bb6378412383c1077e099c018807901ba58844218845104a20e407f80611e6a39e25a1c2b32bb60f94b2082b3168637b47648de11b46587c1f588c11196230c9af884d10523e8431c86b90d7a379c6e9829f085e11246d78dcf1b3a1964040809705a20a2a7d0c27f062236da764cded2c4a0a046f6962505660f94b208b4312c223144a488c31052232c42695fd2c923e847d38ec89f430accafe961b053e3e847db964d8ca64e327d3c2b3077e0f047d386390c1209a27d3c2b32bfa1ae435e8fb71f4e10bc2248fa11c220204b25c0dd012d59266f6962505660f94b208b4312c2230c41488cb10820f041dd80390c1e018431c964785a20b64632562585660f94b208b4312c223144a488cb108223049af95fd1f66589476e8e790072091c79a806101ba03947178fe9089210c480f8fd10caa225416886709e6b590413e83111e6937b615983e52c822d0c1de83bf0782591c13382692c22005c2f782991bda258446080f705023c2476e827d01fe3cd4189830b204a59247af4ded877a0f0415983bf04d217bc1338017053258441f29641168637846d98daf04fe03fc1f58db711820c4c18580f71bda36f4b24c6df2be1591e15983e52c822d0cafe96471bc2372430783eb118620a431c86b90d7a379c2228dd2ac8f0acc1f2964116860efc1e0896111962104b23803104cd591e1e083bb00c2591661682cd180d590e39f836aac830acc1df83c1287158fe080812cac7b4fa41f6563b80f201ec762961b1ee958e601483ed27d20182b1bc16528f1222e32c888b282958d614180291196230c420882900c60d34a185625abfa3eccaed8de1007200a410a820307820eecb0d8fd1053e407c32983eb119623144208949053a19c471780ed12de58925a1d6351f1e181c3029025203e0c4c5a1829f1db92d0eb1a8f8f0c0e4094afe8fb32bb6378401485dd1e6a378410883bd04060efc1dd830706320c747848f5f1cf2066c1b7816d01fe2d445a182e90686226c41f9626ac6b576c10883bd0406082c1df83c10bfa18042ff8f951f36370c1338269063a584415580170bde0c4c18c8e5f03363bc470581eb05323c647a1816d03aa3b141b78b18ac6722844365631832201aab17d37702f158b63df871eac57254438556298b1e13328fac4eb23e9589e01c8062ac4b03740305611877a0efc1e0826704d2) (ReplayFast.packedGroup 6 0x40a480086070dba137c03e4b1f963e39f2b4cd0291a4a1f7c2df87ed201e1ddc2749697970a152c5c0567b89ae140c2778f93200200bc30381010dba59ea5c9c5bf0b822e4469287df0fda403c3bb8b92963f112c2288f931c662ac42d685b10f8659fc7b081d5163d2ac62228fed08a2085c2df82050b8a2dec5cc847f01e62ac2b49c51b2d255a562e185c12ccd5a4e7da85c30b82171420384090bde005c21456918b861714807851b080e3ed25c9c54b172559ee0969679a9361c32b30c57d201d3496b3096791a4a1f7c2df85c30fda59ec282968f8ef215f2b3dd6792cf63e4c2e1966109ae349479b87df0fda403c3bf8b8d0e9640a4b41c51309f239f4800802f2d030404b3ac8bf1fdf3fbc4655661ad1e598422284391fda3f4cb418fed042e170c10285c501de019c2048fb508ae3422b30d67b1f265a3c719967909ae408cb3a842d1fa65a041ea94191196213401685bf0b8a5984ad056758fe21f7cb3a568f8fe21f7c22384512ce95a2607f8f0aad0f0fc47c95679ad1216fc2e1967b1f2659fc73e966d2002136480785772cf63e4cb44967f1cfa59b480084d9201e59e4223968703225a3610b85bf040a171407684a2acf35a24b3d8f932cfe39f43f887df0b7e1704b3c86cb0d025a2e09d85b2acf71fc43ef843f089659d67f686cb2cea59eab44c5c31a295a1e3f887df088a1b32692cd250fe21f7c34286ccad0b503c094490d921a230ab41c5bf0b8a170c5788d2308fe3422b40c7f10fbe1b32b3fc4eb09c240a4b3ed67320014de60d69378accb017c04a883b908e20ea692d6650b8634941b185c32cfa0b5461f567d8b86337ab3dc5bf0b86348ab3cc5bf0b86348c7f696758b861714b3a85c31a4959de01b934eaceb11f468456658b862da2b30c0d30945569e39f85bf0b86155cad353438562097249fd675063a24fa704c4d709b259b4713493facea59947168e330c0238fc27287472686528cb30893f1c114d0e2e185c10dae1b747138fd1821e135249fc6011fa20c147018dff04fe1b7c9a1870b12a224fab3ad6651c5a38cc3008df7005e139c1f688c71186254441496751c7e1d1c9a1827f1c06581417c8dfeaceb38ccb328df7005e180471684e707da230c4149675268609fcb3856759c5a1d44b38c3131c0559be2e185c101f2040407f8e271bfe1be426a566d8b861704b3656659c665994704860104261f7c10287ed2cde00a40178da11bee3f440c8831d060a380c1e68779067625c2b37ce332cde1804b388e032cea0fb4461882926861cfc3a48e3f063a0c1c6fb8dff01fe51e40b2850528bd59d63ef87ed09ae59d46fb967728be0c743bc5677acea37dc26b85c30b820c7409a8e3f099e137c713567589ae13ac2708e3f1c4e59ce376945aace3599470486011fa159beb328e090c0209fc7e88e02acdb043c2674fd186220c4c17c8df71c7e37fc01784eb0dbe03fc1f688c11196231c07b88591fa159ae7138dff2ccf0f8c9f65665acca09fcb33566986420b9ab32d6610c020fac461882926865994b33c30b1c0559963a483191c7d598e70a94951bf5598601783171bed57ae0248408a68718042e185c52bd63854a4a93431bf5597e3cd81c5070d2d461c9839116a15976303895712ba03dc464810b07d93df632986051ef91b96372878505d1596e11d836927b151462db8703159e413c3aa43a187425142b2cc8170efd595e30084a30d5a0f9caa3d5470c715956300875104f218eab04c281272953ae0fe94ea961f58245874da98bfe36a2b29c04104b9594632386490d3a4fc2b27c7750c91592630f935caad7097412f86910e4a55aab20c12f2c634e0c424562b91ea213a47ec8fd1135589600683fea75b4eb474b561f8e8e1562b08c1d52711581e3a38634ac0701d40fd55fd81be0272af8c0dd2b4301ec04b550d8ee61fda0ddc1bb0b3552862bf872f0aed50b603d942ca85f183c01c83fca85b194c20c4ae18c1e2b829f1ce2f03aa257442b9388a6bb0cc413653558c2255e29a8c60f0c754d2e329901fac5617b27f7c85902593fa639d95a09fab01ec329934b08313f464a88fb785d224747d9c3910e193e9e1e38ed50ea932466488ec4915b1d5c4b388ac9f43259c4334f6b820e1b9c25c4f558562225279cd607126d0a2615882889e2b05bc0314ee780220ba2770c6550ce93b5645e896c9da3250446483e69d8325444a54e578dce57c2723c5dd07d938ee174889d10ed388e1588bb299230ac4159407da9421c3201dc24500fa00ec00a4c8f877a0efc1dd8c8f19220e4c5df4e17904a213a6fec2711c2d37ce768894d0ce90ad66fe83051f42331417f82f91c760ad478c8e4f1e563b5478a42b59c760bfc6fe8307060a3e8466282b51c163d0c14e8e011d890ad615a8df31cae0a747008e46856b1f8433687e90f8a388c15a8ed51c090ad615983bb053a0ad476087ab04e20f1461c42b582021b74275802f05660f041dd827105623b8415a8c049dc30efc1e08c009dab38bc768895c9c47388c7aa829d1c023b5271dc2f905fe0c1c71d8f6b1e7a0a747008ee69c6b05b4a3c4dfd9bfa38d417c8f3905fe3d9414e8ee11c030f14159827107820eec6e74dfd855637f417c8e009bfb0bfc14f8dfd05660f041dd8e0504e20ac41e28c049f433e8430386031c160aac7ca4fa19f42)))) (q (q (ReplayFast.packedGroup 6 0x3ed4a4a80491d5e4fcc1228609125958fe28e84811f2618144e58fd30ca60f642e185c50052258446088cd0832115c7da94951d5e09149cec03710494e4e9bf89cb1fa617142098d06a6ff12047c9967f10e639f418e90288a2b14744e58fd309023e4c3298d250b7e17042238e3300f600b428a85b303924e4cb3f8e7d2cda4004253937f08354e4e2df85c10a2a16cc0e484811f26111c719802d13963f4c03d851d07de232c426809a8a2b12047c984471c6600b44e58fd30a3a1814329879f0a2a1f048148873273a0fba439c4eb09be21cc73e45158f3e12047c9802d13963f4c03d851d0c0a194c3368d250fce1f7c3e296730cea40044a2894d119a232420d84a707dd1206226843f0fe2147433687df0d963fb47f790011a4a1454253939313963f4c10b85bf040a1714b1f8d3f1ac2115c2408fb52cf62bfab1fc7f10a3a19b43ef86cb1fda3fbc8008d250a2a129c9c989cb1fa6085c102963f08ae11f423f8fb5160259ee5ce80eeac7f17146834515a7263fbc800851520521474336807d0fbe1fb4b1f84e309b639f43e1900eac7f10fc292c5c50b8234f42df8d5b0fe21f7c7f686cb0a494e4e28185111fde400403e8d2504260814807819d265b146c5ce8fb49fdf13dc1f84d5d89fa59ca5cec5c30b8a57aa5ccc505201d2e4e9c988c6972303fc096452588fa357228ec51d1c661144811451da046149428e451580fa349410985c3040a17141f884fd0a121454800900f033a146caf58fb48a4b2e442928e7d00561efc5c984d709f214148009681201d2e4e01585bf0b8216ccb3f81c9139a04c2292c7bf00fa16fc2e085132d15147681190290a3a1494b3690010dba01f42df85c108963e4c016860709be0fb446389510e1a1e7cb4547c383261de4a4245258a3a04f403e40bd8b8a170c692851b1f6a5254757824513963f4c1ec80bc8a3b40a42e185c11cfa00ac5cc87c30a3a0f8c9f684f71e163e4c07f85248a3b40a473e8b9900564004080851c8f8739f40158b9d20021f0c9c188c717251f0e0808b99005616fc2e081292c2207247b087c30b652e765cc85c30b82133c07c851d889614725ccc4eb17212e56277963f20012e4e9c58b9188963e4a5c3c4ff2cd92ac627883f09397272c8008ab1170739f459fc4fb2cd92ac659f8ab1087638cc01585c30b820f844e5900127da3c2c07f85c507aa2e1c214801d1706133a5c3c3d5087638cc01585c30b820f844e5900127da3c2c07f85f528b62e0e26b8fef2831272e4e5843b1c65272e03e89cb1cfa10e48118b7f1dbe19541ed8d251706079c5c3879f0f8240a430184330cea3e4c4a684df119250625c3cb7f1dbe19541ed82470b7e170c2e085c50b66135c28885070a263e4c80790290c0a506428d86dd11823ed44968609080d2e0e8118b7f1dbe19547b08b871706135c28885131f2640a4a0c939b26b12e1e3f387df063a1f125c1c5bf0b825a2a5bfc5c10b8a2dee046866908512de63e085b296eb232c42695f89397272c59fc439204527369c188c707d1272e4e589cd156310cc7c949cd805604041ed84e12d0a50624e5cd250b7e17040e481d51ec2272c81487c10b6614144e649cb8056040427189ca939b5a4c80749cb886614762928f9280fb01f4807851d09ae141c28184ef0a0a39f47c990012052239608087cb805e14967f7938a88c3149c292846108be508a28ec07d201e0c362df85c30aed01f63e588e52cfa01f469287cb13961e0c47286fd0b7e17043cf85b31b321fc410b85c3040a08342da85c50a3614747da9495094e2e045ba87ff139a0c340f5838b0f5e25cc499869705862cfa186c7f10fbe111c2288fed0d960c324e6c7ed0a861f7c3e58ab10efe0c5447249cb8b7e17045c8854516fd23963e585430fbe1fb4b4c87771cfa2ac4439d66d20011f2e2a18d250b8617143e583dd0a22143c27b844d089610cc73e90291726400471990231fa623941ed84af0a3600ac03d86530c063ed4a4a840708123abc3048031048a50fa3e5c4d70a8634943ef87ed1f261f2c8148b930eee181c439854b13920f9c46389510e1623962e185c1095a1b7c80093ed1e1521ce7c987cb2052181c3f685430fbe1ddc26b85bf0b8617044e28b970e963cdc1888e7d0a2e51e49f696888f973e4c26b9682817b2094018840880fb01f481187f10fbe171405e847b0d961f2c35d8b788f9716fc5b6847d16dd0c362df85c517022dd423e8b82817b02f41868e7d00fa408c7f6842d088e10fc7e98e331f2600ac302967f07da23144a4936a8a3f10fc7c940bd861a39f403e90231a4a36642df85b50b82171426b85ad0b5e2e544e589cd16f62e6459281ad04462e1c28784f90a0a3e4c800900f005e0fbc080851b0a3e230405d883510e6247c47280bd08ce1f2c2e740bd8b7e2e642e28b7b0fe21f7c23d847d0d962e6a05dc0bb017a20925c3c5ad061a39f43ef87ed20522e1cb3d8776970f16fc5cc85c3173a59ec8074b1f92ce1d5a186c7df0b7e170c3f6830d0b5a141c2898b99201e1ddc5ce430d80fa34942e0966d20020c345ca84a7170d0c36b36900115621c641864ab19a4a16fc2e185c10af2403c9969696861b59b480087e70fbe16fc2e187ed20521f141868f370ef215e480784db0e962e1203ecb1f089611445588f931c6616b43df802d2cda) (ReplayFast.packedGroup 6 0x119e5ce8da6829b00b430085c50b86399ca4a8e45048a01ec1ec932d1b0616d413d803708ce0fac74288c1118659cc9a388cd104a20a4739825f08360534083863b0c7258d432b88032ad5239e73388e71cc62bce5ce8da70122004c3f882170fbe08142e0843f089639bc0778e810d96037c35b8b0a91cf004c4738e770b8a170c73394951c8a01ec9968601005a0fac46088c3119a23d4414841b2caa179c3298e531d022bcc26b8d5f1d0a13e473984b9020e0bf47264d5f802639dc3ef87ed0b821bf43a387771a592bce73b80130fbe16fc3f685c10b661efc74287770e8e13946af48e78b8a170c73394951c8a01ec9968d830b7e16d42e08b9d1b4e00944738e6308ce18041f58e851182141446685b308361efc81448e7887e2bca233c5ff006e09ec012807b07d6230446588c3268e2334420882904be097420d841700c218ec31c8725017e1a3432b80df0e8a239c233532d8b861714308860f1c8a413ea4a8e66a053194c7404af38122085c10285c11cde40a47338b9d15e6369a814c5c10b8a115c6854af381de037c5795023a0461d243a38f32a04740743a88f40a01f170c2e286110c1e3a84a4a8fa4a00312bc1fa88249fdb0c147894fd18b7e170c2be4fb58b861714308860f1f273a6ca4a8f729ec30c1477a4f378072183c30085bf0b8a595c06996389e17170c2e28eab292a3ec276fc3111e8139f62e185c51d7652547e04e338b8617047e847c38e8e528a186c7df0fda1f0c1864b998b7e170c439c1910aed1b96016809b109a232c1f54515905218d2009c8731c661b9428a80130a26141473e900f02e23cdc5cc81d5061e3d825ccc6e50a2a144c73e84f9200204047f68f9310e638cc01684d7105f20bc1f448738a2a1b944398b989bcb259c49a48738a2a004c37285131cfa05c479b8edf118223d417e85150dca144c73e84f92002040426b8f0b1bca21ca76fcfed1f26145437285131cfa00bc26b83e89bcb1b9428a84f920023c2c37382490a260834109811b002639f40b78de51fda3e4c01783d509ae146c2288fb520460f7c024860527e60fb430488c1004624b404286551dbd3fb6372850f0a293f4e7e985bf0b8635642a68d629fa716fc2e18f6b8aae56aa372d6870a2a1b94b3f831d1cf92e56020861707f921ce37384b68dcb004c0b285bf0b8615dc68a8d190a9a403a28fc6dd2cf24e2228ac51f0a2a11347c9451f8a2a3e4c372851f10e6403c3f687df0eee2e542198fd2972b2e747da8013172a400428d8f6b08ae10fc7f64f6b8b861714ad38d46972b004c2e185c509ee10fc7f684571a86153c69d4873802605942df85c30a0615da28fc8730a2a147a439c8731bca38cc28a8f930dca004c10b82051fda03bc06f8b950a061444807816f1cf92e563f887df0b7e2bfc23e844b0d962c025c1c5c30b8213dc267945b003217c49f948738a2a3e4c21f8de51c66085c10285c51fda03bc06f8aec8dcb40a400981650b7e170c26b88731cfa13a4372487389ae40a400981650b7e170c5c3900109b61b962bb900e8a2b40a428a84d710e5145628a802f1cfa1b945c14327864e2562372c6e5201e004c0b287df0b7e170c3f683412d1d1b9628a802f1cfa40a430383e7118e25443728f370e961c2c36f83051e151b9601783111cf91456814860707da231c4a885150dba1c2c8148515172a1b926ccc2291aef20142e68d25a09e1d5a5cac5bf0b86004c0b2873f0dba181c1f688c111ea040425b854f2cc11b96814801302ca39f4372873f0a4a403c3a58b8386223cda48bc03d10491b9681485150dba500228ac5152052181c1f688c712a2230407b88cb002636642e185b50b8240041f193ed1e162e0c28ec6df10b2181c1ea891d01fe1c34385821d035a1b9417482e70b120e440a489171236228445888712b5e00eca8b4515a052181c1f685150a3a40025c8c4f52cd9272e2df85c30b822e4228ed0290b8617041f193ed1e161b7c46389511196216430380130b7e14743cf89cb09de403c3858b918a9e582a4e5c5c30b820f8c9f68f0b0b7e59b42d98e7d0392247228ed0290b8617041f193ed1e161b7c3864515a052181c1f688c111ea1b747b584b309723c2c0808e7d0a2a40a400981650fbe1fb41a087790a3a153480785258a0e517a28ec5bf0b82356c6bb85070e96403a28ace7d05f63cda240c14b045215343ff94b50b9902f639f857c80fb235c1f740138a2a004c80084fb172239f2009c9cb1fa601f400985251182145428e84811f26181432983d91a4a02f473e85070a2640a436e892d0c125a4205ec07d0022000c29288cb10b2145426b812c80fb145403e8213040a02f473e8b9120022e54282900f265a06725cac525119621642408f93017a39f4017851509ae2e445ca8516972312047c9802f0a4a232c42c851509ae170c2e083e327da2e44785532da65a349205ec9cb1fa6147432984811f26149446088cd0836145430283d91a4a13ec2839001201e12bc256851b017a3ed40038029125a3794304804927e5149628a84d70a3a12047c9860507cd145628e84811f26181433685c30b8214547f6937f0a4a4e4cb1f90012cda133c73e967b81f251e2b1fc51d09023e4c3028d25095e12b4b1f8de52cf623041f3567b8a3a12047c9860513963f4c32983d90b861714466841908ae)) (q (ReplayFast.packedGroup 6 0x398ca0c88c512923a5c2168e6e895b13e4b394009802605342fe800716fe12bc59f800914ea004c003814d095e00243828b3f16fe12b43e184d91dad1f0e5bf831d1dd617f401687c2895b004c0a685fd005a001c257870507d623144a488cb109a23049af83d50012150c3ef85b50fda170412380790caa0c742569427012e4e7cafa8671125a1ddc1da836d19aa06ac1c8821f0d5e1ad430681d910d61f5a004cb3f0bce00245bc86dd0dce0c747f64b798bfa00b41f588c512923a5c2168fe28e0b2cfc5bf870500122e0c76b8b791ff92e0e5bf86dd063a40745bc8eea80132cfc0048f868e0b2cfc2fe8b7f0e0a29d67638fb51f0e091c32a83db275a10b47c0470596fe2e0c76d87050a0e1cfca2f81931d7e1d2453a4b8387aa2cfc2fe82470caa2de47fe831d203a137ca0c88c1125a18443078f0a96f300b42fe850716170fac579c65500f200b458547058bfa3b6c2838a75167e3b5c1ea85bf0b82137ca0c88c712a21c143cf87ab0b66079c7614a75863a3baa415c6dd29165062256c655048e17f41ea83eb1182231449689490c5e19c20a6c0131d02053430085ff1f3254f4817414d800e053401684ac829b004c0a68006895b10cc7cc430d86220c34385414d88663a047cc814d200a0c7481786dd09be0c44a51830d8e923cea0a6cb872cda2e447198f9909ae140480a86d70c0200b43e1902e80131b9c36e8ef506123e7a003c14d167e004c1868007001200b4256844b1ef23e1c7da8a751056135c28985071f3e3e2c2ff86dd0e8e0a7c7638659203d20ae59f844b1f0e004c2228091042e08147c080f30d7a2bca256c0130fe21f7c3668025005a2cfc41584ad1f923e1c6ec8b9d087e3eb46f68fe2895b12bc2fe802d0012000c00385c31ef23ed432986b9271a2514466892d08361b7425684a91f3e144c6ab4af381c229fe2e185c115e520ae7cc84af8a220fc2186c14d167e004c3f887df0fda12bc41586fd14fe1b3480286dd061a40543bb874709b62de47cc8511087e359c35e8ff296f31d1c2ff94a2861b141c1864a7f829a112c009882b0bfe2cfc53a8a7f1ef23e1c7da83d90dba0c5c7a3829f1d8e091c445836f1ec12d0e08382e894ff004c2ff87f10fce085c3ef8205041a0c5c14f83cf26d20e1c5a18b7907da29fc465884d088a025c0708f5296f31bf459f84d709be13941868ffc96eb115c5ca4a7f802617fc59f83ed1196231c4268951012e29fc07086dd088a3f8a5a1c07b00f23b3a53fc09701363ecc386839319820b4462f4a758fbe1fc422286d29057053425785e9170620ac225831d1f3d20ae03d80130c020c742228ff916ea0faa2f4c31d205d12be0a680130fe21f7c33686cd0bd212bc26b85110a263f7c5a18f9e895f2cfc5c1882b0d7212ba415c6530bfa16fc2e2938d129a212cad080d301c2128c7f144af8ca601ec1ec85fd0b7e170c2e0938d16f225144a68949119a212ca16841b2b42026c07081c90b661e7c53f83ed14ea355c25684af20024eac41586091f6a00c49f9843f1f5529fe2fe85c3094e12a453f93ab0c22183c18e8e7c97070c747ef45e98fe21f7c33686cd002617f40a68b3f0bd22e0c7e4900f07b61b7435c8d5f087e3de426f83ed14ea2304462892d129219543398ecf0f560a6c7a74d5f8122085c2e182050b823f1407980e115e52e0e00985fd167e2de41f8865300f60f643f887df0cda1b3400985fd0b860fac7c38fb50dba1ae49c68945119a24b420d8a75094e29fa5bcc65300f62c2e2df85c1119623144268b0a8bd3004c0a684d70a22141c5bc85fd0bc217a43298f791f9e1ae4a0c87470a2a230a5bcc14d0a22135c00985fd167e2de47e48f7907b61ae47af941896f31fb437e87df029a141c3bb851109ae1fc433686cd00262cfc1ec8b430bfa3e1c7da8f8b0dba1d1c9c686b9128a2a5c4964b438d723df2585c949013619d4582c1c90f3e16ca580c611006e09ec12e4afd8dba1eaca274af396022c2c2538b048f03079c2df85c10a262de2187c3231d350536735814d061e39bc22b8e6f0122004c3f882170fbe08142e28b42861f0c3c731802d002618041f588c512921114b268e808caf092449686e70dbe39cc27c8e84896316fc2e181990af90c3e21f80130fe21f7c2e28e6f08ae112c74086cb0d6e343a0a6ce6b0026399c0a6830f1cc612c42258e80896317142e194951c8a2e746d3803704f600945c18e73048a01ec1ec932d0bfa194c23389391b5e10fc7374467904a12c4496430f9cd605342e285c31cce5254722824500f60f64009932d012216fc102820d0b821804016865707d623242338e810ca61e0443a879f0dae16cca2d81eb1ce612a41874467805a18041f588cb109a16fc2e08af30b660724222809508ce39ba579c601005a0fac4618829265a17142e194951c8a09d431d873f0f7e3a143a38e77088a2e74a2f8e6f1b4e059406f96768f0323144a486010ca61e0232bce6b005a004c30084d707da232c4268e6707ca17142e194951c8a01ec04885bf0cae3a0422980971efa239e06986ad0945195e4618829265a1114737827515f90c3e73580130b8a170c73394951c8a0914996802d0c020fb446483d910ea23144a488c310521ae433786350c721bfc13c8e85061e394a233c0df08cd053647385af1cce2bcc7318013029a) (q (ReplayFast.packedGroup 6 0x3fc5b08d0f0df22c2a53fcb9d1d3a011c53f82130fbe08143f68313060e0c6457983cd06763d2413387f5042e1f7c316827f078a0b0414f8fbb295237e25b0c5c30b8203e408084d51a1d29fe5ce8e9d008e39f45b08af30c5a145474e82f9161603fc36f8b8514fe3c2cb02895712b203dc4a482e917220dbc7654b618c5a145408e8e9d1cfa17fc3ef87ed06821d243bc8e33063e5a5468783db0dba138c385895712b225245b04e338fea085c10987ed05fe0a6c5cac33b05812d863a4862d0a2a04742848205041a3d245c88ecb16c2195c0f582ab1f752e465bf829f1f4a3eec329935896c33d2410283410fbe0f343f3820d070e09fc5b044358202137421a4b7982ca01ba585c5c30b8a2c2a54bcb4d0aed29fe0cc95a4921309b41ad835d0af11426308860f0a123ed454b8f0b0a062e54284c60f0c22335428484d7114713ac2708e7d2ce6343a284ccd50c1e184454b8f0b0a120d0430685d90bc6170c2e28a7f1cfa1db44849495173a2e0c45182fd1d19242666a802f0bb214243078611152e3c2c53f8e7d0eda0fb446080f7068218342f186091d3a2de4a2e8b8311460bf477b48a3805e0fb446088f501ee3c2c2df85c301fe51e4173816502ce0cbc2bc88a309e62424687852b096d2de619083311dee03fc1734a7f99aa00bc30786110a12183430585d90bc618242e185c529461d1453f802f07da231c4a8870d29462de42e185b50b8a52545c889351142360c6e6c2f91ded360e01783ed118203dc07f82e72b5e51e25c8c5c50b8652543d18b8586163d225bcc5c30b8a363ca4a8d84952f183c308862d16f2360c73e8a971f6a373428a4a978c5a1454719860f0c22360c73e87470a861fb431687df0eee2de42848609023a2a5c5c884f717092e461098205033a0d6c5c84a979c720f74719860f0c22360c73e874716f217642f1870b12ba215c30487f10fce1fb468786fb020204b40158a970bf60a7415584370cd538e617c85089c67142430786110c1233540b78e3317062e7474e804726b938ce30786111b0639f43a38b790bb2178c385895701ee18240b78b83173a3a7477b945d01fe59a26e6c7470bb2178c9f34dad907221426c1c3130a11359e46289490cdd357e38c85b296f3183c30884d71abe39f4b398b791a1e13647da4d5f8c5a13a428a4b7989ae183c308862d2ce6343c26e8007089a2a5a284c62d0a121452585cef7292a3a32284c213040a142408e819f0c1e18447858af302e21fb431687df0efe1d445b845098c22183c57985bf0b862c2cb4a8b791706335408e8027169a343c08085089a1f170c2e28ea7292a3eb266ac62d0a292de63ef85bf0b861fb43168b792d1e2de45c3c5bf0b8615f438d857696f32c2cb4a860f173a3eb45bc932d1a1e2e1c080861115e617640b2812d2706215c463895d1abe39f4af28cd49abf17642f18de69a1f135c2708b9587e23ed25bcc19116f12e1e308860f173a3a74023862d0a2a00ac54b80ad00d92c2e308860f0c12084c3f6833b170e4cb45858e9d172a009ca2e8dcc972b18443078b0b1d3a084c3f6833b0c1251745c38b95265a183c3088af316163bdc07f85bf0b862e0c284c57702da183c30885d90bc6135c71a812d1f6a215c284895d1bce39f2585c609161533561f68fb4972b084c3f6833b0c1e18443048b4d17232e74a2e8e9c970f18b4186c11d06192e0e2e185c51b9a52546d64b798b7e170c5bc850d0aed2de631687df0b7e170c3f6968e9617170c2e2840695e7170c2e28f21292a3a4254bc5c30b8a598a53fc4071d39299e1238f54927f209cb12492f927e383a43ac6b70cdd1f0e7358b7f1c91145600987c3061a4cb428a84ad089a39cc731860108a23a0421d8e6b0ca60f6c18c83071cb6393412486e7020e38ec1b7829d1c9114561868e85061a29fc00985ff265a1f0c3f887df0876113422884471cd6398c74086cb1cde0f6432986b714ce24bc43a851494cf170c2e2824514ce391422b904e90eb24c443a8949119219bc38183e694ff170c2e086dd0dbe1ad673996671c990c363e1845100261f0c53f8311167e2a5c18e86b5200a40bc26f86dd07ce231c4a8830c8d6b1f0c22383110fe21f7c36581e50fda1de457987df0fda1de40038013204616fc2e08d3717da34cc69686b50d6e4de2579c50729092a5e3f887df088e1b2c226843b002629fc59f87ed1f323ed478e8f871ef23e0435b83db0ca60c743bc8f9f0e921b7454b892d127218d253fc5fd0c0211347cc4a758d6e115c68747c3800e37dc18887c29057194c4964525832214923e1ce030f8638e400987f10fbe1fb413f86cd0d720c743bc8e3f0e92315a3e1c93f0896383a32bc2470bfa5852004c1070dce38ea003c007087200220a6c0e12c4100260038b7f002605342fe8009265a392412386550cae39dc3e184d709de14142818e731d0a398c1ed882a8f872dfc72485fd0866398c0168b0a8e0b1adc06f8a7e8caf00240a6800700261c1474287470a862dfc7248655048e4cb42fe83e10f86135c32b84f71ce60f6c36e901e8caf135c2e185c11cc6145c1ea941927da230432b8e4c8f872dfc72485fd0866398c0168af309ca0fb2382c00716fe00247248013029a17f42568e730e0a10cc731802d09b22bcc1f64705895a39cc1ed8b7f1c9219542fe84d70a1e) (ReplayFast.packedGroup 6 0x170437684d48253003c094804716f1161e0b28c1c8a470c1c78243f59a2a153468c4129895a04a408e803f040a084c0ce88a309e60a0c300802f07da230c41488cb1082230447a88270b7e170c291816f1bb2146c08083f51a45148e413802f0506180401f88a31bbe0a0479b8dc91fcd0fd611483f30a1216d43f695b302de153431a8dd91b020fe425b868b08fa202437086e31266558a094c11d007e0814109819d114613cc1418601005e0fb4465884110b223042df85c30b8217145b48b6716d62d945b689b90e9a04a40808ffd0e36566a094c3f507ae04a405d8825044606b420985231bbe0a04b1345238b6a148c28d8d912702161a3a6c5c10b861bb4b3d84d489e700fc45182130b8608147c58cd5023a13cc6e3819d02de2da428d874c89e713cc3a6c4ad1f0d13ce66a811d1d3a003a01fd5e50c5a1454141811d09e600fc5c8800f11463e1c0808e9d1b8e009c1898f1d02da588c41e9383025913ce01f8b91001e0c74af28f871d3a0a046e3403f807e13cc3c38319149618043168515050600bc08083ed1182232c07b88590fea0c1c777874d1bfd292e18c8787068213cc01f86011722003c3f88213041a1fb43168515023a0a0c017810114960fb446588591cfa37043a68da0949700a44518601050658f4b1147f582021b9ca3c834905cd1e1e01f967109e61804316800700560a0c08083ed1196216418983191e2e1d360ea812e89e700fc5c88e270c5a001c015860105060fb4465885900560c641838f591e0207549e1403f91462e4401f8cd5050600bc279860107da230c414850904fe18e46d186b91fc6112480244f3914600fc66a802f05062e44796876d09e612c46ec44f38c020fb446188291196210446088270a12582414090051b9211247f1403f807e18043168515050600bc08083ed118203dc183831905560a747878f691cae3b9201fc313007d0a8e40295b0807f00fc13f800f0fea085c10987ed050236ec0238307053a2e5201fc6010a1218b428a8283005e0fb46de88c2801f18b428a82a31d76003c141874d1d3618b47aa860107da232c42c8f5f007e3aac2df85c128f204bc0b281c91abe517a151c00f05061d3474d862d1eaa18041f688c712a213cc7538f5f007e3aac36e94790e16059471c400f801e3ad414188a30e9a3a6c3168f550c020fb446084f31d4e00fc75585051d761b743c38ea1119621644668451088a37ec752961100f6115c74a84190cb20a8c744400f89e63a9c14188a30e9a3a6c3168f550c020fb4460803f1d56141475d86dd0f0e3a844658859104e0f5c2848653125a003c12489291d1a115c75284471bf6584417f8e948f0f228c1eb850916fe10e474486571d691d3601f8eab0abf140c1f844f3850600fc755862d15623a6c3008f5515623a6c2e185c107c64fb47468f5f0b7e157c2798ebb0dbe2c2ca3c455f95623a6c2e185bf0aea59cca2d873f1d761b5ca51403f8c5a00fc74d8af30a2900fe31685150c5a3d5430083e51146150c6c283d70a1216fc2e185b50b8a047414183ed1182232c463882711ea21644a889111ebe3b2c753851b096e12d45258d151a12348c1ff86e70dc21e1c05d803f1d1a157c28b817105fa3a422afc1290abe1d340d6822303f620d449b891f08b6173a765c5c30b820f8c9f684ad1d953d7e2e185c1020203fc75396671d193d5601785149e9300041f64ecb9d1a581475d4af38506228c2a187df0b861fb43168ec30eee2bcc68e8d2709ee146c7534ec38a1e0fc2579cebb0e8e3aaa484c5bf0b861db40cc8578850729fc3168ec30506135c08e85bf0b8617045798ecb09d6139ca398ebb203a133c484945a9d97135c2df85c30b823a6c7cf8f8709d2133ca2d8f8b121300642f8890895e7135c10985c30fda17045798e9b1f0e0f8c9f684cf28b60cec00c85f104d92bce26b811d0426170c3f685c109d6139ca398ebb203a0f8c9f6945b15e60cec2f8945c85073b0c53f84d7023a228c3f88213041a1fb4b398f871d4e180401784e71ffa0c4c1418e7d808e39f2141cf2d023a37645a682829d8729fc26b811d09c2138c26e8e9b1f3e3e2c74e8313023a2a5e2df85c3152d0a0ea2f828302da1cfca234e9d894a1fc4109820d0fda011c1898e7d860e0cec08d94672aa6099a71ac33b079a25c25c2c0272c452d860f587c50b652bce3ef85bf0b861fb45a687790af129fe26b83f09147228c3008df907e2228c2ff8e7d0c02143c6fc48a391462bcc53f85031e1529fe5b08e7d0c5a145453f8b83023a084c3ef82050fda150c0b78747033a1ddc5b84b6195e6143c4514b0b82ca02f4a514af39bf20f5445184d714fe2e0c4c188c712a218b428a8b61023a3a7473e8ec31a1e145c2a18b85161651e453f8b830c5a14540b682f915e52e161ea8983118223d407b8e3528f2059c5c24ec38c5a14542e185c107c64fb42778b0b2c0a3c2a74ecdf91146135c53f8b830c5a145474e816d06262bca74ecb6128f1228e31685151d3a0fc44518df89d3b0fc43168515023a29fc5c18213040a37e474e83d514fe2e0c4c188c3105214242df85c31d8615e439f828128613b0e316851516c258da74ecf0b033a05bc5b34e9786ce15da71cc73f28bd38ce39f81650af937e62e185c51f252e462799672970b1b9c17384b72b7a1ca4a554b618202))))) (q (q (q (ReplayFast.packedGroup 6 0x2df2b6cc2070675427684e8d32adaf14142778e9ca9bf0d34a6f562582461ffc2a99624ad8707fcb615337a66e575aa43c5b7290e2d12b6ac1ad27095b4e49081f110ca075ab17d62f0ead5b4695d85d3255d537e3fd821d0aaa048c38196c6a97b1e0ca5e4a1785e6537a4dbc9b7069a285ab67c3670ef55b362b995d4ad97186432356c9826a066ab60d6c103415a9e31696a6ad230d6cb484ed584420e4c4b48ed52d615b1e0a487252d255b160ff853c82bb0cec19c815d04d503d610780f4ad87083c079469b8d361922b60c1570ae95afe1c79524865b08a41965625843a1734491892110ba2194b128178ad7b57643c2839112e61ebab5dc5bb29921e0c48ac91512fd5ae617f87c4aaeb0ddc1c881ab2ae95ade30c86429abf1a946af56b58ae21deab59c2f307095ac63fd87030ea95abe18987c48e2f1f943f584bf0e2e1beaa1bc30b286d5ab629e853902be102ab55c3e307be14e2b54c35b2a015a9e1a38b1ead230bbca8056838452155cb48968312455a963c481b30b115a8e9a0853e82b714fc0ad8538ad43127c367569f8b36081c2a0569d84520524a5a54f78f5e53dc0ec569b8e4a305a455c8ab10dd0dd63c28374aa87550caeb559386a6564ab4cc14b2d2f1ffca8754b7a9de52dab49d62f0ea95a462ab88050ba15a3e24d86cea96b52d42e5568985d64e42b43c161067d54ae1d3952aad07052442e896702fa0a0458f567f80b65662a44d4890b9d59f60a58c16ab7b08a41128ac6aad30edc39495692b7959ee1c993d282b7056c26954d58292543a042c1490109246640694d5123114ae391852aacef05240bc4f09aade3c22b39c37b043159c62ab8ce6acdb1c941a68756aabb55740bc5669822a0862b31c7a1126559862bf84bd0af9596e30b8400acaf07140de84d2acab039457b565382c20cf2b26c6172ca5227e44f95bcac7f0d94ab5563984420e4c4b45637922a22e20f6c241093a03ca0bfc7750c9505ee0bf81ed02f558960f881d8ac471cfc3255473a7d2014ca394ed19da250c2ad5c00107d54a1e30b80412b56097293bc57f0afa13bc2a051d7a50e49e435c9276a0f30d545af5055a3ae41e413a9054a3af0a0413991d698372cd461a8345183558460228540a7d3014c1354065a7d20192b05cb6f10f334dc2ab8d308c73184458088790c7158261e38ed50ead564684e9590a35758248d54d819b02358a987d30f0d724c42b04c6bd0d7646fa8d5d1ad0d7246aaafec7fb2bd31c940a49422abc3011c022833eabbf201411485570ba154961179524ab6715acab855ab90fe234c9e05593844e564aacdd4b50ba1564e2ab9524aae7083c07653d3a5ba4f4c48c5525901a549448c556fa88a0182ab5c23f27b143be83d80dd21dd521e3c49486aac70374acc5561ab2e1352692cd250ba1551e282857e963f1c943ab409d8e4a2c7a04cc09d00060262a8ec0292a3954de024943caa3f0d94325551d80c24fa44b05517846602ac07654df83720e12a6ec0c5057952c649289530d7d1aae15d86aa9c2f385c09754ab83fa082407654a3846607aaa45c02f09d61b7ca00547b8dbe03fc17454738d5239f2a31d54707d5516e0168f7ca8a3184431c544f8ca64e7aa23c94d11924fb2a1bc2f90709506607f86e280130f6c004451f89c6147aa05c6012a91222e1ec888aa7e708a4a3d42f58bf20bd29cfc605273d379e2ff8de69bc300bc6f04daf8bfa36ba9f6c02d07d50cb63fd832ca7c7180c9f153c3804a57f29d6c5fd2c114e9611181daa7271ffcab749058a9624129c6d5db28c52e5ea418b968253152c09453818c0252c29bfc6112ca94de60159610a6bb00b41f64db38bfa36ca9aac60526d54cd62fe93a4a65b15c4aef509d8aae564a567c5b7159d27c640289f0a09f207c9ec4b0b89ae2c2a814c27b26a90dde1c88376a04713d4af4501f84465472807c23d29b93fb61ea941893070f544c14895848e225248cc80d12313f1628095e09f6b031ca054eaf902a50da007c00f1d5d3e4e0fe820901e53d8630089609ebf01e432a828a9eab139c1f64f378c0e0fb2775c73b2ae53b2e3b491389d6b186430d87f6865b1544a2840858e4a0cb2041c08501064da274ec7eb0fca1beca40405180a21022265c01902b6132a74ac66108513a462d785a509a539f6310840a9c7338e472bc0e501c240f271cd09d01ba44526e4c35d04d136f6308825c9b0b17140638218938327042fd4d818e7e56a26b8c5b70b7635c25cbd335172e4cd42a48d709abf1a842fd4d5d8fca237a4c3c239130e57042e095609a83206cb2d4cd5848212840794b958926031c5c8c23f29bd2de611a83cc96cb1c6c3be4b0b89ba13a42738f9f2ce63e1a579c7f10fbe292e24f86d0930b15144c295370b9526e611181d892070884a8f40bb816e02ec42180968feb3f7c5bf8eea8dc71b7c1734129900a08a448195ba807f228c316803f02521b8c3fa8e2d000e0a0c3f887df0b8a18b42878433089610fc7e790150d9626e47f347f58dc604a46ae88a30fe21f7c2e2862d0fea389c003850f0866112c21f82831f9240143658fe31373115c35b8d408feb18b445181290a36170c28a82830a1e34523c3c313033d1b8e22681298c5a04a428a44f38a36579a094c307025213cc141860128f203e4371874d820203fc78046e38b86) (ReplayFast.packedGroup 6 0x2ff25e7cbcf17b50aee15d976e991320243ff8d029867322461947159a6a338c1c98be88d8702b43f283af0d0e1b0c11c82ad2d72198cba3849f2ed6513438a973aa3bf09c413f91de8e2b1a1c1d7976b0fba1f943e28715289a5cbaba3c0f31f26031406096e6ae5f1a8cba3972e9eab009c7aa573d8c0a4fb2717c6031c5d4f8e01593e2a9a70a54a6946ab8cc61aaab48c1e52e95285e3ca8a16810b0d3404244cb8e66132ab29c7352d21594639d9652a7d318a49f4446787b6119a230c5bd08c102ee03a80baa0030f5c8004e3b849238ea6c0c5c52ca105160a481448d871a1c36183af2ed65134037801b2e6a3604b9d56118092584268ecd1d2e7a34cc2a28d26aecf00bc7be5473aece5e241a583511925188e3119472af1332a41a18ce6af0f1b04b655785a7360f9abc1c8eb128d47de138827f23ed5e0600c806ea96752ccacf577f809201bab9ecd1d0aa25cf268ecd191a3a152c68a577d95022a242538a76aef74ae413a91dcaef3012473e577798aa313c2a78b32aeeb4ca48c384e709b246dab9dd73b2eea31e41638ce4aeeb0b2c16a8c64aedf011cbaa510789c6441abadcc03173e0e34602531da63a13848e054d383825c62640c607005e13aca69471d858e0b5464046c38fca02b438e86990d3e1b0ca5583af2dde5ae400f96e687530ea40a346c38d8603c2b98c3af28e95abe426894f0ce532d617c833e8e3b16a41d787e50fba5abc38e4c9999320d0c1a88cb4a9070314076471da9060ebcac487e50fba1a1c3e296cb0e3a1c64bad909d2ed65cc4bb7897714b629643199280aedf1f943ee83af0f8a3604bb757318fd65ae419c89712e615dbebaa9771009e5dbabb9d28104ea47526c0c3af1b015dc63118268aedf1facb60c30706754ece1479718992b052c64a4cfba7664a02644ccfb058e0b546445483875e1f943ee94832d5f08e434387c52d5e1c7438c831d2d81520eb6583af2b1202b43f287dd0fd65daca41976f0d0e1f14b5c871d213a55cc19d89712df2310abb7d6cb2ed6520cbb6c5ad0afd5dae34396aeaed330441c68ba0aecf30b4622834718295cfe6168c4506a62cba619d73f18655d9659a8b2d059e2c9aa58c8092962173abb1d74118691aae31186aaad731f943ee83072d715abe3f287dd06165ababb0d57328855d7eab9819c993333f41a58c98aebb30cc60c834718a95d6e38e87190afd584e0409612a89b08fc1d4944ca9a7534c1f55759808250fa625cc0918620b3c62551678202181c26f9478a2c7458c8b684df22cd5d5e08084e128f15d56311826aaea700a4a0044f589ea5bfaba8d75109d6138493f5751a4ce138c931574f80724d3aba6c00d00bd5d2e27d96feae931b74386574793ea0b5452057458c6634caba1c2cb167533ee67d82cb18d55d06613838d17595cfe62982cf18155cf62a38d22ae77301c61682cf18855ce62bf857502ae1502b9bcd230a922db2b9ac7e50fba1f1438a9480ae673114620854b187d5cc68ea928104f641dab97ca590d455cb66228c410aae2cbab95cc45187a1544620571789b21394853406592c200a403251ed807200dc8f650f1805e13aca0046f98df25c5a6c0c7e50fba43c43e24b2196423602b60d6c103355bde1a696c69b035bdc6c05591ab2e133a521c9b7148526e60d689b8a13b564484e8b6cae0b14fcace49b7ae0a0d4c4db56db8aae338aa41c7dd0fd63dae38c877899af1c643bd4bfb883e11ca5c0cf6b29065b6c5c04b21adee089c1108b20979f2fec1c78393179d2fee66b838d17f55ca60568452874715fc260857c870f0a3c0dc83a3070d5c9e05681eca7b7043c37d50f18e2a1a8a66dd01f27b606da5ffc5432e39290e52189c897a72ffc1c7839317a52ffe5ff838d19b541f683e80dd21e15c9655b8aea99ff081c107808f2679021e3f987f10cc60a6467f808704315c8e38185512ad941d687380dd20e9097e020825eaaa3554448f57218ff6155c2e64add823a05e255bcab5156e0e4456e5337a66e06dab8fc85912855c76b51959c956b0e3c1c98ab4ae374c942e9931898ff0b4463f5719873a0e1ab69c95b0f5952d611485cb2da652d2b77c7e52dde5202692c8050e46152c69257178232134ab8ac13b28a95c4e3f287eb073a5b6617596d907095c4639283472c11596e020965aae1f1c9456d5709940a0b345205647ae1e591cb84570f95ee2b8c1678ad0ae1b194c9d5570b8b3e135428b509d82ca564484e85551a312c3e0b28b0eae1331e41668ce496871b7c5a14c8585a23212b83c3ad027207aab4fc7e50fd65a7ab82c9b7068e26ca521ca43068a289ab81c49f08a55c0608c8fe8892f0904063849701e533fe04496f4997f201c1e34bdb97b632fc1c88cfeadff043c0a04b9bacf62e6a5e5c38f17955bf695786b925595bee0638472ac13201cb0456f9a5061ae4940530fa61e1af435d9320adef08bc111822916355bd63318298ade709049b756f19dd65672ad4c621080d55ce0ff95729983340c5ee839119815676ace95a8addf0ebc38a9474ad475aacb5140f583fe03d26c0cb5d043a2f6a5cbcb972b223602b76ca5b14a6152c52656eb8a9631d2b74c0ad01e15b9e156838505315b962a58cdeadc71814a8e56e1a6be299a026c04d08155b7e24e80f0adbb13844c156c9a67a5b2401156db8a96)) (q (ReplayFast.packedGroup 6 0x1adcbfb88ef2036136c2198fc68ac323bc20b86b70bfe16f42db85610e8e121447588f1128e250431a86218bc219c22b0c8ef082e13447f78f8889a31adc2ff97d72fee5fac47488eb104e230c758938b07ce4fec4b084df005a367c21d8e92882f23bc2ff8621082e3e5cbf5901309a213ac26f8e7f200615842968fb91d62209c24588c11fae0fac0168ef28ac3043c26b85bb0b6e133c2ce8d2289a317fc7cb97eb202616ec2db83e71182209c47a8eb12f063ee4801852d2fde16742778d54882f0aac20b448b8b7a16e4bf644178ac2188447784391d3213444778417091623ba268c4d71c1a3ddcbef88d9119e23ac48784d11b893a6631084390ac223bc74c8e0d1eee5f7c46e88d911f6233c4759783121e3e146e284ef09a31344bf84e9991de17fc74c83e68ac318844778451087217fc2de85bb0b6e408c3a397eb1c1a3ddcbef88dd11b2244446788eb0ac23ac4487848702ca3dc46e280d32a41408e7c48e2b1e7f384c7e6462188961882487c5bd0b6e3cfa310c6211c6e243cbef84331fad243e53f890f2026408c477462194fe243c80988ef0c42408e46e88fb2f062ac48014621886e3f5c310829d1dc5243e47785bd0b6e0fc426b890ea03723bc2de85b7121f243cb0f4e839d065e0a79fc0df090d3bce20897d4882f17fc2de85b72fd216f42dc85b70006105cbf288d89d3316f42db97e69c2700b4bef88d707d5122e2ff82ab1c3200b424597b307d5367e71290231c26367c2f897f89d2738647e38dd11f9a3cfc734448b8b7a16dc35e848a8c4316f42dc80810cb21072268c0490bfe11ec35e8d571e361d2413f8621081a18dc49c80f711ea406c7c28e930a5a17c431484d128963a6477980f92fb1406e2dc85bb0dba138c25d8e61020e0c14779440d809218242068e931f0a406c03746218092355c78d862d0c423e1436e978311ea255c6f34d57833201ba310c5bb0b6e3a4c29686211aaa5e8c6ab57f99d2638aabfbc5bd0b6e105424297f591d62362476ceb111a223b42de85b709095fce00c8140ac3f16ec2db961eafa716e42db85a50b5634a2487c90f11da5f4abf8ceb11ee15f5e2de85b72fad5fbe2dc85bb1a415fb6468882711b6230420b800307d55fae2dd85b709ca1d1c1f3890d0ab15f7e2de85b92fbd408e7128df51c26408c71557e38b72345a27dc4fb28c95f6619186e2a983137c1f694c12f055f5671b843b1fad5e0e2dc85bb0dba12ca80dc5b7032206642b685670ad6398478d84e30e92358a774c5b90b76137c36e8ee907dd3cfe0c896909dd353042594e8391ea242a477cee91f3a23bc79f97d91d0616f42dd85b707e2157c26b844b203640b40b8855b121e23b435d848491df3ba47ce85bd0b7223bc47488cd2f0638f421997df1fb95e0e227902d082a10dc7ee44158b7a16e4329841491df23bcbea902691df5e0c6f785bd0b6e23bc46888ed01ca121a477d7831bde5f6474185bd0b7616dcbf186ad090a23bc48897eb2272192475c861d27823efabf5c5bb0b6e1cfc3ba901b02de1582bf1d7e30c8e18747df5783afd623a4413978311de24447748f9d0b7616dc03781650332406c53f855a9d6316f42dd8eb0afd716f42dd85b708f6121424386ad01a65f5481394e500e2191c32596cb2d720614b9797c12f1e3512bf4c3eb2fcf230cbf2c8eb2fa55f8e2de85bb07f25f863048646afbf01ec20b57dda9825f6e2dc85bb020212d2beccee9095e3e72bebc6b709095f562de85b72fa71af424257d18b6e16f4686448b81c2122abe7c03907f55e0e2de85bb006201241fd8fbe9dd35f3c71e85bd0b6e0a741558ee9205a195435d86050ce25e0c24257cf81c200b42de85b7090e23cc475884d11864fec816829f2c423ba2be6c6e705cd58d640a83caa887019ca2155798c2200dc4609635268e55e2be5c56d2f3924661178918af93011c03657c7877e1cc43fb467b8cf617ea205c4832cfd014e029840aaf8b19042fd57c38e5e1de2205c62908155f0639b853eaf7f17bc32457bd8936175abddcba700b62c72bdcc22500b64caa378c6f50de21fdabdbc7330fee1bd42a0543da87a1874026805326e15ed630f826caf6723b446257b189361b4a799c6eb0dd21fda47ec6df020e1b8c47e84b69e631e0c3d648b9902e4eea433cd73071e334a3e4c393137107667998f31043105d60a481d910ce219442e88a1117205d41e382730f920cbabd7c72d0e5617eabd6c67d0bf55eae40d836528d55ea61b18241848220849ec57a786ce192abd2c20f08ed4df6ad0937d28595e8e40e86d28a57052c2a7852aaf43206cab5579f901208b424185d0af3b1cbc29f579b8bde17d4269801908152af6bcd82d9059e2af2bcdcc0505a22b02ad4d51905861aa4ad457998046032402382c2af2f30dc56582d918ad5e562f88642a63b4c7497657938be20132bc8caef1a360b6466e578f80da010c0248476ae0f012403640a98402082405497072b855e361b283caaf171f943ec86ccaf130d9ca78576b8fca1f64368574b8c821e2aba3c03f00255cbe11e8573026320649b7412b8262001409556b98c3a191a784c0390d7217f41408f08975b2e7c5d682cf1749340e1c78ba299db0e94a034cbb98462e9c1c68c2c85e30234b0c82f100452f5e5eb8cbb072233b25fecba518720e446104bdb871e) (q (ReplayFast.packedGroup 6 0x7e42dd85b70b7235a423d871f0dd61bb420f94e70b36320c10493391ade0b2c62743c78b7216dc2dd81f90b4635a21b4c1c50f360e12181c36908d50c0612185bb03f216dc2028bf706022e2c6b881310e320d9c6b98303078e0e4c67b846b84760f321e3c1f9048635c42db85bb080a2fdc09887191ae629f43898d5f0b7235a437e87d103ea07bc3e6847b0f5e25ec434841f03b6237c06380e116050c0e2dd85b702621c646b986fd0fa21f341c583030f5e51244be8cb1117a0f1c1d28cf6878f07bc3e685bb0b6e0f1c1a18c4e880b090c0fc85b90b6e16ec2d28d68860307e41218d71026216ec2db840517ee29f437e87d103de1f3438c87132f5635cc6af8cf706021ebc4be88bd12d20d3c62743018b7616dc53e85b91ad20e2c1808866880b16ec2db8a7d0b7235a437e87d103ea07bc3e687190e2635cc6af841707160e446698301acbe0a5cbd793ca84871674bf781f98b7211ec1218201060207e446c936f0ad234b20fcc3010b7216dc6948243040211ec9b785430ad61cfc18081f8880725149d043018602090c2d182150b6a04c479984d70e3e0c0423d841f08e2090c10a85b502623ccc39787f70f2e100c1ef85fa8603090c10781310fd61a94350846f0a820f8c37685fa8487090c23d846d0602090c26384050a5a1f94235859b037e070c1ef8022898f11ec5fd4417aaaa538a121c3010b7223642b48d2d0ad215ac2a181f9826216e45b581f90682105c1a98ce104860c0c1e641f98b7234b409886fd0faa07bc0fc87cd098d14d6352840308ed131eb4981230b562f9a20bc341069a4e446514301826216e42db847b0602131c3f584170dda14f40ff936f1a51131e09885b508f6237c23b84c708060f846a7430188f60c0423644c79e661bb437482110a790c06098847b06021bb420bc7eb2d56357a180c7eb082e14f423585d6826304c42ce8300892b06fc0114427901e5b3a180c5bd0b6e0c04686440d898e1cccb56430182620c0447785b50b6e11ec20683e31de612f42638d191abe125429a84030f2617ec213847511be31dc10a80c70fee2bd447482d11a6123a62da85b70f1a205c69a87031a6512566af847108ee109c10797c10bf51036098841f0b7616dc24a8131081a23bc23d890f0b36082446f869d1b3e3554b6588e8921f11ec09885bb0b6e125453e840d11de1f943c984710c3a23a42cf8d548baf081c1078d5d0b351256098830108f6105c24a87eb0fca11acae8853c892b11ec0988495041e11b224ac47b0602105c098853d0fc6108c236c41f11bd108e104846d0b35105e29d8539041e1fac23b413191b216ec2dc8d210b52108c180840d11de11ec48784d70bae0f7c098841708063a0c4748643092a1a740ff88df0a7a1084268413182621cbcb62490f921e0c0423d84230a7a07fc09885a911de16e46c9490f88f60c042de85b90fb61fac9b78201121e237c5bbc5a71a79243e180842308f61f6c9b781ff0a760f7c39b872f0e6616a447785a71a9e355a2ebc5d70b7a16e46c081ff040208f411b853f2f3a1fac23b8d3d19d6352c5bb8bf1024615544874d8182624dbc3ed87dd102614fcbd28d56884723642d3842311b20c0423d8e991d064dbc10181ff0b7a16e42da85bb1a42342c397979d1e3657143bb84030fca3602211c8d90b5223bc2dc84229e370f8c378847711be13342018d4e9d3323642d488ef0b7220642114e83860223bc2dc847b040204c49b788131b27169c2114d578b7a16e420b8d3c9a9f10842fd43019b2616e42db83011a5123a626b8fff09be23a2239c47108e61fac299c20f0a810c066c983010b6e168c69a43019b2616ec2db8d2306023c6c23d8e991a9e0f7c6ab847b06023a6478d8d4f0a660f7c74988ef1d061c0c6c981ef0b6e1f940dd8d3317d233246af856d0df62db417181232ae93c6e23d83011b263a641f18ef30a5a131c6af84709de716ec2db8d229d3316f42db8d931a193a4e0e295069d07364c2dc85b71a52167c6c985b71a31367e2dd85b70b72167c6b44d938b3a5fbc47785630ad216a42dc859d0845105e2de85b9082d36362dc8d0a9aaf11c446f852d080608243c9859a9a9f5a7c2384d4d8b72167468b47938f261e5c2fd490f86a61f540f781f90f9a58ba476c0c708ed23a61f88f90860316e42dd83011a4216f42dd85b70b3a107c6a246218c0e5302180c30111de16e447485630c4123a618088d98b7216dc69446218ad216a4211cd171a5e1c0c69643018846103447786210b2a163c1f085bd0b6a16dc21c859d0b46107c2cf8d3f1aa213ac26f87031ffe400c6c98e711a9e13443d5876f1eae3ad418086fb0bf518862ca858f08460f8420688ef0b7a16d42db8433087216742d1841f0b3e3e446c68f851f2e34fc6a884e30f5613443818e611e8a353c180876f0df63ad42fd44d18c361ccc2fd4423884613422b0c8110da1134647785bd0b7216dc2108d490ac615a42d48d3d082f352c3818d4c881b23a446c856111de105c26886b70bfe16f42db848511d623c44a38941081a371431093ac881b17fc024840d1aae18d43a48f1a91d3157c2b048d991de105c26886b72fee236420b86b711d923667b884331f451586477841709a2158446c85bb0b6e3e247c2874709b63a0c2ac48d98ac2105c35b97f711b210cc7e648d9882e) (ReplayFast.packedGroup 6 0xee67086550c0a365c15983b11cea0ad47f6803b04ae3c0a15ace750caa18141f28d9705660ec415a8f03271600ee07f86df005e0f5412288c11196231c07b892d10b200ec4a886e305d2184c48e812d0e161c340d58373043a57f2670c605056633ac1f682b126b64d7c4a28ce099d723144a48ce18caa4d6418b8f5a84af195430283e507aa0acc1228305198a0ad473a8ffb005a01e47f681010dba2304412935f125a095c7af4cd3847606649ec4cd18b8654b2663c649295132fe2f8864899630eaca944caf836e06ac66d88af08f621a407980912749328e37982f6992f2074342849b0da132460628cd5103a128422886d099070314b934c5d8dba0404aff4c4f876e05244384bfb8e6a0bbc19f4bf986ca2fde40f83ca97eb11fc80f4bf18f2a5aca5dfc3ab2c692ee60298eea974708fcadb4b8b903e55aa5c4c35907912dae1d2814696b71c643be4b498b221332581d75122c52b6637c8fe8942f041cbe6496d8c0a1804303932692d3499493e84e122d125961a89078892b1254963490f9dd64fa4b2848ef8782207434f87f691130efc0ac966910671cc419d4821836a07aa3ead4810d99095615983bd077e2e8c1268bbe84a71f5412a82b51de2382c1298c911d8a0ef41e082a71e860dbc60147d584aa0ad47788e0b04a6324476288211f2a0acc3f483bd0fc20f041388f19054e3d0c189836f1f361f143d58c6284ab094c41082b301220ab412a827106163c6212ac2531d8a20847ca8c911ebe220c43d82b32c9a3dbc12a8f7504a63b144108f9519223d7c9af89450caa1fccafb8f8f10661f5423495369067094c76288211f2a32447af8889109658ec0488dc31ba6592a12ac2531d8a20847ca8c911ebe4d7c4a288891066212c0488655285a57dc22a8f8f2a6e370c6e995f084a720847ca87e90fc20f0414e825304aa0a6c7a188ef063a3e6c3e287ab181d23be1c583bd0406082c1e083bb03d65d6a12ac253053a382c4108f9505661fa43f0820304160f041388f1905360c447a18e5f03d60c4c0ea8f9b0f8a1eac5de425390420acc3f987e1077e0eec12982c9058e0b2c1268c9b14962b62129c8211f2a0a74705963b0fd21f841dd825305a20b3414d8f4304aa253442588e91cbe0c74afd8f9a91d300ac0ea809a84ab20847ca829d07820ef4b0c8f750ca60a6c7a1820304160eec9ac86731f361e7c18e81eb17f9094e4108f95053a382c14d8f4304aa094c7784867909a253c9ac4255877a0efc5f08307060a3e0c7cd93e31cbd094e433829b1e860f041de96191eea20847ca865307b20acc12287e90fc20efc129831d1f361f1436f87ab2756095460f42539e860f041de96191eea20847ca829d1c1658ec32983d905660914101820b077e0eec72f81eb005603fc0ea95a110862134412894f04a619c41678bc090cf0a6c7a1829d1c1620847ca820304160eec3018f9b063a0c4c72f81eb1e3207541e28ba4904320841c5820304160f041dd829f05563b146488e0b10ce3bc41828e5f03d607545da83c505f23c62433ce0b07160acc1de820304160efc1e0836f18ba0c8c78c83111cbe07ac0ea8bb290430aa47a147d58c3a191c32488170da108ae113822b15551f46bd687c4884f1c6421347cd842e16fc10285c50f3703cc37b476781e61d9a3cbc0e115d91d9e36886f68ecb091c03c88248e2b04b4388cdad00c51a96b18812c8d430914bac45d781ba3c222b4c44f0da1158e22b851b1a1114deaa589608a67137c9ae84c7a93e5d2224ad2fb09be4bda237c6dd097111b6236916109be4562236c4eb09c2492a0dfc1bf0235108e2f0935f0515107e9f480d100a5105e111956c880b07fc9ec41ef8e2217ea098c5bd03de04c46c6431b815250d20f7c59d03dd0c0630e840683f3168c6a441c3838612520fac319060e0e120f7d7d1026311ec0fc84c708da108c18087dd0fb204c42db841f0b4a1eec2cf847111be101438f85370412080440d87671a3234d42db846d03f22fa43ec81310dfa1f440fa81ef0f9a105c08e8309063653dc1c28bce882f16dc236846f17d2067c5b6846d02621bf43e881f503de1f342db8715082d131e2368ef288df0c040fc81310eca1eec282871e88db1674211446b847e0f22211c5b90b6e34a40fc881308461cfc18081310b4e1c7a211c8d903f220642dc8d2c860307e42dc842308d62064696846b08da04c437e81f90dde108c40c88131042150c180856b0b7211bc1a09391098e0d4c1a38b48898f2d6c1a68c9688df07e42358813103204c423686fd0dde108c41085430602158cbf1881d0b7233842dc8d2f0faa1f3437e875512da22f40f78cbf071616e476a838f08de285ca0b8bf9051e0b3c5dc446f8b72331a180c7db0faa16e40f787cd0b7635b467a8d6b08de3e9c2dd85b919ea0d04263830088db108c23697ee898f0d1ca808cae88df16e42dd838b07260e3c5fa933319a111b60fc846b1026207440c842302621bb42f887db270e506c32185a702621bf43ea87d10b721f3468b8d2d1a5634bc6518b6b069a15543aa900d12ca1adcb69446b91b2108e09886ed03f21f743ec847b083e1016238842311bd0f1e299847683f310141e381f90b6e167c68c440591b20f1e2d381f91a990c062dc85bb19ea0d4c5c44243868e3b520fcc24306021cfc26b8131078e)))) (q (q (ReplayFast.packedGroup 6 0x3ebe06893669f4f0bac4194a1d943a3fa453747d58be219043ea4fa38e620ce4a4b815c9f371bd426648a584525c8445280849f2b0e941ac8bf69f234cecab24375923e22a41ba4f8face22d5a7c2c41f26d13e0e1aa835116c53dd624880529edf0e3cb914f5b85a6338a7abd5812c713d0e34294a88f7b1aec66d443d8f7a10f2747cc43185a0b6456147bd80925c1c06287bd1cfb559473e82c28f7b0f04024806f2e0e0314ad4823926ae0f7c029933b298a3a3c1ad80892b691ee63de87b90fed0cce10c833306fe54344194f1b86ba20ca78cd7b309113c0e7818af705a63392781c2d505ae2b8a778c2cb15a13b9e37884d2887b012421e806c8cbb19746294ed9a9aa2cba76ac6852e753b16b3d8ba69d830bac19f4e8f8c4a1cec747443d809201bc21e8ae52e753ade1d782ac9d33031c24c80f2887b10f4741c6852d4110f621e94c28da70c4c3bb443d887a03acadb86d28e53088ca5c46d3ae76127c21ec43d17465cea21ec049102e3a0c36986d12a6e031c394806f047210f2741c69d2ef110f621e80f28cbb2b1c1688c0a8cb7196c32e87f69ceb155c0a4834d2b3d397eb3d8ab29c532c9c1688aa09c4707fc1079527079d384633f85fa9c171a8c2fd865f26d10cce199967299b346a407090c09983163c2d94bdb8ffe4cda5e8ccc117b62f441c98cd897b70e345ed4e0184021f749b44ddba742220444a42f1ac320e741784dd38fd61f743bf4d01af2e340416b82d515d1340658882d31a01370eaa28dc322de13948bf4dc389ce13a494c4dad86160ab25d5cbab175e155c58a4d9fa6625bf26cbd5a32eed303660682d11595364e7c996e69b1b498c26d92669b0336048dd84e52385360627384eb264935ce15886551b7a002c1454d718bce0ba26b5c7ab0dbe35ac3864d6faf0a19ca6b5cec10ce5353e07081d5013133c6397853c98cf319c6a78cf106264a04273916a9a9f139427591b899e34704273932298cf0c4418e8d4e95cb0d8c6b5471d8e3a319c1658cf095a72b4c16482c715c92b4e63382d315a50536016814c95d717d45754d6d84020b0a6b5c3a52b95357601783ea9aaf0e9ca194cf799ee35569cc91d49a9f4a0427292889a9b1b7c1744d4b805a34be300861128c534ae1b78ee7051934860708cf7805a01e404b8843109a4d7c465828b0bb60faa67ac8cb117d237e06282c28e53031c34e849911bd0fce20887292a0a14a41f9858308f21a244994ceb8446173a670c0a32d8533160aa8676996f52b40954c8f8e765a1a5e3c58f0df12c5e06e908c87130a5c3cc838895d70a4c9e2488786260c1c9c8463782e6589a30ac03704ee3ada1b9c4f906e5184ea22863a84b709d435c86110bfa095c158888310f620a4447825b0c6e0d1c70845d7804a175a295c46900a50ec6136943900964da21b9c6ed0b1e134a181c7312f110b960a4963301090ad633a888128290a260d5839103b5095640d8302835f06bc56682d9187106be16a82d715d500ee0d78f0300760bfc7ad403b8076094c226803b04a638a412a8289203206bc7818cc51ff64f8c1828e74851306bc1444255889640420d7c03b04a60acc10887e9042a1f84101820b077e1fbc1dd81af1eb6095418e8311203207643bd8323089640443e287ab196e327c1a88c1e84ab00ec129844d1cea06bc7ad8203041638a40f581d504aa06bc7ad82b3077a0f0415a829f1db20dbc71142b5a0323d6c15987e90fc20efc1e090110f8a1eac5d88bc7049a2ef212ace75035e3d6c71481d50406082c0f582b304220ef410a83bf07760c4c0ec819f06462c5c5e0834f2ed106be10882150fc2080c10583bf0fde0eec18c831706160b9201dc03b20220aa41b98f03056a39d40d780910076404414f8ed9077a080c10583c11eb607ac0ea836f04aa2eca1b9c2b5042208543f0820304160efc3f783bb060e0be4172c1d9033e1dec4b842b58076404414f8ed9062e3d6c10882150406082c1888e0103b106be01d9011055638a201dc03b203206bc144c3071e0506be01d9019035e3b64144888711320c647ad836f0566084410a820304160c741898e7503b203fc19182e4851306bc76c803b20320a2418c8f5a85131954159836f0511096619181d884af0ac47af41af80764064101820b035e096412b829d063a07aa12cc02d053a38a212bc03b20320c740d78f5b07820ef4b0c8fcb1cea03fc14e865307aa0acc12282151c5201ec0ea809b1086212442688cd104a4e0c4a7841b006200dc097812726aa16046ed84d702ca1e7c2d981ed00d506be01d8319203100ee01d84df1ff6331478184eb1cea1bf433682b304221fa410a87e10406082c18b87c51eb606bc714829d03ca3b64188836f03b20c8c64741af807613ac73a84df1ff60c5c7ad87ab198a3c0c30281af1f96586c76c8ee1110257ca0d7c03b09d639d418b8f5b005a1eaca27403b8c0a0f541de83c100763b64b0c8fcb0ca60a74714802d1fda01ec46088cb118e233442c8951083650b422a81af1cea23d432982b3048a365c1d882571e0633147fd86dd020212dcba48583200224b4385812d0e4614ac3d286132c2d095e07b82450dbe03fc496882504b21b8a0d7c2b3048a365c1d883051e061b7c49686170c2218543098faf201654dc6ed8037002a041c0d7870b0e1a1fec3d09511126d) (q (ReplayFast.packedGroup 6 0x1a2c675414f85c616ec2d485a70b56167452e8a4913ae2944a648547035a246c52d94492e5e286424e848f076e053c4ce8a47043e02dc43853998b4e26ec2a48a48a6cf2934999c54320f240349999367137533ae49b892719d54d9e529855714b54d6e23e868b29614cce2d3933314914ce605b89a0939315444e453338a864034999855514b54cce2a1907913754a2616c82d125114c962d589d6995f0f741f1871b195d4a260948a0aa2ef0f741f1928922ee4a4490e916f09b60c2494c52fba00228228bbc3e325121364272921f22ee0c2495b528987ba0f8c26e84e72521499e5408147134546f62d589aca2c71a34534507987be0f8c8084fff841a1fda19cc7310671388e01583249adb041c1b782e9268a505266bcae51481331e22b93ed11ae50b2657c13d0a2d32460dc838097f31cfc324491780fe245a5fac5bb0b7212ea1abc3b707660d5a54ec38b15392e263ff96d4953b0f14ae58a4094e31ffca6c4a3187ba0f84548899d146229044fa82d5058e296450294d7053e0a74b814a31952226745388a3108d52a464fa82d3059204a45024a7187ba0f8c18c83170a2e27a45244a3186220c4c4f494771491288e302896094034ebc1f649ff8ce24e6c4b049f98fc61f643bd49f7901e335a12fc61704bd27a61ee83e3230e4ba44f1d1bd09c24c6a4e8c62d0d99271e7f48a82938b2714a9a8a5c938b0f0cb8449b594523fa454249af876e0ee450148e38a865dd240ac4910b9f0f7c1f08ffe8b0b055c40a446589265bea1d3c69f1921069e1c88cae82f71b0ca7f41298252563c5204129948205ec0d381292a56275a094c99d135e04a44f182d713a104a6094899c8377174c4fe4129874e5eac0a4822502ca0edc1909001003617cc1ef83e107c6501ca19949d15260d043ed87d90fba09b40dd8e230586150405892890b6e41e42e7891f11c620d409489ff2cfe2a62094c2d713ee27e44fd8a0108ca161409449af933a27144da89c705ae26ba4e2cae51359069e0bd8a41133a069c80083df07c627147f483591f2a27a44f189ff15025eac1d3946b00b6052c54c94090ff2153c1aa8a9120f2543a4f4c2d71aae27424e2c9d3046a0e9c4f482d72a5228920d3ca4102f6069c4e989b3136b0e9c1b19432834f29041ac817b133a069c4d689d10476413c16b89e2834f2e24520417b948226740bd89b5034e0e6c80083df07c633b44e28a6d147628a454a80b7076a06ac7f48f9508fe2a1454d880927e5271680089c514363e544fb82d714d127164e28ced074a28c45118f9522c528c61c88785043e11fc394901f19b619b4490828510ca0ab40488288938b0e6c50a8f9522d5069e4da839b133a087c800801b0be60f841f18321076e05241d28ced138a28c45178a370b7a02dc23f901f123e20d40d381ad146a166c3ec87e5079e09b46b64a3182920edc10f900103560e445188a650ffe29c49c280d729b129c62ab85530a9a29ac52f926714c128c61c881ab02920edc190821f003617cc2de80b7189e20d40fd897d10c622bc14481b701220a14156866d04da575c9f087fd0ffe2a424e2c3a5043e29b451d8a950b7a02dc0d5847f189e24ac9ff95df15362fe454e49b5933a40044da80b715ca26f24dad0010ad60e6c4ce821f14622b944e789b3136a1e141c881ab074a33b47ca8359079627144e387db2aa24ffa518d0010ad60e6c51881ab15ca26d22b5c3df07c616dc2dd85bd14ca26f4530856b202128c68008a3112562b944de89cf19da2fd44e24a31876e0c841cd821f0bf2006c2fb85f307be0f8c45888710286053c1368a3115ca26d44e081b70a820a143f582be94632b944e7481587be0f8c2b5853a8757270c74989b486bf0f841f18a2d1d2629420bdca41102a0eac5df83cf040205ec9b8946706be331a0bdca41102a0eac1e781ff177e0d04757839b0b52267410f90010bf217dc2f983df07c605ec04885a30b5a4ccc2db907925f602dc51889c3138e2d9c4da89850f12202434593ff076a4c92518d33914e229dc5188ffb1f9606b440483b527094ce6091855329694cce10f8a65146e271453985bd016e0ed40d5933329f654e20bdca41102a0eac1e781ff177e0d04757839b0b52267410f900107ba0f7c1f083e30b4616b4343845308f64bec2de80b702f628dc4e28a73076a06ac09193332aba150c2a4853b14f94cce1ef83e30292052c998ca231fd229f20bdd331136a05ec5185331816e0ed40d5933114ee2d9c7fd88091f964e12998c3b50b7a087c2fc85f70be60f7c1f1817b1386271c4c2878910121a2c9ff93259382247c2a08721126505ee1a0821f0246154c2e594b51246217406e817aa5f70f7c1f18a2f14ca298c4de8a5f130a048c2a98a612d3a3fa450d52f7926e1c9439192c793323fa44d14b89846a2e22549d2c71526202454c52c790062014548528993fa2a4c54889c514fa18ccbdc52678aca40325c4c3a71711498e40d83a52f19492e1d28bf6998f17cc40f8685198d45ae4f582d71471458e4fe82d7152141e623f848314d127764e98fe913b9408e3ec83ce97b70e445ed501b8d2a407a80cc28f055940460ab853aa01b1cbcb55500b8722575a800c6a907be0f8406884789fff1a742384fcb8aae15347e58a790e5e29ba7fdc3df07c605240a58a1c9f97150c2a696ab14dd) (ReplayFast.packedGroup 6 0x4b7449186b30139266601989991491269e3918725143926665498993133a266423e87890b720ed452d814f07be0f8c48285c9123e24cc3928a191fd229324ccc145076a296c019814f14be24144c58725290e16c44ec499383661e242dc83b514b600cc0a7822d09065e7c48f89930e4626144cc49939326296a4ccc9330d161a3497d8a5e932716e4944814f2f3e24ac48f822d07be0f8c4c989a712661c842a0814310e202d405b8998934f1a2c3468999931640045054993829e5e7c48f872512661a3450282d90251264675789b0931b1a2c34b8a10914b0f7c1f187230e4a32ba2d0c4570b411b8639097388b430f741ef919909be4602240c3df07c20f8c8ce91a708ae4652232c58502810fce36188de877308a4acd43b3847632c21d5c805168900ce2d68032856f0f7c1f187231f950a1e1f083e3126657643c18cea84ab17e42fb85f307be0f8c391872513823fa44d940338b4e29742d7803283ef1c9450f403393ae00cc0fb839319ad07de52d803314a607dc4fa814f0ffe088c2e6892112b6219448f891302ca135c0eb825514a21e0c0d6893b137256c4abb93d5297e01ec0158101025a214c4238949012e0b5c9d14255827a0f8c1f08e930bf200840948a41292608ec1b183a5079a0c7c3ed94f105ed07de0a782230dfa55b43c2878306bd075e1a8967a8363207ca35417787be0f8c3918725266105a62dd85b914f500ce0198254828b0f7c1f0846482430d4cb1c40b187c20f8c1d5407f903a12843684033937629740198a8300fe02c40948a41029e1ffc11185cd123e22a4491885d039216dc1e9859f1516264450683b902d20474090817727fe28d41c88377036e06ac53c86df050e05141d288350b4202d44d24177829e1ffc11185cd1246259c450885d02ee2884ad78e752cda09ec4fd417787320d64175831e82d3053c3ff82230b9a248c42e83df07c605a40bc8481029232ba0b4c35513f5035e1c8948c8163053cb3d83530b3e2a2a03fc14f0ffe088c2e6892112b6247c48983d30f0606b449d8177023e048403f8a4107660e4cb3d94d90f620d4c4c981d70176035c9be407f874a0f0c0948177023a048408f8783029e1ffc11185cd123e244c0d685891276248c48385b709ae0f4c15b81690dc226bc0d880b103ee01fc05a80b7016626345018a07002a22941f988ff2bcd1b860a787ff0446173448f88a91f2a0d6418f82e305d60ddc8b541b18446053c3ff85cd125616dc6278a1882d30f0c094814f0ffe088c2e6892310ba24ac2db8169132e08fc2d083c9189e0d645014169823e053c3ff82230b9a247c454892312ce217449585b707be0f8c1dc86e1270a313c0a1814b02d206c425b88ff113a285c1bb87c927fa1f6c3ec85411e72287a4c5c3df07c6286c7f48a608f930f7c1f192c68dc3053c348c99d0b4307dc058823f015a4f1c1e4805729990ade1e1812914260ee40eb80bf016a29ac5ca89a883af053c11185cd125616dc1ef83e3270a313c0a589c7144d05de0d6814f0ffe088c2e6892110ca24ac2db87c9137204a4520838b02ee284c15b89a9016a0b446278a991f2a289a0bbc14f0ffe088c2e6892310ba05dc50c8149069a05e20bbc7ff035a053c11185cd124221943e4812913721e0c520838b0b42075c491885d07be0f8c1908fe91f2a1a440a580dd02ed1a4654082d1141516860a787ff0b9a248c42e85a1056e053c4d38bf71f2a0d04b3b89988b43053c3ff85cd124e16dc1ef83e3056e265c1dc868d25ed0ade11f814f0ffe1734491885d07be0f8c9fe87db07920d041ac81790902050c0a48541143d00ce01985af135900ce01985af13c900ce1148a5d0ffe053c019885d12461732019ca5d07be0f8c0198fe90b8e053c2be8a30806700cc1a0834d1486355c4e9403384521ffc0a785cd1246259c0198e750b4100ce11487ff0b6e053c1e988a1006606c42d081490e4a0214b3695af02f21d5412480ff0bfe09ec3088037004e4e24427934701ee24b42e68dbd056e247c34895d88b4316bc4e941b18dc21bfc3aa40339142053c114803302f2052450c4033829e08a43ff85b709ae009c2e6891f125600cc07e812f109e03dc0d88a510366286415bc725010a35343aa41b187a60f841f18e930b4227544c589d303624e74ad740339226009c26b814f07c20f8ca5f8a511d2616844ea89dd13a657643ab8085189e56bc15b860b01fe00cc13d825d025e215c43f500d87be0f8c0a5814913693f2e39289b49e730f7c1f18fe906b25b645194a0b87be0f8c5018fe9141527761ef83e30e461c944ee4d8d87020e0c0fe87d9079935b634b8f38995f29ec7f48a209507053c2828a3094f3053c20b956d045226b2537c14f146127266c684e509b249fa486c6e71ad9053e999814f0b8e5bb4486814f0a8632bc9b3854d137524360a78543121a29e453790791506154c4e44a839f9626fa53cc5450a9629e2537ca6f0aa22a0a486c14f0a86403452685451491151e48683e8829f053c12ac5a714a5053e5298a49264a505c2a38a5b2836505c9cc85a9029e297412a9176a8370f741f183170632238aa0bc543282e41e452654178a86505c8068a4ca82f2924a0b93331505505e2aa89baa7ff1e143c18a3484ab0e2c1c9825514814f2e1d983b90252283a675ca871d2628da48dc80908fa))) (q (ReplayFast.packedGroup 6 0x11ec1ef943b0d1e129c2d58145828a205452341458066291c23d83df07c20f8c0a28473134617dc53e468f88f600cc1ef83e107c6298c2d58145102a11cc54389a50bef120cbbe432d8bf200cc38f8a5b07ba0f8c196856b25c50cb623d85f900661c7c00f83dd07be0f841f1832d287617dc2d98e93145e28dc0a288150d1b266c2418a388bef0f742fc80330e3e0cb41f0847b07be50ec00f8a5b0b430f4c2c5c3df07c20f8c28c84730b0a262c53689d929be26f2196c19308f617e4019871f003e296c01083df07c20f8c38184e314763a4c54685b3094e2a14239858514da05042d041938bf200cc38f8a5b07ba0f840c9856b25a5064e19685a5065a16ac2fc80330e3e0f842c0832d07c64c0427091a503ce4a9c0f283df25e23f6c0a7930508f60f74229866d0b12064c54e92708b1304c423d8a5b00660f7c1f083e30af23fa423985890ff617dc0bb8a870b1629922fbca5b0ff617dc4d98a2104523cc4a538ace8bef296c3fd8131003e1c940dd89bd0162162e22d94bd1e6106ee39281ba8b13053c54a89cf1452201411496f68b0315ac52d432d94b60cb42b5c70314b90cb619685f900661c7c00f802107c20f8c98084e1234a16cc255c1410b0a0f4e52684a706bd0cb600f82558b020d7a0a1c8050b91035e0a783e125fe174c98240bf8e4a0d1c3aa409d8d861b4200fc01f0b5602fc4eb401f828602fc52d80d713c200cc4ed81f30252007c1b685f70532290438185f9013a1c7c01083dd07c60954908920d09c24534572814084ab02fc52d80d713c200cc4ed81f314821c0c3c285f9013a1c7c1b6814f00420f741ef83e314622b940a0857914f23fa41b782f708da48d20ddc34d0659050e0198a490b4a05a40dd8a5b01ae1fec3c283b5029e0f7c1f1870314a616dc0f9812914820f4c3908725114a150450181b30286055c12a8229272617341c58923123e217441a80b50d210f4e0f981290b4a12ac1e98a0d0d2e1a345318815151112ae2db87030ff61e141da814f07ba0f8449b8933124e25cc2e487ad08f619b4057845287a707cc52081290e061fec3c2814f07be0f841f1868907a612ac239847908f6083c2e48541124624843ed896712b65ac43d7834107162de2255c98d22c6281a1e9c1b303e6290411a8785102a0f4c1c5952887a7207c38187fb029e5c8c3d7822d12f225ec4b38927116e5ac42e494e906821164ab5899e83e71e141178f6e83770f7c1f18fe902d300cc0a781218aea28c206bc09d14b902fe04e8a5d037600cc09089bf017e088c110821f14e62904bd489a0817f04840b4856b037600cc52f80bf0722296c3fd878503560ed42558a0902521624344868b0d1e1a4c1e988b101ae07cc43843d3806606ec4c7839114b61fec3c283d312fa1ebc9ea900b0dfe24c44a4867081af0e440d5886b1162076c06b81b700f200ac07d828b2a9e04b22c4c3910ff61e140d583b50fae5af443588bd11621c040ed80d72c72388c1bb44ab87221e140d583b5029e0f741f086970fae24dc4bf886b124e256c0ed85cd201602445188a730cda174c2294169837600cc8008145102a28244d082d114ed04860dd80bf0722296c3fd878503560ed4019821d1ff6048450484ab14be05a40a280b5134105a60a783df07c20f8c9c28a73091e1674239847102d21a24a1144ab8b7a35b2090c0331ff6087452d814f200204a452f835327a604842de8a73117607ec641933883770e4452d87fb0f0a07242fc8033013a1c7c01083dd07c61c0c3d7897d117a06ec0a09471074a29044bb9638837700cc2fc809d0e3e296c25587fb07221e1438187af12fa22f40dd834106c658e452041bb87ba0e4438183e328e2053c4f487fb0f0a1ebc4bd8869082e0f84581858912060d4404882a90376114a2c4c3a5148112ae3c28a5b0ff60e4438187af12f621a408e948f14820d8c18b95ca813b168c04e44a98066053c2bd8a308753123c523409d8b52027205fca5b00660f7c1f189a6813b296c0a7809d102202fc543880514621a0c1d489a5045a12ac23d85d11246259c254803314820ecc2bf44ab87521a0c3cf803307be0f8c2558a4119620ecc4aa81ff0af21fac2a044ab938a26921d4c683075112a652d8a87100a00cc0a783df07c65ce42ba87eb1fd21b34b538a2087530f741f080ad2e0502fe04e80bf14a50de60198a48817f00cc52485b113ae1a040d9878914b6053c1ee83e10756247c49088a9122621942c58589095612a405f82af02520e34a47890327a24f4c1bc84e100f60d1ca15828b268a0b9a05fc14f14b60eac4908865120a205434083dd07c229bc05f8a41071a240c9e98091068e5c0c50582cd0f9102fe1118a5b100a06cc3c485b9076a1acc1d480be8d67053c52d83ab1256088c0d985b90d66281c50580b7189e2642359ca5b100a0ed4019814f07be0f8c05a96d502861acc4c58697290e1c842a08eaf0af11ace0a783ab1256088c40281b30b720ed43928c4f290e1a5c75789bc817f267c4cb87c91d5e02fc34b95e91329027652c8a93013a2a1c3598a632002051450682d113491ace2db83b5029e0f7c1f1847d0b62277c11181ab168a24ac35981291482283475780bf13864fcc6278cae8d670b544fd409d94a62a4c52d8033029e264c4ce814513321a2c3468a5f140e2414094898b068e) (q (ReplayFast.packedGroup 6 0x335c12582e3077e007c00d83dd032e06440368b0329ae03143b49747066605da06bc01f029e4f4a00fc01f1522267200fc01f068200244fa8a190686051200fc0d7068200242f98731003e20644dd96cd0ae6191c3bf401f803e00241ef83e31fd2035c4dd8a4d13ea294c11c9449060605541719493265a0bac524817705aa29620bbca2d045e00240a794d7050a05dc52e95350e325cc43c7847b130a29420bbc22f27de0e3c1ba4169ae2653fa00fc341003e29020a2d7a11481050e4078f6a81af050c06b8a4082870d04004881b02430e941e540d7869e27d2058c61702021a82019c49f01e90086398833c803f5e84004c0b10012007c0198a590d020082019c0092b1205ec52082cf14090086010803307be0f8c24f80d70fd65ce453740d78ac20022058c0210066053c09080b1133a296416b89f481630f7c1f180b102ae15043f187eb0fb61c8400486810da20024340847b016200840048a5b029e0ecc06b94750dfa05144b589270286294a0a2ca5b1482201c0a789d10ea5035e1d78008803f007c51640b1804200cc0a7857f146100862d4800994ba05a452d81930b7a1fec3c1814f0bf200cc38f814506f21c0c05881f100123cc44b981a501ae117c49987250e465c6c01083dd07c611142d592db261a4c4c27081e7235e119450f40b180120de452d87030ff602c40c985bd028a17e4019871f003e0f7c1f083e3146e4f2c0bb8e93150e3cc40f28973050e117c97f84452611002600481bb03d2053c2fc80330e3e05141bc8a5b0e0605e40f880d70326069422f87fb0b7a0f7c1f187af12e624cc39284a91fd228620f4c14f0bf200cc38f814506f2296c381817903e2035c0c981a508be1fec2de858502d21e0c3d781e912e624cc39181f683d305e40a785f900661c7c0a2837914b61c0c0f880d70326069422f87fb0b7a1ebc4b9893306b607a20f8d0170ba63fd20f4c585003e296c39087232a020bac51941a5829e0f741ef83e3092a174c97a417986f2296c38187fb0162064c2de801f029e0f841f18a37279605dc7498a870f061ebc4bc897312ce0a1cb588697141e04a41a889fc801302c4529837914b61c0c53781e70716006c2f981790252290413794090bf200cc38f814501ae194c1bc801f07ba0f7c1f185d325b64bd498681a523e613841228617235e0bec004924482f3079c1c981790b0a174c1e18a5b136e0de438187fb028a17e4019871f029e0f741f192db261a46f427082272d8e16ac4e941e787be0f8c7f481e702f3174c0bc41e787be0f8c7f480330ae9079697a844525f906ee3c18169803e0d7a058c3df07c602c47f485c702d102c60a78a5b028a0de452e81431246259c00f80b1142a1c94b58834b13d502c60a78a5b028a0de452e81431246259c4938805032616f400f81e5076e1c940dd96b106820d1c1a581291482079c49b878301620e64ae541e78d2e279a0f2c3e307c23a4c0a78a5b028a29740a1892112b607944028a210f063cc43d7866d0716079c094839313a602bc80c41e78066296c4028a5d029e05140a1878314de249c2e381930b7a0f7c1f189af14061a5c370893683cb296c2b5837883270de452d856b0326294c52e801f06be053c52d8145028624844ad892312ce20140f281930f061ebc1c58a6f06f2296c019814f07be0f841f197390aea1c843ed87eb1fd25ac423c8a1906820d1c10083cd148107960c98379028a007c52d814f07c20f8c5368a2f14ca1fec74985b70286298c491891f1242249c3c1890712ce244c4ad8f310f5e0e2c0f2898b0e46129c29481f1297d07963fd814f076e1c943a989372d621abc1a0834714d22fdc520419387520de452d81790b56162a0bcc379028a17e4019871f003e296c1f18a5d07a61c0c98641458066292423d85f900661c7c00f8a5b03260cb40a2858102f207940f384570b41079e270801f006600841ef84ab233107960a28033003e09542d941798b0205140c9847b0bf200cc38f801f07be0f841f192f908ae05e42d98e93146e28bc2e796fb0d1905e652d8a5d0ff60f7c2c085f900661c7c1f192f90326115c803814508f6007c1f0858b06be291c4eb8a4d08e21c8c34496ba828b0cb423d801f14b616ac0a2870309be13ac51d8a9503720e7c0bc89cf046204ec24081eb14da02ac3484179856e053c1ef83e304524034567892310ba241c0bc8529069a26d20a2c5ab065a064c23d85f900661c7c52d814f07be0f841f1814526364be422b81e503ce15e428c8473131629b453281bb1379079e017811d07c6053c98d81c908f60f741f0816503ce429c0cc8b0303d2114c54e82a9256d07a61f181e9153a4ada0f3c3df07c64be401c81e72242114498f860501ca4d3a0f3c07b01be59920f2c32d07be17e4019871f07c6051497c9007029e4c6c0e485a50b56064c23d83dd07c246dc0f2912108a601ec016866d0b1205940c890a701be00e4b3241458b4a16ac19681930bf200cc38f8a5b09c2079c34784a70289079e2d5847b07ba0f7c1f084571f7a46640f281e708a619b422c8a8708fa1a14544445988b2160c2538a5d0262053c1ef83e30ff63cc44bd8973124e24cc392817708fe11f496e87c91482051c9338fe914490cb619685a514b615ac2fb4691902a26ac2418a9a8bef17e4019871f07ba0f8c971832d07c2) (ReplayFast.packedGroup 6 0x286e342964694330c4c185877506ca0c4417c8a2713c20d9c2e08205041a07ac2df87df0fce1f142d984d713b61cfc1c282ad16fe114cb4686ad1432179c2ee8a2107da231c4628951129226b45128671205d28662e08205041a07ac2df85b309ae085c07689db143a286450d8a2995c62ad457d4a1b943603746fb49e18fe2085c14e936905561f7c22380ad13c1289e2268217040a03b422587f1042e1f7c21f86d10c8e591c30f82c2944b177436f870f1c9a36d4782816f130d28867cf86df1de9287e0b781d5163928767a394011ed9286e50c80dd1c5a59bc71f8e0f02de1f2a50ccdc7280237c250ac5bf0b865672509d6951d7928461ea83d71ee523be14088ee941f170c2e08db52cce3762506c5030b7e170c3ba85749213141448446138026150c4ca8509042616fc2e182050a2a06741788b810c25282e282850f1f1528260239648940f5a547894a058c0237823e1c6070f564d5477087c294073b7c74249fd8efe56724fdcaab1552152c55749f58a0a16324f5c319079927a6ace81d893cf5a5477649e5827a2d324eecf4113ba3a124f1c047227215c403749e18da2591a187cf1d04261fb419d8ef503ce0c3c50b49df85520c7a322c73f0c8927760b68df093b7276c01780291b4d276e73180271b8d27364e6812c93b31a1432549d782e609dcae449d582e200bcb3a49d382e251e2322c6850c89269e10b8213040a08344d349d1acce3eb24e7c5092c0d271e3f882172c8e271614e9368938717bca7749c1805e32da417c02f105d26fe28d93c0937b063c03849bb833216fc2e187750af926e67bc8b7f1d8d26de2e185c11df2599c7e449b5ab4e1c2a4d9c5c30b823c3cb33900493631c342f39358935f0ac46ed498993122fba4d6cf6d2bc63bba4d5cf9f205e5d9c7ef49a9815a4f1a4d3c1d91bbe05b473b49a5878a3d724d1d74704f209ec1898dba934305bc0b88dba933f3be477f84571ded26760038e268b1b1da4a42445b8a36115c290845b122a16324cdcf010a363bda4ccce530a2a1dd473b4997842608143b4876b033d265601b80391145264e36e86df13233e1cb4a8ef4931f1f643f196b4931b2044aa0498b92fe1dea4c4cbcb17a9261e5a88b19071e2c6a4c2c38f27a525fe38985f68f5b204434187ad0da125f616682d3181525e636f86030f561954386895726be03dc69549778202138425b486990d24e924b7c0d12b5125ae1188c9d03d5249e0678022920b0d6ca9f49038156528a0d6c1ad297e58dcb1c4475a7d211d402948ef80720394ab78da280030004006812c8973040425c48e38f1e1f1245dc78d0d9922c630393e68f1b1fac3ee87788c8717dc3c686428ec7187c3b1937b1e66199c2fb463f8c3e191a31ec63f0bb218f2178c0271e29002600482f0914b0024705488b801238423eac0090fa921ae00495669043002457541ef801207ba3e8c0090fa11e4e004879289a3002426841c38012070a40cc009104120560049798836b00240da40a9801202a23ebc0092e951f2600497ae8f8f0024a8447b580125f1233dc0090cf51ece00497348f5f002467f47ad80125bba3ccc0092d911e2e0048d5e8ea70024b6b47218012261a380c0091d391bfe00495c08deb0024aa946e18012570a359c0092b6904de00481368d47002435140a180120282350c00929311a5e00494808d2700249e2469180124fd2347c0090f151a36004933e8bf7002499e45f980124d02011c009004517de00485fa8be725449c194108b9f0f549f6802d29a1162e2c5889a8b4318149a7458b91e212222c4c0ff0dbe38ea196c32d08a51616159800f0431160e1058ffe86eb088c1ba4581844629c21b0c80506c115ae3028cc68ac309dcabc440d8be2103228ec96f157908be37a8b4882a7054ca21422b845e08aa255c5bf11dd12a64068c88894f04c4736449582623dfa240c1311ba911ce0988fea88cb04c4751445982623bf2202c1311e4d0f8e0988ed287c304c470f43df82623fc21eec1311f850f4e0988fe0876704c47fb43a982623ea21d3c1311fc9032600480c8873f16e428e4379844652221bac7ff2a850d861a6968286bf16ecab44333848e222a17ac73505e90cb62d28428863704c47a842b782ae5f2a143cc8f0af509be1c081fd20460e0a12ac009047207dc03395c1014254ea0fbc00901e2529406180a083e31ed43e387b283d3002418d41e78c3e51720f2c52d2a3106ee36f965d0e15069601786072c01064e2b2979c82f717846b3414f805e053a0bcc7eb0fba1dda0bbc72d0c55053eb4283ec828b461c99488e313c504a600487950f325f1206bc6850da100ce6248ba9186259ec626401b82c21cec93b8eea8013002400d92631481006e019801b13ea0b5406b8a40803f53f4104898880372a4400f89f50036296206bc009103604a200dc99d0012205c00d85f304da524409480d7148104a6b1f800881af0b1c502401f80120d7452c8129003e00ce4fa82d31339007e09480d70012006c03780330042524c34f83a7018a007c0a78a532a2e53fc4eb8a2d071a4f4a019c01b00de00ca094c0091482206c0949493080a008206bc14f14b228c4004857314a60514004836102aa335c7d39715145a275c1c680d6828b00242b88a490ae6294c1ef83e31fd2293418194930d3e1cc41b0944902aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc7398f871ffa09dc30a8d0f04fa2e12151c35117a509de4208cf481df1414287851313b607ec26b80ef054600dc13b89d71cee269c0808714854707ec28985050a1e276c07784d70b8617141ab8329054620dc4208e45104e232ca4a83ed1cce176428d95ec86af0f6c73b89a71e160404a3c8039025a177c2ee85d90c0a213c80a882711ea209421c83fd0972104c7e74329840a084c2898505033e03bc2e185c502e60a8c72294951cce18dc28d83290e362e32194c7df0b8608141a889eb16b10a8e26b81a982022752077c50f0a26135c7318a0b086a213c42888f5107218546fc84f301730c1c77a403f895a07ec316803f0a2a0c3415180b90a1e282c78e89db1b8e3e1c0b8843504f2265438840b983f618b428a830d054612b43f882170fbe081423080b91e5a3c74226843f0896380c79480ef0d961c1479d40b9840a084c0fd862d061a066c28a803f08c209ec4ca8027095a05b40318837268e40a419180b9060e3c0205cc03f04f618b428a816d132a009c0318837268e40a4191883d270616fc2e08101086a049c05c81c90bfa16cc3df83071e1d02e608083db02da00fc13d8995004e091428487df0b7e08142e08063106e20f44209347104a4e0c453894320522c0405c812706ae18ec1948347039206a43a785b3270a1f041e68b5c88c307ec3168515061a0a8c1f88dc685470814109819b007e12b42df85c308c215842bb82a28ac3180401782050426066c284862d0b7e170c4ca827b0c2615842bc873f2862250441f88c900c6260c0b684e11e59158610b8213040a08340ec8ffd0ac25b72230c03f095a085c1098205041a135c28282a3132a260c13d88cb0ac2210417881d8854700bc6dd8dd91bbe4dfcb8f843483f70c4c23082a303f61b4c188830b0a67118c28184ef145e3e7a230c2a303f6278400987f10fce1f7c2e2844d06160c4c7cc8f471b8e1f147cf87ab088e10ec3658f811ef21adc62c89a31aa50a8e4f080130a2a07ec230830b06261f7c3f387c50a66135c36984ef0bd6180401785430a120fb44618829054604046ec93ad20090a8e00986010a2a00bc3ef87e706260c2c3e2853309ae0fb446389511196216446080f701220f941ea87f1025e111c21d86cb05463da480286dd1f660ba417c8f0e854723144a482a31f923d647f186530f5621d2151c8cb10b204bc4638951118223d428485bf0dba38bc2378a1d1e9e3d4c15186530d6e2a3c49645eb9be240bc4c188c51292111c21d8ff9266a3f7a299c5bf0b82119e05785b288c307ec230831106260c2c231c7e70fbe16fc102820d0b822d82230c9e10026180428a86d309ae141427784612cde38fc713947902ca118a230c6d309de141426b89e10a2a00bc1ea81fb0026119c460846116fe14cc4ca85eb1dca401408087648bd7278400981fb07aa1b4c28284ef09ae119c4608533118620a428493ac8a6714246f88dd91bd636c436e865688cf260c7f68dea88c3278428a801303f6135c369850509de0c2c23044638b7e170c36e80bd21e111860178a05132a260c46088cb10b2213447488f5119a180401785091b123da47a78f6d1eb250b403d86530dba0404299938908de25dc23390f1025a1fec3d0821d0396091423088a283f71b4c4f0851500260c442da866d08720c2c155844b13b624bc50183d50c02283426b850509de28144ca89831182232c46688f510b221344748d891e9e3db47ac807b0dba0404299938908de25dc3e590f1104a1fec3c1821d039655dc0b387230bd609144bd897312661064451846303f523a60ea812f002223a2502cdc11be237649bc940f14092836188830b0556081410681eb0b8216fc34385b29407081410681eb0b8a10e40098217125e3d1c6e38f7903aa11140778f8101be2acc55d89a384f6115c6fc46d393c214541888213040a08340ce8a030da60c2c155892f03d6268c7a38f8b143e371a4d1c9e11406283418889db042608140ce80130a121f7c3f68a150e7e1ddc4d1940a941b278400986010da60aac188830b140624bc21c89db0a2a3d747e7807b07d6232c42688e88da70c2c4f087df0fda1b4c18987e7041a280c18885c1141a08140f585bf0fbe1f142d985172d2a135c4ed8213033a278428a85bf0b86567480e8f5d1f163c1407f8a18941b27843ef87ed06260c2c3bb831304260814188819d13c2004c3f887e70fbe16fc2e187c5088e1b2cace901d1eba40547f387ab0d6e34e2501c31113c21f7c3f683130eee112c2268213040a06743f882170fbe16fc2e185c5087e567436580ef0dee3f9a4f0c31104260814189830b05f227845018a0d033a112c50683110fce1f7c2df85c3040a08342e087c5144a07ac2d984f72b3a40747ae8e2d202a39dc9f18ffc944b1fc410987df040a1fb422183cf0da20daca3e833e940727843f887df14060aac22386d10c9528661f4882f1196075442c8da1166e38b2501c30b040a0c4410681eb13c20be418983410fce085c3ef85bf0b820f3c0768a191fa2059451282ad0f8a2dfc2d984ef0c961ab426b89db145a26ac5014a2d945e3cdc4628949145a396c3e18e80945f3d1c7318e0f1f324f8c7c34a2d8e9a1f2a513c60723e919e633c86d09433084c10287ed033a0dac89c833e93c3085c102836513c203b450c8a258fe2085c14f8a21a6d2) (ReplayFast.packedGroup 6 0x2e47fc8ff31fce180c12f8fef1fc50fde2af81ac84bf02e40d6843f1ff21b742268e21007e2e747d5851b09b60fc42888e6f020200ac26384b6835b06b47c5863b088e383c35a8e63005600fc32b80d304be2e747b98a1101723e7c4c9842d088a3de47cc86030ca614cc17f809726fa3bd4421884d049203fc43b83f710491ad601f85071731195e31d803f173a3dcc50880b91f3e264c2df85c509465f2421684450d5a3a6c7bc8f99048a185c3018653125a25149d1463b8c763de47c086571c1e00fc5ce8f7308ae085c10285c501e61e5a32bc4510fe21f7c3688f810b8a18ec2df97290ded18ee21d84391f021fc410b87df0b7e08142e287668b1b16fc2e1835d06b656720d6c543017200fc3ef85bf0b861fb42e085c52bd63dcc0d6959d0ef61ddc038978106ba079c74d86570b1a2da45a38b2f0a3609347c3863b1679195e2a187df01721fb42e185bf035a56743bb803f0ef60d740f38e9b2f0201c42e295eb1ee617046918ca51882146c1268f8718ee18ee26a94910c2717c4323458d86ba1fc410b85c30a9a30fc650824d061f0b0c63a41ad81723e7c0d6874b1e3a0d6c05c8f9f035a1d2c78e803f0e8e004c2a1830f031e145c2e085c30e7e32fc26a801900da16fcb99864b03ce3a6ca4881b308b732941268c768367152cb75824d194106b6187854304260814aee8543061e02e401f818f0a2e12944c88e63068216340b285c50b8657ac7b983291f3e264c6c58213040a08342e0932d06c634446968d2719ce06cc38587090c0606b47cc8bed06160aacaca41b3901a03fc2da895712ba03dc42b82e9025606cc1c6878908b624622c6c7df0b7e1fb4b678d32861f02e419480ef8a861f7c2df85c30fda03bc18744678c2e24b2187c77b1a3902e601f82130b7e170c10285c5095a3b0c7c380b91c1e10ec7bc830f0626119ca9b8f730b1a150c28d819f0a26111c7c084571a76351431b85511a8d16362338ec3141616347c544679d8602e4707843b1ef200fc3f887df0b8a004c2288b9d1f323dcc2238f810d9629d2187cec30b7e170c1878a0b0aee3e2a187c5bf0b86567476180b91c1e16fc2e0871b0e32119a05cc0b90e36170c2df80b91416567405c85130a0a084c1028786817312b47618f87007e084c2df85c30fda171405c8f8b0c26398c00395371ee618ec5cb8309031e0c3c19d889b03ce234c4df8e9a8c773b0c7c584ad1f0e171401f95371ee6146c3c08f470ed63c7430a86378b7e170438c968a8c2b1f7c10287810ed60f343f385c3041a185431b8b5906121c641c28b8f071e2d4a31bc5bf0b86154c69146158fbe08143c083cd0426170c3f68cef16fa0c241a2833b1959184e76180b91f1612b47c3803f0b86171408e8b0b0c2a54dc7b9851b0c261dac4cb8f1d02e22df230acec31f1616fc2e18d1d0fbe1fb4189877e8c273b0c05c8f8b023a084c2df85c3040a1e1c5cb40b99d86097c2c68007005602e212fc07b00f226e205cc4ad1d863e1c080803f173a3dcc2c697470082242478e801304f209141ed883110fe097c19180b88bd707242d945df81be4d3a2bcc4ad1f591586bab8fe3095a5a547fc8a271dfd131e08086dd09ae23fc47a885912ae26d409644b98b86170435a42fb967e0bec78043579eb25a54777432996160ca47cf8e8509b22cfc80443299616139426d8e63167e3e1a0fdd7370a8a154c5b440ef8b7e170c68e8d191a2a0d9c05ec54d16cd00fe0fd803f01de0ca405e8f410b7e170c1ab84ef0a0e15f47968e530a061cfc36e90f11e390d5e10b82130fbe16fc2e18205041a1fb43bd89e8817b0d5c13e80bd06522cba230ce6f1ff23f8c4728f80817b03bc23085070a06276c27783570652135c01f81fb0b7e170c0b680bd13b91186194803f03f61f7c3f6877b08c212e420989a6897311843f681fb0fbe00fc3bd83570652084c3ef82050fda4f644b8827d06762cb417f89a488c307ec01f832906ae1fb43ef877b0b7e170c13e8d968827084c3ef82050fda0c1418b8e3486af0ca42df85c306ae15f401f8df101de13bc6ec86dd0a06371c303850713b6135c79a43578fda07ec3ef803f0ef637c46ef874b0b8616fc1948d97042608149ec897104e20cec5c182e305fe283c6e0851b078a33e205ece731cc61b7405e9400865303bc0fd89e481df00fc0fd82130b7e170c102832901de066c2bc8b97134e170c2df8579172e407473b82771ffa138c5b340ef865203bc0fd82130fbe08143f68305062e0cec1e69485034625c2194c03f03f61f9c3ef85bf0b861fb42e0877b06520c5c2bb813b0b661a1c3e24329807e1fb40fd87df152e1dea0d4c5bf040a08342e081a884ef16fc2e09695063e0eb41d785b281df16fc2e180ef0aee03bc01f81fb1e8236ec2df85c1169a04ec59f850b0b663cb478e879f0c0e137c01484c707d903be01f81fb042e084c3ef85bf0b86081410687ed0ef6068c5cb81d8807f09dc18e81fb007e004c4fa89a7095a3ff473b82050426066c07783f11f1613845b3427781de07ec10985bf0b86081410685c10a86068c5cb831d06321c640d4c5b3015e07aa077c4ad03f6135c28285130a1e03bc6dd8da71b8e37640d48dde81df1414287851313b6135c25681fb042e084c102820d01de3cb478e81d91ca62684b4040ef8a0a143c28989db095a)) (q (ReplayFast.packedGroup 6 0x10405c83e505560a7c497814d1d9d0c5681784391fbd0c3e80e84ad1ff90bee020847b0fe21f7c368947c83b33a845bf8e8881f3363c05c84eb0c0e1bf446389511196216446080f7005e3ec412f8fad2d2a3bdc36f8a27073e272c87840ef808211ec3f887df0b7e17146208c3b08fa035c62140bd8172137c30093811196231c42c895104bd010605e80b907ca00fc2df85c3008203bc07c8fe70aea15f40c884d70a0a13bc0b2846081f302e42df85c3088e07642ba857d0a0a13bc0b282fb061e03e471391671c7d0c3e05c8f2d22ce3d0207cc0b9005a0bec2df85c30afa15d426b84ef02ca03e400986012eae51e465b874d03aa0bfc7ac40f9807e16fc2e18575042608143f680f885f700fc2df85c30afa06442ba8213040a1fb428a8e5301f3192c4f180f883b3081410982fb023a067c106821703b200fc10987df040a1fb4ad2833d27b251ca17dc4471c5a083410b8213040a07643f680072272192c07cc33d209e51ca077c041017a03e407783111ced03e6258803e81df02e40178041017a00fc02b85bf0b8212c46ca80f9062640742758f371182232c46380f710b2254412f8ffd2d2a03bc78286df073e506487895991a51097e05c84eb005e04741f285bf0b8212949c497490a2e2c1207cc0b90c0e0c4c80e40ef817212b4b4a901d144e3c12020c0ef06ce03bc0b2873f01720f9401f87df0fda097c3bd81910082129407c975709c218143038461088a40ba07cc0b91d0a39bc26f82fa808300fc07787ed0fbe097c3bd81910ae21de40b2873f0b8a170caf580bd01720f5410985c1061e5a5426784cd067603e400e86d70bea079c21483f71d0a26647338e6f09723914735844704920c8c0208df70dc600b418a43f78b8a170c01f95eb01720f5401790f11f823fe47a08f131d763f7c22382490646010471f82e7062b01eca8a430f817216fc2e090091ce6181c640802f09d61e7c2f58cb684bf03bc0b2873f017212b412f80132e8e14243008515005e5d5c79682792a91097e3b481ac81df03bc05e8313170e085c10987df040a08343f681d927b25b048f240ef8e7e02e43ef85bf0b861fb4077877b0aee135c28384ef04be39bc7398e8505f7111c36e8df7005a500212fc0b9007e084c3ef82050fda0bec87886dd04be3cb217dc03f04261f7c10287ed1e82097e9ec91e52b4a0cf2077c0ef06821cfc05c85bf0b8615dc3ba84d7002614542848601005e0fb44618829286218d41b2835d04be0b54671425f817a00fc02b82d510122d5ca6a8c9281df1f7c3f68777017a00fc7f380710fe2085c1b2835d07ee0b0cb9d86c715e502f605c83e5007e170c2e085c5061e097c28d8315098e02f4256832901de0bec39f85132b1a5e0426a85f10dae17d432390f108521ab436389aa8a270c542a1830f04be146c26380bd01de06b417dc0b907ca12b419485bf0b861704a12864b197e1b1c26a80f928f21814303902e81df02e41f280bd095a0ca459f8447007e1fc410b85bf0b8637dc74284b9005a1b7ca00873f0a961d2c729858d03ce3294b998e45049a0b0c63b40bd888e02e41f285bf0b86389c01680ef1ce602f426b83290a8a152468e863716d902f62a180b90fbe1fb405e85132012148439f877b28021b7c17d45218b7e170c09e959c81df150c05c83e5042616fc2e18205023a2c2c07780bd0e361e1cace40bd8a8616fc2e18d1d1a3206b405e40ef81720f94585811d0a86145c07744c7861e097c28d8fe3061e097c05c84ad167e5a547fc8eff1cde1b7c513854f21e10c56009830f04be148428d80b907ca145458593811196231c461885912a220a418a84c70ac212b4ba3831326fe3cb22b0c0b907ca1454585802f061a004c30085430fbe1fb43bb857920125a5478980ff025a274c097854f0ac23d022bcc0b907ca2c2c01786010a8616fc2da85c50e8e43c4b0289cf0db61b5c2bc85171b223f4c6a18d63123632da2bcc0b907ca2c2c01785c30b825a5426a80f913a604bc776856183aa0c2c4d644c79c4e12b4b4a8e3f2c0a37fa18ac30d0a86084c3ef85bf0b8608143f68315033e27f218ac0b90a2a004c187860104be150c3ef85bf0fda0c4c3bb8447284a1582187c30f062a3eac2238e14862b2e7401f430f861e00fc5ce8013114602e4300802d01220c541f688c310524dfc79088c712a2001c1898fc12c0a3732187c0b9007e1714a9b8fab098e111c70a842d088a3e947dd807b061e3fb2263c0b907ca0ca426c8578861f02e4302802d0b8a16fc46588c5109a252404b88e72745097e2e185bf04be567412f84c7007e081410985430c2a067c3f882170b86163461f836303ce337c163830e8c2b16fc2e18533827a3472263c1650026131c28a45118b8604f46ac44c78172180428483e516164e04a3c893f1181109e02394ec87ef00fc3ef87ed0496079cba3877687cf0e4c48c431581720f9419484d9161612b44ce425f8a8606b42a185c304be34542a180b907ca1f7c3f6832909b22c2c2568e730f020c547ac877f0c2a3cb212fc4d7007e1fc410b87df0fda1c6c3bd877706ca0d740f3825f00e2127c161973a84bf02e47fc8ea50c0e4f049d783e6835b084c2df82050fda1704996842706ce16cc09d819e817306b422581ad087e1fc43ef86d1035a02e4226843f0f9902e60d683f7087e) (q (ReplayFast.packedGroup 6 0x4c08080b909c23d744ea8f16801f02e401780130202138407783e9119621640968165109a230421d8411001e0f5401f87f51c7e1d9403c809700624e9a077c013020202e4270800f0b8a00fc0009537005e01041ea85bf0b8617040778fdf1b363f0422b80f907d220bc4608d0b1a12341c6868a450a4e16b448b8b891a2503be05e80b9002613842e2803f000254dc01783e91182232c41388f510b203bc7e78fa5086a26fc2798f251d42282477c40ef817200bc00984e107d2232c42c85c5007e0004a9b80ef086a03e41898f2081f302e400984e1005e0fa446088f5119a209c020851b08ae06a44bb40ef8172004c270802f07d2230407b8827017a00042e2803f2a6e01047d88b751d56079c1908a170a4502f64fa80008027003c2e2803f000254dc05c802f00820f94009860527f6230441388cd017a03bc2568fad1f92115c5ba86530352106475380f90022079c7658f0106620c3c7968b0b13a503be05e80b9005e004c9fd88c1001e3f7c80480ef140d02f605c802f0082004c9fd88cb109a003c208843b017a1fd40a68e3e817b10ec5bf80b9005e010400993fb119621342568ed7029a389a009c00f017a0c5400984ad0872401205ec00f0002047405c803f017a40bc80496951e2603bc46088bf203a26ec4ef40ef81fe010400785c5007e0004a9b8fc108ae209c07b88cd16ea06a475d80ef05cd02f62e2803f000254dc02084ad1f5a401422b81a51182209c46681a9017a03e478041a98bce178c0ec41a58f7e02e4017811d07d2135c18c81a881f303fc2e2803f000254dc7d68041104e03dc5ba82e71d4e03be19081e680270c542568fc8801f003c05c8607005e13ac1f688c712a2232c42c86fd0b7e170c12f86dd2eae38cc878400f801e02e4303802f09d60fb446088cd104e171401f80012a6e010405e80ef13663bdc21c89b704a22dd40098e8d0cbe187c2fb86d70c8a43c2077c0b90c0e00bc27583ed118e25444658859118203dc000862d01de00fc02b85bf0b86170436f8a2701fe0694371891d05d243c438683b71f6608743fd839f2656272c1ba8d68817b233441385c5007e0004a9b80410b861704171966713663eb421c89b704a22dd40098ea70cbe079c30f82ef0bed003e05c8607005e13ac1f688c1119a171401f80012a6e170c2e0800f017a03e41238655049e094421d966a84a3010423d85c30b8226dcb09899f08ae2742127c0b90c0e00bc27583ed118e254446080f71196000431680ef07aa1b7c51380ff0dc643c4386892d076e1fec128839f1396258a07cc00f0172181c01784eb07da231c4a888cb10b2230407b80f90dbe289c07f891d05d21c3410e955e81f302f405c8607005e13ac1f688c5129200040098b7f136e194c07c866f19021ab4b1141d98832002c1fe40f9817a1eac1ab866d008211ec05c83e5049e2dfc14e8452817b02e4303802f09d60fb446389511196216446088f5000218b4077803f00ae040436e93892e925d5c2f9897721e208743d2932a801f003c05e80f907ee1e940ec832a87ef02e4303802f09d60fb446389510e1a179c9cf432b812219b4020847b01720f943d58357049e2dfc229424f85fe3af207cc2450172181c01784eb07da231c4a888cb10b2230407b80ef0b6a1b7c51380ff0dc6247419582e90e1a08741db824f039606dc2e79603115d02f605c8607005e13ac1f688c51292231c4a880f9276e1e9405e81d98172181c01784eb07da232c42c88c111ea231c000862d01de00fc02b81010dba4e24bab897721e217cc0e7932a817b02e4275800f017a03e4048866d008211ec3f887df0da2010423d80b907ca346c277845316fe3b5a07cc091008211ec10b85bf040a1714356879a817b02e4303802f09d60fb446389511196216446080f70dfa171401f80012a6e010412f80f90ad607640f38321283226dc5bf801394263b5a007c0b90c0e00bc27583ed118a2524465884d0b8a01042df807927421ab404b80d30ded000607780b9005e004c30095591196231c462885912a22524000841116fe10e405e827907ee1bf4275800f04be11821fbc0b90c0201041fb8283205e0c4c79d43f78fea0c4c75f40bd800210e42088041017200bc0099559118a25243009747017a40bc3fa82838d6e4e8205ec01305065d1c000843916fe02e40179559118a252430080ef07ee003c05e846188c218cc3a3901527423b6a1fbc0b9005e004caac88c712a21d246f386dd08c1003e2a1800108722dfc05c802f00265564462894901de00fc007846107ee05940cc8a2713ce3cb2230c0010872010405c802f0026556446188290c02142431a88b10d6e1b7c4d943f78172180439f863328be13bc76b93a12009003e0008411017200bc0099559118e25444658859118223d4300803f00ae1182000c041017200bc0099559118620a446389511196216446088f50c02142401f805707ee00047ec86b70c6a1cfc007974705063f7c3a387491f9e3c940cc945f09de3f24230c1010dba4e2423797492eae25dc10e893b02962182007c01304ea03ba000c041017200bc0099559118623ac46588591182209c28480ef007e1af413a88a3001e0a0c22b83fd09120004069858687ef010405c802f00265564465884d07ca0fdc155892f00f657e21fbc0b9005e004caac88cb109a) (ReplayFast.packedGroup 6 0x64c02180470a46005c0568b912e4e3e4cb9d8685094a1924bdf857d2b3a186430d86d10fb2070419e897122d20c5c18296e6894b1a1440b871b0da21fac3f286990382140c3bd419387e2064c252864909e2186c2a044af82a2010c0238017087e54dc2928067095e44d48c98617048a0f5c1f884d72e4e152439f871b235e112c27b8433235a469c8cd86030dba4d2a2a6c2d5059631ba2a4c6490c362ffc28191a88a4b05440218047008a10fca9b83f100e204f429245278e021b42292c0710a460fc426b91350a4a1ab434291ad0a0612948d4852722ca067c138823d2e66205c38d86d10fd61dea293c31306160be48d7917522ae180c6b545258c963504b234523a6e25b2c1614521987e31042a68b2e8a2b4bcc95591f107ae0c64153831705520a6c17f82450c2e4c4c88a91a92622483c91f80790056180c32a80ff0dbe50fa289cad115c60b1c56145118056590404c4303a9e20c0c30d86488a13199421442b58caa0ad2266c37f0531004e3c9801282530ef4094804081630f5c05844c780561a94ad040b18dba180c03d802b0ca602c225cc45726f910960e18425011d0546036806f04720fc409e81512bca13f438d864b093e02b4b6184b105fa067a258c0f31f26046c370415180da0fc4209806f027a187c2f882390962192cbd38303265a263c2fd80a302a2534c17b831f05365b0c21587ae8963104c30f86190bde01bc036849f292212c434280ad04aa1b447c9801d0fb2070617c830b2dcd06f60e081bd004512c603683f100de04f411c84b10a06067a258c49f19c217ea209c06f07e219243238571102e104c3f5871b2d9d104e037864900da191c24f88170472104c2b480f288270fc411c820f2659033e25684130856124c23c80cf00d912b634e96ca894b5f04bce864889330094b25447d89324dca0acc1590235118e126834b113d1186100950a82ab0efc0aa803e88b704d40644419a11a037c95844178472031401f441391da5e3a206c4d12d450fde203840d16f50fa6a34865f08a5072e027804b007d00f6303802d0dbe0f5c07f84eb2716289c1e788c1118e0874a0081cb01ee2544a0c82e90e1a05243c287fb0f624cdc4ad8765007a21ba1e7c4eb123a503c79b439f8c463e149f4437583ba00fa1abc3c1077e116c159432b8e5e15b43bd43298aae2014b3693771ce90c8e3c28391082d0c5638f83150dd21bac36286c900810c56bca871e800300043b1430f8002190a186c0010cb50bee0008ee684ef00043dc425f80021b5212cc001194509460008888849f0004ac8424780025eda10cc0010de1085e0008f3284270004a65420d80025f1a0c5c001031508160008eb483b3000437941bb800256120d6c0012b2d06a60009456834b0004a2c414d80024e32084c00127e103e6000869081df00049bd40bd80024f3a05cc00126d901a60008108808300043fb403f80020862009c0010de25582007c7c90ef5001e0088005012d00062e2803f0002003c0039537017200b41f280131cce2cfc35a8311063a0c147d68fb11e420ca47e08ef70dce03e2009c001001e004c05c802d27f623144a480690082393417f83071cb61f0c742404180d2010435a83051e0901a602080690172003c016801327f6230407b8001000e00fc10b8213040a083450b832103ce02f435a831104b23aaa05ec001001e001c0a689f51ced01a600080ef00d239cc73b84ef001e004c336809108c60c2c13b4069967e1ad47fe404181720f9403480410652136407740698a8601a405c800f005a004c9fd88c1104e00fc00080070b8a54dc05e89bf278212e459f8305133501062a180690172003c016801300824fec46088f526be15ac27980ef029a2cfc18b8fc91eb22dfcaf98ed6829b092405c800f005a004c02093fb118215ac302800107aa39ac7228e8516fe185c36f96151c9101a601f8001001e001c009866d0122010423d8217040a011c17d81ad01e601a205ec0011c8a0c1474640138b8a00fc000800f000e54dc05c87df0fda02f459f86b5002640548028fbb09b2146c188831d1e761dec81784130e96144207cc74b2801004e00787f1017a0a7c10b936906221f7c1028013079a010423d809101e6286a05ec0130002003c020809108f61fc410b87df040a3a0414f80f3079e2882009c001062e0aa4740400f800202e401f85bf0b86003c26b80131bee38244398e2c802702f4009843b000239ac02080b905560a740a68e811c9203e430286bb135d02f60008514801f003c00080b9017a181430381a505563a020d2c2ab0bd102f60008515017a053601f84270fe2085c4e240bd8b8a00fca9b800101f202f40098e6681f300040098e44817b000430b82ab053a0a9c05e80ef00263a147408e491cb625e425c40ef800212b418e8e72817b0a9c14e843b000202f4183831d1c9a39ac724890d1cb502f6153829d0556000405c83d500263a047248e8515fa396a009c43b008211ec05c83e50fe21f7c102831105561b449ec9729138d003e00080b9007e084c3f685c51bee2cfc713830d062254dc701831d060a385471f833b1bfe181c0f38dfb064623f40dd851b0e7e14947164001801e02f405c801309c200bc07783e9118223d4080882f0876171401f80012a6e0c1c07c81d51bfe38b42798e1481f3003c18c8313017a)))) (q (q (ReplayFast.packedGroup 6 0x79ca48897b030a06640338997061608e42e3897d0d8e039c15686490f424efc01f82b300765ccc0d9899c92fb3a0c4cb897b03ce5244bdf8255003a1a14bb5897c933b31ec1268ca89337022414c4999893e5ba24cbc36712f725ec4cacb6b06d525ee24f897a85f706b417d4993965a59ec58a4991875a0ab418882992946199c2c145cb96e608a42e5892310ba05f40a4814b196525eeb74958d0e4e079ca48897b0fca1a64360897c931f33a45ab87ff2d2e535464a497d815a0c2c7c982f92dcd25ee40b80d6906f551c41b49778f261a5c02042ef85de1a5a3eac0eb01ce00fa379c6f300811c1640b87d485ef1a7cbb8426b8e0a0bda0e5c1cb04d525ce277850702b1027e04f8022928338749d0493f89d6138c948493b826a008a499c1ad09a51bbe37786968117055404586fe832f0ef40cb41a585660692453c8a716ae0d445b841bd8bfe14520cbc06f037a065a497d6c309610d2661c8349193d246e6378bb518d6589459d4917984a312461889851899058e0d48162848f091cbe085f692131a7cbb748ffa52a4b04911948b22f523f6846907f2092522c83148e9975e2e841a38ba491cf32d419e48e5803615f228ac27b0a29234eac68bfe917f165c21448bb8112065cac6448988ae1224bfa96129163155c6cc48a786aa0d3c6734889911202c2034c5fb004601a40cf48a3ab3a227e3d086489113530c067487f88ae50b4bfa84888d9b205c3ea95cd0d9a1de443ac69912fd21ce61f8c3d0a8a31020b0c73b02c20cf417c8c8e90df4b0c94b917d144e4892430cbb9191d217eace871100a6323a428cc1f18720d1c62d479984721e6241ec987164920de40887c490632fc4a34409d90220272417cb5d2db633f240dc8110d86292a3fbc65f06751fd632f95008fe3052442f95ae8fdb06ac1bc47e78b3a53e23e5c4eb0f9519ae33585f68337080c108819a8fbf1184a8147cda27256fa3e1c8050ff635f23dfc2170432145a009c01300811ee63f587dd0ef51e8630e97c08e0b0ef402080bd817a1c123cdc7ef042214fa3cbc7e30f2d0e8e1d1811a8f2f19ac32f478790221b323c1c21928951e0640b88ba8ecf09f4138905a8ecb072c13342438e4a090a3b1c20108b64d8a3a7c04b04d9163600b858c8e9b5ccc6168c471d8a31023a4cc2d2a4a310239cc69f0782205c3e480408e2b0d1460f47118a865bc2382c7950bed1bce66887370bed104e57184132a4a2bd2378c4eb224d1bae2bf97c30aed1ba66498ce72b5a2d5a36bc22915491b5640e97b08da7163c5bd46b589c213ac89046a5835a512a348d0b9218e137c85f46799982114a32fc7390e6a17da32dcb0f13f5195e33280408c8b200c4028d308c871d843b980408c770a0429246378402083c22d819a8c471a3c2df45cf8b9e188c960874b2571188e3a487512579185611881ea831b59e409741838306063401f45f3827625aa2f5c0370bd30394b7145cfa4c249743a3925a8b8b52aca5145c38356160219ac33521ed17062df87e302850cd607080dd21050c3612582b303b20cd418685f68b7f1c6440787c48b6b5934b0e887e836b09b40da868d007d163600c88148b17181478c89608b0f1f8c3ec877884bb0394139825c85e3009c784414f89ce05bc7aa814f1196003442082f08ad701240298e7c8ad302c421e80ce82c7058c01f456380a64a2a2b0c58b0dc5097601b802900c220dc4209347119609742ec89608a4b1804a314523847e03ca28ac0370c223672287c23901e5065e0c38197007d12e630297850ce112bea109620894b1e4c284441395b62be41a38ae282a3080c10a80f28163112c058834108260fc40a8843f002e010c2918ec30a0612e430c861b0f8e1294320895528e512961a0864b0ef6206cb23806723c911fe3ed87eb0da1064e1d2846a8163104c0a8843f0086148c0c98b911daa104c0588151032610fc0218b91015a3e4c1f88523002e11fc2f797bf094a191a23fc1c10fb21f94368973a832702c403883f1087e169ca72953702a201140c984130086148c01884af0a1e112c27b844d06ce1924325861912aa11fc29285152616445498893e326251496b99851305920b4c63596e518d902c622680b088ff104c0a880430a4611fa25cc3f10c92191c40b8525001d02c6225953702a201140c9843f082612bc1f884f70a0610cc05884b921ca438c874856321d512e61f89537095e104c21f844b086602c428185a702a2010c291802b01c212e42b480670ac115a6a9b8151008a064c20980430a46005c21f83f100e256747c98b910ad112e6937926b09724a0a2b4c4a52e7502c627b856923a649b4873926924f202c49394413808e187c20945698a1e10fc93d45498b4e1bda278c9110ab107be39796ac801f07bc00744af87e2054402180470a4612bc27880710b4e1bdc2a4856908ff11fc2894569903e334a2a4c4f1095e0fc421f85a70dee054402180470a4615a42b5858708ff163423f85488b1b25f4671458780e208ec6a0881f0c924f6430c89bd0da2113c66c45798c921864368456b8ac201c2231c72508c515a61f884f100e2169ca9b8151008a064c2578043008e148c2a4856915e22bd4289854b1a8255f22b4c47f18ee0b24620456195ca144a2a4caed18760b2463845258d3219e2278c15107e210fc0339537008a) (ReplayFast.packedGroup 6 0xa641de804106fe1f520dcc30b055a07040dc899a82ef190c0bb88ed094906a629885930fa9012603897810dc207b402481a9087e148a0d4c06f008a01c4bc086e12b4a26ac1b58bfb139a5cea024c9b9061601bc02280712f0256941888313087a26ac325834100ae0a5c1dd83592b1e500c11f93fd0a4606a43fc87db009249dc29f87110cbd1cee4fe96188cbf11ec216865f028a164c267471188f6192c26b842d0cbf197c62089df165d197ebbd89b313b6268c3d582cb18f90a5e4dc830b00de011403897810dc256941888313055a0be421e834113560dac39d816111ce1c445fd87db0fc6197c4e687c5052e5c2ca2581450e3a245a501d1a9222a075495549c5938a2f7208cc0432b0616344e686d30fd60462291c6e10a4527f61b48b7a8da71b4c22949c793ce263c16a89c693f70b3c6008345164d27d63c686a712fd27ae61c82cf181d264e5d68c33006612a44c949e985e6595c1c049e7aa4a263a4f2c47d1879278e1c98cb893c31c4c3c649dfaa1e5354b3e40338e3a00ca08cc7e50df5008e08c8be1052a008a4eecbcd17e60e3c5ec48a58e2622924dcc445137201c411f83bb1f2606a403749d5a3ee5dca4e9c9d513a5275e4eb82cb05ae2b5a4edd32304ea47ea4ebcb13059232324eac9d505960b5c56a49d599160b2458849d3981a315a4e8cc5118b2314cb4c8b34939f1e2c23b49cd8d460b0a4dcc29f00e226acad289b88e7701bc2be873b2bc1229e453973e939755ec37a49c7938a0e4c64682c718b127165d682c7177526fe5d682cb17690e1617583850fc63b024dec1ed0af926ee16089b9a9ba5cea160d5db008e574c06282c0936f56949e6426384c617da4dac0c52e75264ea988993167126ae03f80709347268c4d589b30ca612e24d9d32104ea47e24d7c895269a3a2a4d6c67b2b9926ae8f3827525c9268e8f7827526051e861d2836a87ef17c41fb42838bfa0a0a1e7c02f079d02fe40380be8f2b268c3d042f38f2a0bca3e1c8030f85033e11193ee8163033c05844178782105a4d3c49b27d5069612581a482eb0d3c0ba4537805214da3e9c8030fa526962718c5c85cb0edc17249a18c0a376a31cc27b0c7116261b7858893330d54574498d86d625e60ff952892134a0c942925b243225e490148bf805e2732444c81f2851144e569851287d317d41f445138a2630c23e6d2b1251e13ac8ba4513958a0b3460444a1917e114a24fc4530b3e10a223ecc73058e3372043c51305920b4c632407f810e128439386851332021c40e847d016202b404384a1103a11f403f8cd5018206feb94859d1d29021e34296a10d0a127c0df80870e62268432088b906ba0572346cc691a4a31b2262c68d067506fe056849f0e4e06fc4cc433f8f9a19220dfc49f0d0a5b0c44489a1010e5dac23f833f2bc20cec30f890929de26340df94f5062617dc37a86fb098a19e24d0c0ad093e0be434280872d8603c423f86cf067a109c02394d705221aca4c5cc5f18de0e445da47538ea64ee494145bf8a865c1204ec3af0b7d021e24f80870d060272469d1d504e641da08ac115007d021e056808685f715942fc82fb0a811e8615982731b6d12c68378273239907d662089191859021e0438998837f0a4ca6b40879d06079ca4881bf0d0a0ab44d084b1010e192430e861b093e5c0cbb596c31f260234004927700321bfa043c4b1010e2e2c0fa8971093e234a0fac4b1037e1a1474189a1055a079ca4880870c9218747da849f2e065dacb618f9311a658645bd88a30f4207d41c2859f24b64a0c942830523621eac68f44b1837e1a1474181e72922021c320849f096122eead0952f27451d4e93290eb250649bc302802d0ce254bcad0450f8c82205c3e4898a8963205c156847f02a23e4c36886990d2e25fc5f8877b11765bd20dfce83010e2e2c34289a10962127cb8196c30ea625c411c88d30a1e09540c88e992f7e030421482ff0b1e06fa3a9c49f0ea5268e13882b28963127c741868513420bfc18b829b075a079c043847f2d861d4c324861d134649dc11c84b109de19e24d1d6c301a6234c4519265240633dc87547538d0a021c74189a108fe0bfc18c83ad102e1dec36887010ea619e24d0c0b11112205c23e499f974e311c1c98c2c932b2f7c1a58bc093234974140906e92f75634bc0806f0afa06a4b089661038d02a6054951691a708e4b61819f026a0952024c06f0092234a40dc97b10351c5e8e6827524b90d5e38b8356868f3084608834718510d261a48b628e2b1c5459c48bb818222ea4bdc2c707260e34631481b858e2ecc1c78bbc8e470884b8896090e46305a38bcbfd07260e3461543579762340c5d242f385e60e0a043c087133e25ea0d9c7170d2d051e69a8be919c63d5c5f481b71991021e04386831035021e4cc8e83010e079ca48830b0d0a02b403382ad06ce5efc32493bf093e5dac12a801d038104a61ab8c40810f02b44cc86850616051c17c8e8306220ab44ca876b0ebe205c23e95d50366079c05897812b1a01bca4886e1008a021c4d081292c3226424d0c7e50d321b146c94991902e1ab40948bcf0532370c33380411c0a094c7b2945b1e95021e4ca875f102e08cc0dd80871321267e0cc8998906320c4b0c453d8bf214f24cbc38d199919ae34b866a92fb30b4632824d192506ce4cc80ad1d06)) (q (ReplayFast.packedGroup 6 0x492c316807f004641dc9418649227218748ea926b04e61d6423d8273188a2b0c6208c2d01c60b34692928680475efc84e972d2b3a135c32491391146134430e9651040e083c0af85f90a7214d43cb844309fa13fc215808f0536008c18f47978ede1ab43b984b90ca610b43cb4535ab3a17e4107909d09ae5cb429a84f70ee61ab43b780a709721b4c32a87fda38a09cc82f4759a49601fc3d6927501ca2b1c5658aa115822b34b3d87ff2b7a2acc1d6925b0f561d623bfc69f2af61dfa3cec29307611e5e8e8827320e51dfe3598779803a1bd23bbc69f10d51dce83d827323b11dbe8388273239d0a5e89c830283f707ec14b41ef880e5e6c0f745238aa215145834497930e20f45b1838d16a90d265e9852282430d2409084968edb1b4432088750f71072e333879c834b06940e5405180a601421e6c23b103e0f3239dc1571dd65f04136472b902e1cea101c2030422068a195c8170342055c9ee872f19e20cac10186ed12ee3f12335c7e30e5619aa3b0c20129751ceea24873106121dea38ec27f21511c5634a80ce8d53507c83a4625840a17da028d651080e0144312833c858b1aa416246fb8df62cba387d07723aa4a04875926504f6352a162c0d105891c265508acb06a62b0237dcc15069a31121d8c61f0761154e5978c410aa630f2332c00d117d0dee1bd897e8cc70574a1c46618052017a32bc029005e411a321d5b916dd0dee331866701dd071e1bd81c689e3231c3a384f089a7007426945cb8e1e1774384453ba70e4cec29c853b0c4e19da2e4c90f04ce4fa4134815f2f8117065b6805b15e916567c7882e8b0b0d5c5e885850c66148e2918cc307223412284c4530b2a14222cccce70c6633922b2c56513ba33cc1c88cbc871f311c616838f184516161ab8bd10c662f4a2b2c9dd07260e34667452397a62f7a019c03300e1070e0e1859a89ab1fbc3f08776899f1fac3cb4033815a00ca1fac02f295d0456bb283f516820b1c5af411182220452261c7ef0fc21dfa1fac2d52e850b6e44882da87d31fbc3f087788733145c0d6859f09a90b0616094dc86ff38a459a42cf8cc2195a14bc3f516cd091e33086650c8507b62c784ce83d3538412341bf98420b3c60141bb86d61e849fe417785fe0ab2090c34f06862d3a075c9fb183501be7c89582809327144df82d5175900ce02480331aae0f441dd812100e25e84ab5846b047e1f6c1cc897a8067048402489ab02ee10f401980b12bca1e342914033887a5e04ac6807102ee048402489b91356015c0df876f03521d74b65806f0dc226dc40a80450c8e07b41bf8c3308f603ac0dd8297055a0ebc1ce803307d20acc1388c1b092e27ec6e784c280670ebc01941bfaf0256340388177009226acad286e103d25cea019cc330a860e2c0df89e72a4a15944c980330596246a0ddc3ad037616bc15694a10aee0a642a085f51d21130e60d8bad13f6069c61044978e2a0d221f4c0410faa1664a06437f82a2114c47680410b2a10a2131c29304c50bee1d785c083d320544f089cc82ef048402480712f0205dc4b895a50dc259444de41798bde0fa20bbc071137201240908177087a26ac24e81792e7506fe1c583af2a4a12a438e94d5193505e603780452f02563440a87eb24ed05de03889ab0c96475c2a1973b19ca53d46418beb0afe34c4b3d85ad1a7104860248179024211ec02489b91356015c0bb87eb2d96374c21e80712b1a1b0c07381bf03da56944db96a313aa25c4b7c89d0837f5634038843d03da2ffa0dccc47184631041918ba6835317bc3234121809206a43ee8121035226acb6581a9087a1f943ee87eb009226e44d58dd300e25cec7c996c30d865bcc9d985bf261e310c0dc89651a6d06a6024817702f3064c03841779356148a0b1c29b1061046618b83050e760ab2024c1790abe0c4402481790a8610f41b2835d0232135c038816308f603ac0bb86c3093a15dc0df849d0fe610b42d981a92d3d06fe1a089ab00ae561c0dc81bf05aa202c60a8ed9188106fe6748ce319262d5c3fe94d48373339469c8d31130a332a0bbc07102c6039c075958d0232135c4dc804902f21db43b9876106ca10f41ae849d0aee05dc0dc83af013a238c3f482fa8373135c038849d0aee039c075958d0eea1db43b0854313560d0402b81b92ba6264c03785f92c2216cc2c987d50b0a094c13a8e7909d640920dcc58d00dd05de1d694a30b4a082c17d4163ab1a01c408c84d7137201240bc8761087a5b0c0f481630d8605dc24b81be82ef15dc33c854082c701c40a889b9009205e46d6843d098504664dc89ab009205e46d682f90eda1d842a1836506ba0d0402b807102ee1f9436182bb0cc65634bc0806f0dc2046423d80eb03da058c61981b90b9200ca0b1d7812b1a1fcc3f2828f0d461bec25285af02c504666d682f90eda10f47c98119038105de4d5804906ca05e403889b90eea1d8421e835d0682015c185958d2f025694370881506fe07b4619817708f6197c2e4c4a90a86172449588bd0aca16bc4e3898f0b9658e45d641778eea05440bb8452898723b432184530b2a2dea0b1c5650986071c0b14179862605e238ecb2317362d7a388d2e5237213ac991465f8e3a312a0bcc9ab00920d940bc96cb0a4505e60bc852380de1634b9d44a59a3630f416a8cdc86ff1b0c3158622852f) (q (ReplayFast.packedGroup 6 0x4d43bb82970c920da403f8243054612c21b4c0550d8e008c3628001027a0c1430e861b197e0da4a328c972e71080e011846104050d2683f80dd21e50cd60178029209108f634787c4838b16ac2d7857482c70cd407080e5206d03be40887b30da10156011805511120d24a3940558d0a03bc011811900aa18dc9b84119875a17ca02ac0ef00fe1eb4000854300460d2435488890c5a01545608acb078e0e24559900f0e4501560118055027a0c5c15683050f5a5dac229808d0cd2586408c96e7038a4dd440e85b280ab1dbc3b986052ed61aa401186ad0cae015414d84b9047901562308c9d055a114c0b1808d001218742fd805481df008c444809105560a9c14e87ad06925dac00093e10a86148429280ef05460d5c4748851068e06ac2c084c12eb90a8e151853384fa09c482b452582760292290d71907060c1464e40ef8046222403f84b106ae03ba258c4b110365c94164898a869353c439a861b0cf611fa121cc2d188a30546238ba7048630f2151c34905460d2c4ca8edd193d029605285fb28a913462d3857a81f34e3c87540238d0a03e4b47802281f31a14011849b01f21344289c8b903f5003e007870889a3008c24d8023098320742bc437d8d2e1b4207cc3d100471a1407c86cd0045072e1be81ca897f1cb433544b992821ff207cc0f907820eec0fd40f9897e03e414d807f097103e6268802300fe190426086c50d8e000412f87930eba03e425f8817055a199c3da82a10a2604e43bb80868a27000428385b289a3111c260c685004601fc45c8087097f498c011c0232496229a19ec6f12181008e3428022847b40d413990c880470cf4367847b20aa492c01184c1097e0cf43679055000215f4b28807f0046492c23d857f2f161ab441b84d1047a2cbc6208c452ac63052268c5af078d13061c587488957492c25544b9a7c2021a1e3cac1158e397c566433d867a0a6c9f0804e867b0f1c01184bf067a492c2be807f2f7e192404384d10c3a4dc41079276867b1ab419e43c7897e008c25c857f0afa11fc15684530b3e13bc5bd869d29860f1a25fd24b00fe12ae043829d27c10e265608ab307262b3219ed07721d603742168752847b08f48764339a7360faa195cbaf069a2e8211ed03521c200a4864861104790a860ec8217063d08f6876852521c105ee1f5817b0a49087e10f8aaa83df08b41118a9e834b18146b393fa80471a142a18001800207bc12582b32b9a5e2c1509413034a0a84444802300025734b2c86cf08f601fc04394a9102208f43bf947285430004ae6978b00fe0a841e884ab010d0a8601180012b9a5964367847b009e52a440f8811114e08f667d87490716546c1c7404f80fe492c043402380025e2cae681ef04960acc0119413009e069640e823d09560692027c02303420004ae696590d9e07bc2998f752ae1008e00086cf09360004ae6965903de567484e85c90a761a7c25f84c1004614fc02786f48047107c011933a83df07bc3b08203a6e222240fdc07f010d07be000968f00025734b2c81fb03de0cf40ff904f114d07ee00095cd2cb201fc35690552e5a4a043879077250647542fe8639055e355404382a117ed07be925897081c71a3cb9840018002126c0714087810e07ba071c00101c620743b640e380021a6c64b400f801e0d3c4cc400f954a0d445574001800206843b08203001e187c071872b03f609a436294c706f614d20adc69f1395038e89c800e8047098ca63400f80020684007813d07e1003e011807f001e1c14000832b03421d849b88889282604d4287813d027617d4a2580e310e60c7418283170712188c1ab8513257a4a4c26f92b281c7056c071831d13ca09f4b8b402380fe003c382800106561d849b888890342504c09a850f027a04ec2fa86992896008c4399265250649f4289833909be4a12011c15b063a0c1418b89c90712188c2b284b0801f00040d0813d07e200044448023001e1fac36294f128e612e60ad907723aa00dc290400f80022224007829728e5003e011815b001e00040d0813d026a1d849b88889040601fc932907723aa4a14289803709be148493e86c90f06055c44f415b8ece234a077d259239a41bc92b85eb24bd008e00081a1027a192430d861d2ae23472007c001063a0682000c0230e0a000412581fb05661b1429a837b0eb60ec4183877f02b90006000800f0045038e138827d20b1003e40b926302b64792000c0230e0a205c35680e304960acc0fd86c50a6a000410b80ef07621ed43c9871b110e0fc43268f9b001e4a0c93284b9063a25a20fdc705102e22e423f86d128720574377877a801f038c0118705001e1b140fd8535902e27e43bd820d0f921e7413441fb84960acc000871b0762221c0fd400f8e0a205c45c86d10b92003c0fd43398076205c356821706721ed2290d265250613fe2f49274801f1a6400740e38046143c931882101c641dc03f91d504e607ba19cc03b0eb60dec16792031aaa268493741efac8a2b0a071c023102e038c290872f0ef61c6c2a940e38046205c28786990da210fc071415b8e620ce4183877a81c71dbc3b987950046205c28786990da217d432687050d5a038c0f7875b0e3603bc0fd879302b5038e287864d102e1ab407181ef8ef61cbc0fd84d70971038e3ca850f0d321c6c0778793092207ba011d24b114e) (ReplayFast.packedGroup 6 0x180c97542158bfa17fc97741fba6ca0bca0e3c6031be5028e05185fa834f2f945db8bed17d62f0c322863308c504de01495c70cc1045e33080292c7903ce17680c6811f03cc08b808f018a11ac3a940f3822e04dc11c813d033e069c14f80f3085e1eba0d3c117011e572c09b813d0472067c2fd82ad05221d4a09bc23901e61114a818187011e045c11c82ad026e0efc39081c70fea0a4c0fd41378a0a023c1568285047203cc23d8117032601fc2b895030c96019c0cb81910ade150c18f85ad1046069c09b815589f618ea09bd5db05760962047c5a70552023a063c3370676189ca5b408f8e6a045c04780c700ce08e41078136818f023c08b8239018e0844aee40c7847203cc39a83470faa10b414d87ae811f0d1c11c808f02aa1b841a382ed12e5023e39a866b0e6a15c42b38639011e085406080e7018e01fc2d69729093e208c2f785f50e7a0b3a047c29b047203cc2168735068e061c0339441011e13bc37f82ff023504de0cf80c1026d1cd608b813d0fbd1cae3958c40868f0aa47c9811729560bfc216819305360d1c03f89ba822f1cd40c28117082f105c3aac3630ea701fcb9d41178e6a063c31c81990626145c08b86ff011201fc02d8dac8e6b08e403f836329065cea396c607172518e6056807f0e5a08e40c9843f136a03ca0d3c357034d0d1e26796a883f751fc4e187f6834f1d241a3885103f6069c31c41c7877e055408881c68e5b04f439641c78112071a397c3bb29564f243b242f385e617da396c23909ee0be421f80ad125d1caeba28d30845b1abcb31422b845608b238bc22b0e2e089457345eb8bd656f4599421f843a087a391cc2718060b4455f4717845608b45ae41ef83de35da387d119235a07549574709a15609cc8fc46d7805a40c2116c22d0dad1be6a63874f057d1bce84181d520751bc60cc80328ddf0f541eb92c48dd316dc2dd85bd1a891ad6220805a8d47110422d4691a146037488d445b8d0a016a100c201041e116c0cf468184ea35ca335cae50065195e0cc977e844325c43744175844205d2045c239011518ee8ef87168c733264bae4637805218ea2fcc3cb1c020f2213ccb03004609e489b432b86562c52114cc5518320d3459941ef845207ba2f9c6a326d10b163ed82c485cb51f4bca8692816b02d417245ebab7a07ba20cc41921fd120e95592ad0e8e4ac223cd33b1f5e11e21add7a70065016e02d803315ca016c01985c906b60a7c4dd440b85222052204c14509490eae0ea9116871318047684369819611da15ec9d7181e31641688acc81a356a406680d1081106be55682cb1545016e0d7805b24c6192a0d7c05b035e1724bc388df2e7506be31f805a82c70b0c22d94f280b706bc67681af074a06bc02d80ad088a4f5a02dc2ab035e0d8c0d78365035e016c1c481630a4a0da415e8e570b5e15fa0b1c38902c60da21c4c5af2139058e1a0866d02c616bc2bf840a82c72bdc5538af9158618ccaef85570fa5016e0d781630a4a0da415e805b0906582a1b4c36915e9016e1a082bd09060d6469b8ca716de2fac1d5814900b652ca15ec34115ee2a9c57c863306b25c3c45841638cda1a1c15e836902c65cb41c482d710f10e2616b8b6e86d3310416b8d3082c706bc1ac86870cda0af41a085b706d208b42e8892b0712102c2bf85f30622111421c84ef053e0be40b185eb039a075481d8e1b02ce036443845f396de2cbc32187d316e1102e2228e3887132c745d38beb17da102c5e142bd86822ae457b8afb15ea2a9c57c901f0aae0e2456140c981920af22f5d175228e455c8cd890d234d17a64028754835f06bc05685c8835f06bcb6f85c99e063a3a2b2c6bd15ed06be14f81ae8a6b002c29b44a38e8e1c1a1c6c1df2fe506be1558535035d0b1e024838d09465d8c1638c6089470b540df41af86260aa425182f90622591ca6284450d0e1bdcbc887cd035e3244781838e835f16ccb2f8bd106ae06bc16b8ab68a77531402986932f260af2251c2a905f2591ca6284a30dee14ec34385af09f6007e17986a3003d14ee84192ad05023a3a29ac44501e1043615f8693057a1fac3f280c9021a4f6a27dc98909f6278c1b68391131111e69f482672ee2012c23c45259586310c2418c4086d31f0c3ff88091afd032e065892684b3044412c41e386d22aca0efc1e303be00fa143c28706d514865a3805b15b513ee4cb8ce8892f125c1ab805b145112e6125933b056614fc3ed81e88963597c37c89e8871318cc3e94369959a0e4455f42c58fc61fac3f786f283370d6c01940e3858a4cec7d740a5867219c202ac0a512d5008e98e92df2366137c8c540018d0a015436686850046222403f80010d3e021a000c05500021da432080e300fe008c08c8889033604d44358086833715cc2b8819b04be08c63c985b2838b31046118c4719b62e9a02ac02300aa04ec01181a100aa066c1188c9d08c24d5c0e243518d220a5e35a9107221907ee1a888e880ab0a5c1b4805510221a04a5481fa86d3015401188890d0a1b3cae6847b093653c4a39905503eb267c0fa4351932a0d441a18bc485474dc404342979112008a101d06f01ba437a02ac02300aa0466292811880ab080c18b80550d8e008c101813d197e0004364831d052e51d447187e30ba613eca619738852f01543638023111200042a18203027a))))) (q (q (q (ReplayFast.packedGroup 6 0x493c3ba91390c96472c9f0827304230ac460341178072009c0b784e71eaa045ca3c88c1119600449af884105160b24b1341f7a4aa0a749008655032a41b41889161004e039435d8213246a07dc13991cb073e0842109c605014907de0ca906d01ca07da108d239091210dc91e41f7815a2b0a0e5c19520da495431682810d72072c91a81d988861b3c62141cba4aa0654836831122c2009c0e1c6b90bfa18dc2f080a48383066c13341958066065400492551e225f2410991cb0412070492982750d72310c9b8866b010d070601980092f925e9c1b182a281930554be4829f01ea19ac0648086837f01e444288471292509c04d83911dc106ee3c283910e51067e3b48505033e1c7a0dcc3eb12c21b5a0d6c6050d6e35ba0d3c07b26aa54bca9141a390221b2a0cfc7bb0f6e085c312419780fe44e40388000832701ec372418fabea54bc770418da0d6418c3d5906c83171adc0524187aaca50f20c2c6df01fe06320c0c03301e105de32a828c82c31ee4b5b4159a21a1eac8794155801200ca0a9c8010f6105463018897113203dc4a485ed12ae19bc317870680db00cc004806c829b1dc4364864a82671da418a40f5803201b2068c36300e103061698aee809b0be4056804d0616124c24e85c5026616b41f886c306b20d0403f8dad29560e84b9d80090afe218442f807f01a6237c06880c101ea1fe465d84a50e220a04088872b2a62190a099c04d015a0c2c0048359093a2c8424982f910be11ec1a0807f01a636b4a559573029a058447383852b7e15f420387eb01ea237c0998bce829b52ac24e807f1046124c355973b0183272c131821902b1013618580ad05f200241b5958f047e124c24e847b00fe06ecac489a90fb61f642e28dad295655cc39780c10dc207041429437074617bc02685bf0a7e0714bbd870913b6069c3d590cd18fa09346554133858e0d5c5e8858505961a32094c21525de4b448c6923324160f6432c858881eb4a6c95d917925720bc484340f391ea12d204ec139013903b69a182b105b621f2055c455090d028605580a081cf140c22940a1846653ac0f5408f91e21232045c96f081d01060ec81cb0081019e0ea910a8077194cafb4009801204ec01d820b0012022c481403b801202ac01d800900ce0604099809c80cf00ec11c800900ce022c40c403b8076002409d808e813b1b840ef408f80121714045c3ad001101a63ee87e50f8900ee0558009811e08e403f8009011601a43f0821100764dbc04e83f10c26192c12980e7033e5ae415b945310e60acc1df83c1077604a44be847d0a8a136465083431e5502760458239001201a43f0936f0076023c05084c301390286004806901420c4c26a40a1811608e400480690fc24dbc01d808f013b5cac15983bf07820eec094899d0aa22792034c0ed0472022c04e8067018a00240738069003a0284a0240ed85e6039e0568239011650143aa409d8116027409a81f6813b022c004823901ea0672045c08b00fe0f041dd973a8117027421e809d01ce002404581572ae2404439983368117027407382390012022c0a98069011e0fc407480ed01e6062c0448143888a0ab2079c0090116027407381930472054c03489050ea60a4416040ed832608e40a98069011e01fc18b831905362414160865f028a109412740a390261f1204ec08b001208e40d180a301160024bb0408b811e0fc404580e7047201fc02d80e9030a00fc6d680890dfe06b41b1818f0012023c1898408811702b411c800906225d7a004c09d047202b4a02815101e60024056809d04725b0c7c98d8501da022c1208752811701fc32580ad013a08e407881912d8603b4047857501160fc412a8143099224bc18382790326197a004c0ad013a5b0c11c8f931b0a0024079cd410ea5002604e80ad011e03b41f896c30a86095400482410b52090c11c80f28013027412a808f015a03c411c8191087a019c7c985750996050c264892f2e721f8c39b81c3111600240bb41438b661a1c2298b7b1d6d030e34382fa813b030c0c8814d1a8215cc2b6847b01da150c047807f030e0f041de87e907e2094c0a18769013a0acc1e082710cbe393c2758f3c813b055434385a30139055661e8357037230cc02481bf09d612a43f6409d813a16ca0a1c19707d2576c1de87ef0632050c0aa419787d21bf43f795db0fe6124caf5862b077a150c0cb85a30371065e1a3867f12fd061e06180e704720534076807f082e061c0cb82512d96272a0cbc0c300ce01fcbda96cb11bd061e0478239029a030c073807f082e06a40c3803f01d2019c2b98445032e1c844cd8eb70b65105e0a680c301ce023c0c387210ae603b4222834785f616ca061c239015a03b406141bf837e309a0a6c0ed015a124c047849d0aea0534179c07f03265cea0a6c157011e08e41e09483018a1c842b582f305820a4437f81ad0a821f6c3f187eb029a237a136c0890b06199c26640ed831203b420b4111974e2fb43198bea81db08240cc8239015a03b2063c6272e71022e11c808b018a1b8420f95d32e02031a045d5db00ce1c84045826d267617c431383370a81022eaed808f04724e441798111011611d219bc08f04721c8449942f395b24e42061c0ed018603043cc42ed8ed2192a167c8811ebd0aee1628540811f16bc056808e84b325b410ac21525da) (ReplayFast.packedGroup 6 0x90e31f913c83f707ec120c1c320a507ee0fd90c7048603941204243a38207ec863844f23861ae405680a515ed090622191ae83f7470404880dd03f6470c2208057014a46bc11cc0f10ac907ee35c85fd01ba00940488057014a22ec8d2842b01e22bda052c6ad0386414c34291c303f6431c01280dd014a470436785fd0322463c21588bb2349029634291c303f6431c0e1905301ba08e48c78605022e08e40e19053231e09cc13e913d22da187c185917f03f6431c34291c30c0a070c82980dd004a1ab40dc80a50a6e230446588c50bce004407b884d1126252404c867307220e4c17482df00ba0abc1988268847f18144a042398386414c0fd90c701ba009434291c3047218741f8843f08fe10cc27b855f234a4df422a96ad060108e611c843f235d08e60e19053233207ec86380dd0d0a470c356887f086646920fdc44d0d0a470c11c91a50ca6070c82986ad03f6463a11ec191231d08e634291c30386414c3568437231e08de3028029014a195414e914c84671634036419b846600cc00497c901ea066a119c0330cd6002404341c382aa5f2407a866b035f021c0cdc7770b91058691892ed28f6462a0aec0df037904d6268857c814f083c19d874e809731fc6b04045808a0a741538311060a012c2e4815d079217bc0ff87f680970c141888135063a011414e82ab054e012c6ab940724c62efc13785f907920f2c0fe87db0fb21f7404882bd02c210ecb48859b0b66135c28380a7121214f4ace416193a605840cd8355035e0d2c16b8b4a83370cac1c8872282c3274c019819b0e96070c0b083b10a65070e19587230b8619720cdc9d3211a09f4195872306fe19740cd832282bb0f2c2fc83050fb605720c8c029038504d618882a72b96012e2e48045853a0aac153830506222fdc02281352f160e0c18e878128ea02bc02581912f9213ec31d85cf1889012e15581350d9e110c05382a70622011414e8bf7000224ec02594c7010d04d60228305053a04d4119861f0d42531c1349449227108ce18884aa80d7205c3bd4045815e0c44182829d05560c74019806b102e1b343828045086e10c400088b91f4609a2022c817006612fc3bd84f50a161c0400083b1008a020c7d1406b86220aac0359139088e1b3a0a0cce9188e0b4c57d406b806611340004045899e1312021c19128c201ac2bf8141008a010c11b8374845313bc5e44217815e0cb210ad2e125de138c8c641f78c0e1c320dfc16f1349019e033918c83370d541a085431b2e155c487822882db54cc4ba4161932209fc13e9088821b2be4578854b15e903b630f8dc928f903263259139000102c60cd945c813b011c036408b878a09f401b8dfd056203b4211888c80bb02c483680c9243609f404e923507e2022c08690dd016241b401280c9243605848b0831f02da0a6c90080dd2c4220ec02e41618a1604f49278173165d0276045810d21ba02c4836809d24aa032490d80dd02c1022e058906d0192022a0cac29105ea098a045c031007200dc91c91cb26764fa431493910115058613e96e2822f14d4a8e40b182aa00cc05892530192486c0ca8191249e1d443be81170cd63402058c10d21ba027492a8195062e489c08b80c92d72055405892350c0a00b40f181612e7a23140df9201006619ac09a840b2c8d078e0aa819100e1065608b810d21ba027492a80c924360c7c0ca92532d72055414d83a5006648e4b239201055e0b947af94491106079c43d91cb04e259320cac0c9063e045c04e9255021a437490d85fd05360e94019920104fe1ae40048c3527422b2416682ce822f01fc356809d24aa043486e80c9022e0c7c0ca829b240210f405892350c0a4e844a297c926be095c8e541958192045c18f807f013a495408690dd2436494c14d920104b65f248e541178d5a027492a810d21ba032490d924b022e00cc21e8191016248d4302802d014a193428787f528e5045e064924b24a60c5c913809d0192486c01986cd078a09fc0c88117186d043605680c924360a741539201244e0c7c1e2811d032a472c0868271056230149258ced1aae2b945df826f057a1c8c5cf85eb2ae9065604e9255053a480432a82a7244e032490d83c5063e07dc836827d03c6065416880e5248a110c91a81fb8c0a27fa0fbcc1d008e029c49d41e3a44e486c1e2920104fa06540729245086248f444a8883111e0b7435686b90c7e494a04ec09d0556437209bc665026d0276342829f01920aa418f809d0cd600cc00496472f92043204ec0c924360aa491383c5063e0a7c0488f1120da037413e8195001211aca559573070202741ab867d0d861fdc13b87c912e106565608d57177e36340f141178ea2493a064c117055603240ca807f0d6a03c20cac117055643740ca830b244e0c448b081d508b62ae40e5c5af07e10656064906d01be1a8c9224117832a41b4188830b22c2489c08b90dd039648d42af924f03aa009c0b7843f248a037c9e18849108a4e0c41c974d024d072e18891610616489c08b90dd03aa49540ca906d0c0a1b944b0807b119648f442693c3085a49120a7c16f09ce27020a6c61d2c9d045e1859227062245840ca906d24aa072c929829d240219540fb9245088648d43028117247218741cf814d03f6192432391cb047a0d9c1b2877500fe09cc24b924f0392053a08bd201022e)) (q (ReplayFast.packedGroup 6 0x8c00183130622019406d87ab0c060be405580b1231205ec8c5843d02aa05d4334808d006610341b3842d230a038435d81030ce61c344a68523011d05ee188831301b601943d580b12312008c11e895912921ae433940ab862202ac058904a8157008c07683130622019406d87ab0c0619b417c80b12312042c8c280df02ea040c3868707230e15542a8805f0da623cc055405f81be0094420884d00be002c9d8410382062562085c42d000502c62198002804703b4189831100ca036c3d5860305f2179c2f186df0dba42d48ac8675128a25344a58827107e23244a880230b963fb439f91511562456c3a3915d0ad2530c8229153004a00e41ff854f01ba017a011c3130622019417c86df09ae008c1f891508047179c189831100ca180c06d87ab05f203b436f90b5288e19d2001c0ed06260c4403280db0f56180c17c810b0006179c36f8675216a511c8a84003862203b4085831300ca036c3d5860300061c344ae89591192252433a865321763fb48c14003862203b4189806501b61eac3018003004602c485d919b27da2314081c9490d7619ca058c02306220c4c03280db0f5603b43019355129a232405886f1037102c69aa894d11920194272860327da4302011c3110626019406d87ab01da042c00186032172460c8c28fd526d6115c4a6918110963a1c21e904a80070c44076810b0626019430180032176460c27284df233e467401191a10de2064482640238de21dd40a68229209a46440b280dd2e9d000e18880ed02160c4c03280db0f56180c17c83d90ca619d44a2894d1096000c85c915100f6092424c93ab2096182421e80b12302040c899400386260c44032860301b61eac076810b0ca619d44a589510e0e1cfc4a288cd082a2534464884b12920f6418582f9068205ec03d81a703820914001802318ce12641148199207d091603284e522b645742368f610452066482241c185f20c4432491390c1224c41228249225d05ee189831100ca180c06d87ab0ca619d44a589510e0e1cfc4a288cd082a0f6407682f9216a092400193ab218618243244175a2a207648a1410b86260c4403280db0f56042c36f81750ca6019430183f109ae0c9c386417586260c4403280db02161b7c3d5860302ea25644a486730d7610fc8cd410b81da0c4c188806501b61eac30182f9216a45543298675129a252c4a3884b12a220a4085915d0d7205ec2f186dd22b22ac4b03915a82f7180c0baca7f0e19042e03d8569208a4ec421f915681db113421d83130622019406d87ab0c060be4076829d021645548a8913f26aa25144a6935f1192225453382af225e07044b0904482171eac30182490dbe07648a2914307b2194c9aa93ab129618244a88bf90e0d03b621d83130622019406d844702ea076407683130622019406d843b088e05d40ec810b053a450a085c3130622019406d843b088e05d40ec84a700060a748a2400387aa1b7c12487ab0c06194c9aa8151275625144a5860b0c1a23344a8870d0e0e137c3a286310c5e05ec00180050216106c6a683b706e22454b52417586260c4403280db0f56180c17c915522ba45448ab81750ca6062c27280291bda456c822865722a507663d586030caa3b844a2935f01ee0762133c36f0569076636f8d2a82eb45440d6915681db0a748a440db81b60c2c18880ed087645ca082c6bb042503b6188830b01b60c4c03286030ca60a748a0808101da45bc22191750d7619c44a2935f119a0a2cb0982b108ae44c41cf917081db0c2c18881c3066a036c8248105053a450404086531446084c46086ad26be0a2c15782b101da44c2082d17b020a06448b74105a2f61ae4140866d03b1036e0e180da82070f5c23340db81b619b46d640db86160c4485b904901b6040c8b783d5004a0c4c188806506160be48a786df0492180c06e819122f604148b986532b4222ec42186ad2fc224b2082d619055e04142169174820b0374012860327f6553435d88c11196002c008807701ee213444985df2dc61b8c9e1817505bd040e189831100ca0c2c82490b7004a040a06dc31106160db406d916f209242dc012831300ca040e06e8603086645cc45d86bb087e45d206dc30b062242dc824831300ca0be48a786df1caa396430181b91182232c07b884d05d200440818007020a548c06a80db2ab5098e828906b21660f3c84b402186ba008212dc2010585095639f85ca84a30404b068e2e849f18149d141c1808e0702115c7170b8e08aa10fc223043d090e1ec86ee82f717f40bd41e98f3607a2120c34d0fe108f62ff84a2810f1d4c04342378d0a1b32067c0cf0d2a32e20fdc6852f15060606289cc822f00240c040b9817220144038ce2817334cc4068ce6814b2bdc63c82c9188501961208065238602948e081fb0479029605281c320a602e413982428173070c82981fb231e01948e186050172431c06e8116817302e422391ae8173070c8298065238607ec8c786bb046d022e34780b880cb07ec052805b0386414c052916d00ca0aac86380dd053e0aa48a6917f00f2022c1214065a382070c829916d04fa07ec8c78065218e0374126c601022d01960fd918f0386414c8e0860122da09f47b088cb1186224c4148449235e1af407282e10c7a0d4c03241fb887e10cc1f881fb038646bc05286472d96187423896e90a91) (q (ReplayFast.packedGroup 6 0xd7499d810906ca061c0434103a1ae05bc81940ef8dbe4fda044c02b0025001e044951f0112001c056829d2d9618fc15f96468113001c2238007004602242898007053a32fc89c8693010d02261b284470111001e0778109000e070c011800306160be418883f10b5e040c043869f029a10fc45c41038c5a0d041dd836506b20d8c40f86492272081430d810281df157c00340cda10e42b43d590aa81131a6c4aa4013804e00bc81c40078046042400385a706220c4c1858013028a192430d8cbf0d2e022427780cd11ca263493b40cda27232fc17c831106c6062408d8087139a033437a400781120c4418980230212051400380ef09361302077c07f0afe30f4577836305a63372003c00701120c44189830b0006008c0098109028a058c0ba817b06220c4c18580030046070c0ba81630a6204942a1807f0d5a0be4077847b0d9210b4b27857f22720cfc1b1817f09d606040ea8b1708250606888912d0ca6084a0bfc1630392094c10285910b660e840bf81d5197640e413990ca82ff0d2420940ef86220c4c18580030046058c0e480ef0cf105ee044852f06220c4c17c830b004604240a295b322721754a94828682eb058c2ba849b08a632fcb14416386a2075449f9470800f0c44189802302120514003849b103a008c2bc400786220c2c009810900fe001c1b1861517aa2ae41698ba6800f0224188831305f2008c084814500fe18b42bf857d227216bc647800681130c4418982f90616000c01181c3002604240a2807f0c5a0d0465f86490d2e186c0a6835906c60224bde8163000f2f0c5f68b1d17d2001c1944163811201fc0b1817512f216fa0bac16d0a4251b439281ef0b81058e5978c15188a310439288b08207501ca94976b043607fc23d853f0b7e058c866816d04e631146208103165d05b684381d52079058e5e18bed174e2c741b08be8829b44e40a6808702c60daa0a6ccbf22720cfc043820f1399051603f8365102e1dd40438dad05260f0434f87b50f7e08640a280c08213192c1b28108821709ccb7141098c7e17243098181010d040e692969b1161022611a81ea807b4a5c94e90fd1ec648947b3803c8027008c185801301120ab2009c20903fa070c011830b05f20c4c188810302121b24362952900261dd432491390c364dc41368dac8027081c0fe819d00260cfc1b5401383fa081c03f820b041219043af979d0026051428b80c199ba030461e41098c9606a41058209040e07f40e1831306220d943ba877103d2184c1cc86a5028a52acbc841038412008c08185f5094212b423b41038046114c2cb820b0412273c25085091d2a17bc084864881db44140ea928e81b71eac30189b080bf017c2f381c681a3181c07f86df1f6d02c691792e925264b9c36f9396815740e481983cf2085023e1b28363280e544c2be81b30afd016e1b283630269001ebdd8ab880070c440e180030046414402d918d0052001c8df808f235a0c4c03285ff061645f417c86cf050246ac07288ef0a2a465c89d933b27d22b241ac80c529ea30d40b6974080b7113402d408f80b60c440018023000e46fc185917d05f2457c189829d011e10c48d1408fa2960dbc03285ff0dbe0ccc3078611232e0e7c89d405b8622000c0038023237e070c82890c50502037402d843f049a463202dc6cf01e246ac56440238896116a003c00713b2001c342836500b60aac22081170b91001e003800306260c4403282f922be1b7c047918d00461cfc1b380ab00664142011c3110006192c89c807f00464144068819a811f0c4400180db232e0be48af8007062601942b483f120a200e404791bb0e7e02c427b91b481b70c44001861d087a191c324905106ba4cec01140b189b613cc28d88f711ea233c4ab83ff0bb2578a055cd812ea5023e3259139004744ec03f827315860374862829d22964f84108400782fe0c4400180070d0a157c8c640078622000c18980650c0e001c0a687750de2192432591390c32008c04881b91182209c3429051232e46b489d91ed2782177c28c81650269008e34290c5053a4f844aa8086800f05343ba86f10c961b1c89c9051232e44ec01c82730b6a547415880dd22960a74862400386260c44032860301b61eac0018007005a008c19c86728047008c3368311021646aa011c6ad06260c44032800301b61eac0118007005a180c1f588c712a2588c383405f8c061c34a4f8fec800f000c01180ed06260c4403280db0f56180c08590bd000e1c340d6895d12b2430c464894912c219cc81886ad06b5001e18880ed0626019406d80030f56180c27290c1000e19cc4a688c912c21bc48184007862203b408586bb2179000e188800301da02c485c4003800610cc04785430046000c20883130622019406d87ab0c060be41a091510156462c08591850d6e19cc4a2894d129e252c07b884b12a21c1c08191810cae412c01280df2786017c0de800703a6090437141038c061adc339894b12a21c1c3a087450e1a251c414894511ea03dc1248e611cba0f5c3078db32756193c3288937116e240427681071686285cabf84bb04ea0d7a055c311011e1bc4825814d0c5a150c01180030626019406d87ab05f210b48c0803922a2180c8c281030e0e037c01286bb0ce625144a6894f01ee20fc42588f100be0184003848d04e61b8c4028962811f) (ReplayFast.packedGroup 6 0xfc400981c30046000c185844d01ce13dc04981d520824494033911e812717fc84592bb256a019e01380638e8e06fa026c02300060c2c189804d25860754226912c809b0be4189805d07e2135c00981c30046000c18585fd0d6e1134073804d0056075484684190a2a21fc8f08475253d013607f9043004e449c0b7812d10a625249d140358026001c0e1802300060c4c12c804d00b200d496d92ed25de4264886843b004e4b4c03191eb08ea23bc96540638c2209ec6d7829d127224f4906935f12923b2201ac04d00b2008c189800704b2004c0e182f9006a4344916923120ca48cc21d86b70f5648ac329866f128a251c41388cd10522b84914806308aa014c8e3827b28a1018eb09829d23fd00d6001804d00b2008c189800704b2004c18882490dbe02540778027006a4b64975806723d210ec23a88ef259100d6026805900460c4c00382590f5602cc02680590f56000c12486df002602540778027092a008c189800704b20d0404985e10bca18343058151283251ec1db837126b225344a5883f12a23ecc38381230e8a18c449a8063114200d41974093809a01643d5800304921b7c009809501de0c2c08180ed0502024a081c0230626001c12c80130876040a08dc6cf1a71040e08d810307b2090c23a91e282370a74902410384924eaa077c0230626001c12c80130386424c84b90952072416421d86b70f5611d4848908f0486194c30780ee812b1b7c12480230626001c12c81c3012a424c84b9095207210ec35b87ab0c2242441ec865301df24b44a2866e812b008c189800705f20c4404a92eb00ce10ec308829d0251025600180230626001c12c830b0f560254059d10908764b3c133829d241102563d586df0492184413d809301da10ec96683d92e19024e3d586b71b5e24f44a4867280b3008c18980070026070c001830b251e41fc94b9299252a009c35b805923b603940de4059800e0c2c94a8013251e008c94b86b706264a6417c921d000603fc0e1907f004e0964477928b01ca0052026c0230626001c00981c300060c2c17c809100560754076907f243a4a5c94c929501be03fc35b815d23b600542eb928a802b4cec029832108aa1582009c0070386008c001830b05f20c4c21f8259009a004c02c8093012a075490e929725324a54216824901fe1b7c94683d900f6194caab91db002a238443b942d0c1e11542b1401581fe092444e8015283200e4190933b25150256001843f009a008c189800704b20c2c17c8447085a4434885910921a2440c0ac82490dbe0f64329815128320c849d586110c1e432c08d9100812741fc22381d52071004e01584470025016618982f90616000c01181c3000e10fc026809304b20c4404a929725d6425c9198447085a092407f910b25a20f6403d805911aa250c4af960525ce174c05987a30f4e040c70b80ef006e00e419091e92592046e23c805282070d0426b82150e06040c2968e970ae9040e1ec8249212e4b2401c93510c1e0ffc494845f105a09ec1af88990dc502ceb0292e70dbe147c0c2870725c2135c39f85750a3214b4af792c8812b0c4c17c830b0006008c0e18007087e01340498259088e10b404a928d20fe487494a90f307b201ec329824901fe1b7c02c88e110ee50b4308860f08aa158c8ed4095885a111c18982f90006008c0e18007087e0134049809521a248ac03d865310ce026a04ac3130006008c0e18007087e013404987ab085a096407f86df012a25144a6894f129603dc42b88b512a2506409383970e0e0c840b283c32c8502563d593590ce6194c35c92ce8127096497692ef2132111c2168027221a046c969404d888e0c4c00180230386001c02682f900ba092407f830b087e024c04a802f04b20c4421680b32256410c7b0814f1182232c1fa833d104e216426b82970ba6049c0b285770a3214b4af7910e81670c4c011800704b2070c0598193213502ce00182f90626017407f82490046001c12c80b303224c1a059c02f07aa01ec02c88cb12c1016642c884d00b1025601783d5264e42cc7b08447085a232c896930910b2213403d8059824e005402c80948127024c96181d5088e44b2049c05d01fe092401783d504b2111c216809321fe42349538d5d00f623044658015119a00dc01c942d23c24a7c22a80528127075489581912085013622380032716231c4a888cb10b213ac017802303860c2c17c804d025624749c481650126433c86d810321aa1eac12a82288127000c275938b11962164017812f00222134a91404d80064e2c46389511196216446080f709d600bc1ea80230626001c21f825908f6070c18582f90622024c04b824901fe1b7ca3d80d12bc61f2c0fb81bb21163d9495f90fd0e7e1d1c0b1804d2da22bd204bd22503aa436a049c2f90616000c01181c3000e10fc216831304b2024c04b90d9032240ca04bc003000e070c18582f903aa04948314093a716231c4a888cb10b2230407b84eb005e092407f86df283251ec06895e30f9607dc1db872502921e9410e81ab0126076c70390fb21ea218c1168f7c812708743c281ab109a0f5404b809302c600546df9081211202cca1186af1ef9025e0d580972c42568403a81b71e9a22aa0b1c09300b200520a6d08d028b064496141258322488a08dc6b901ba22ea084c2d517a9001e003861d0c92)))) (q (q (ReplayFast.packedGroup 6 0x2cc91886df0f563e3430193c31086212442680f712a2253c0b094190e0e4d6433983710e4a200c3ab864f1bc900f600180270c060054009800706160be401e92ad24821eac0c2403d8006009c3018035002a001c18582f9007a06143d59295089a157c219804c807b009c301923124460fc43d5851f09ee491a01ac0150026001c0e1802300060c2c17c8313068200bc4b6803509d64e2c46588c710b2254448e8459007a488c83492511e0e49040a787ab0e1a172c08186db0db2200c3ab86b11bc900f600982f9000600d400a938b1196216448e845909d600bc09780fd01f604ac9c488c712a22304413800700460c4c4b681c3007a490c8358f0d2492053c0b5924d00c247240f292372bde50bc22e886d120e56ec29486d90e1500f601e8003006a4e2c4628949118e2544073403d800600d400a938b1196216448e802303860c2c17c90630322489201ac00700460c4c0e1830b006a0534960403580060be4189805d01fe00bc00a8007004625b41f28013038635744658859024e059442688c1104e4d7c1fa84e109ae09241ea830b062200d401e931904c640ac6c0931f00b64bf401c8ae12bde50bc41293090a321154039858f0af6091c214405b8a5a079402d822f0aee47f405185ab04f6267a01ec013002a001c011831312da000c6ae88c126be232c426803500060be4189805d01fe00bc6ae88c51292230c41488c101ee0fd427383b303860d0401e8191214500f635b818b0ce617842f3864f0ca21ea431a82e905ce1c94b5883b51bc900d600a8013000e070c18990b1262e00d49e1912a806b001c1898023264e0be402e843b260e024c1b7808102ed005600980070386008c001830b05f20c4c1888341002a096401a803d00c6019c96093271aba2304462935f129210ec9838ec901270a7490a406780c60d04188831305f20c2c00180230386001c0098015006a00f4048825909d64e2c46388c512a22524033922301b64942033d38b118e25444658859118203dc27580ff0dbe5064a3d80672bc61f2c0fb90890ff608740b78b1f1f420a22031c34106220c4c17c830b0006008c0e180070026005401a803d0122096403180932106428c83390a10f5613ac9c586df0e59024e6ae88c11196231c07b885912a2024c84590b300ce41aa049cd5d118a25244638951118203dc01786b70126017484680ff0251024e35b802f09d6040c0c68a27283251ecb02821d029205f4a67828880c70d04188831305f20c2c00180230386001c0098015006a00f401782591ec2230446588c7104e03dc42c895100c613ac04b8131012607340e880d100c20494009802305f210ec91d8ae1246e11d48e440619ec2232c42088c1268e184413d8037160240a41c495c9016a0182049c013002a008c189800704b200d41a0831105f20c2c00181c3007a018c04b84eb1ec2231c4a888c101ee024408092251ec621bca3d96050dbe578c10e8167035607dc2c08d9f02623d8446188eb005e024c242848d1b0602dcb194101802a064401a409780460c2c04b8191255d025e00184eb1ec2231c4a888cb10b2230407b802305f203440c8924280c7005401a83130046004c03181912631018e00a803506260c2c01180630289024e13d8d2e80c7000c17c831300ba03fc00a803506820c4418580230386001c009803d005e0964031843b26120c4c01182f900ba000c00a80351ec223041a083110616070c0038013007a025c9af94150125025e1b78093853a485a031cf61118a252446080f7025900f6017825900c6024c6ae88c11196231c46280f710b225444a48101007a075404b805d225a03fc096c6b7025319cc1c88d710315025e01784eb01a2025c092c6b70f56040e9da81a4807b096401e819121f900f60a280df1aba231c4a888c111ea13ac09b816502de064404b803d2576578c39f81350a3214b4af392b48203040447e9037211a422c8318747039e0a0c27586df144e5064a3d81f7029205f442d81b682030754820904301cf13ac06d40938de606443874063a07e018c1d592ac80c709644b088c11196231c07b8859109a254403181d521b244ac033c4eb01a1018e9609223257e43ec47f84eb0dbe03fca0c947b27f21c940fb8b37036e1e9445640158026001c0e1802300060c2c189831107e2135c00a844d207e157c21984f700c60134956406383aa4474894912b04a2448a026c00306160be491190fb254a4ae407f80df02de131a00ac3f10026008c1858311002a10cc026844d0e1d013600381c30046000c1858313062217f422680e709ee280c02681d5223640ec1289112809b4aa487b90832562120c01581be802b10cc0118313002a01340339308809b00541f880130386008c001830b062617f402692a72102009c22680e709ee4a8c03192a0809b1adc2fe801507e2135c00182f9062607540268d6b089a4442026c44d21a50056226804d00ce194c35b85ff07e2135c00981c30046000c18582f901ce13dc0498095002a433c83192210056018a00ac6dd0006040432986b707b2070c185834101da36a487c816d0056057406f91dd10fe005494d40ed84921b7408085ff12ae256407b88f5125a2524a0c947b096e11bc308860b0cde1e243d2835e812b487c842960f2565024e0ea87ab0cde252c4a88e2f0e1a1b7c86a40678bfe) (q (ReplayFast.packedGroup 6 0xb42de85b726fa0b6467140e38b7a3d147bb8653285a23344a282ff00060a6c338939101c6147207dc5d31de501960688065087e3e5a032c0d10076181c01680fb2026139403280d520423f5c07f8fb901fa188480140ff81a200ec27285bb0b6e3cdc46088c7104e2444066855b1bd2059401940fd8b7a16e430e8469080e342c25e8d0681f70344016803b0c0e384c3108fd7200616e42db85d30b1e34a207bc0b527f50196272806481df0c5c7a640658b7616dc03240ed82e224442ae40e787c20f7424a860709d60352068c44b088a034422883e1092a00ec30380d501bb10e41ee40d5afbe235c9ae40d180760344222849481a30344222829f07c5034606882a9088a0c6a068c4eb0b7a1114253843907ba26041b780bf860a116205ad3af1d6101962788f36807700ec8168445076500ee03280bf076601940688fdd08563e7405a8e3d01ba00ec2958eb8816b034405a8fdc81a30ecc32980d11f3a110c71e841500f62384466884d128a1264afb8def0ad2409a068c065082a23344608a23017f10f46f7406d80da105205ed42d00db4d2412740659f7e02f46f7806d104e230405f85691f3a0194b9e8e3c817f02f46f7806d104e24e405f8eb90c2e409c2fe8059272902fe05e809d1bdd01b62de85bb07f600c6018806c80cb02f46f783b30b7a16ec074804500ca02fc460882707f600c49de40bf805e4fea05ec5bd0b7600e41fd88271182288c05f8e3d017a0eca05fc5bd0b7600e41fd88271182234446d83b3004a50b47ee93fb017d03362de85bb2f9d02fe2158f9c817b110c7ce40b787d6235c20a40b588620eca026c3ad009902ce03f864a80870e7480c4015802a010a045c015011502c600a819e815f00540994041802a0102055c0150719029600a81de8147005415040a1802a0dea04dc0150305025e00a81b4812b00541874093802a097a047c015040900fe00a803e811b088c80f93df051102062a689ea80df166461640678fc602f2031c085017e0b8c37e804c80c30a7ca54405f814a0b5c77840598386016202ec033001203d40d7405b8f56017a02cc05b00ba4174138805880bb09fc02c405b84fa01660019054809b000c18f403da6be4d1c340403b806e042a01ac07f188500ae23d8238804f0554b74401f851e007a011c447028500561e083bb010d004e32a8212800f187c331400383860c4c0098015006a00ac003909921460fc426b8003089a410a001c31300060be402e80ff01c21442003c00305f20c4c015805d01fe00d400a8013000e070c0118027007a4c5c96d931907e2135c0978853129200ec88d86910a2100ee21b803b25fd00f6001802705f20c4c015805d01fe00d400a8007061600f497692c107e2135c0978853108e353c226912a807b1af402681cb002a004c003803c809b0c4c1858023000e004c00a80350056070c18892ef0d6e00f405096550026008c00386ce807b008c3678bea80570054015803d07e216b402687ab0b5e2fba026c0130616008c0038d9f0d9e00f41f880150b5e2faa01ec03d006a016201ec015007a00ac009805b0f56001c011830b062601340578bee80b700ac3d5800300b600f401a80150026001c011830b05f20c4c03091050d6e013408d406188a6009c2ff87ab0a3e12540c780611ef648b496a920701fe1b7c0bc86d300c6226c44b80f710ae212c459894912ae049c04c809b072a0e5c339870702ce05ac06a807706e2202c35787412845018e046947b28320db4190806f0531018635b96af2785016e015803d006a005400981c300060c2c17c831300b641fc84987ab0d6e19cc4a6884b00c2353c0554061838600d401e85ff0056016c185907f0f56004c84986b705f219cc4a290650dbe0924048843b01de424430883d91055016e189802306160fc42d684d7005600f400a80130386000c17c83410abe10cc27b85af17de1eac0c680cd2102420c04a960507b2194c35b80ec805700f40e1802300060c2c17c83130056016c1f8806120d6422c226855f09ee410406690a52c0a526c9bc406180b60fc42d7803d002a0a045d3405b80561e7c01e85ff006a005400980070386008c001830b05f20c4c94b90972466009c07f805b09ae16bc097884f10ae03dc4ae947b2bc65814058836d0e7e13ec047811080b700d401181c3212e004c96c830b002a0c4402d8be301420394577405b838600d40119097007a00ac18592970f3e0054381805b17da0d94140899e80b7008c01a81c3212e004c003830b0622028402d86cf0b91016e1b2836328dd00ae01e8035002a004c00381c300460c2c189831100564b6484b804d17de02840728afa809b01a42d881a317d604445d38365021100ae01e85ff002a004c00381c30046000c18582f907e2135c2d6802b009a41ac84590610dbe0614386936126a500ae1f884d70bfe070c011800305f20134835818500560a74820404d8d9e17fc013818524864cbc69c403d806a005400980070386008c001830b05f200f498a92eb24a24afc85783f101fe009c26b812f109e214c07b884728f60dbc9098d4f053a44a201ec0350026001c0e1830b05f2180c01e909520d2427c84483f10dbe1eac26b870d12b2252435d8854807b180c009800708e600d400a800306160be41898311068200f426b84e907e24a5491892d70f56) (ReplayFast.packedGroup 6 0x34016849507be005403240a588a200b200ac5bd0b76181420a848b119a0fec46095aa801b003401d802d07e2110c27e83d2801b00b40068015014a110c1d340a5802a01f6af2803a802b0054018c4950023111c016400d802a00b400684dd014a00440578447017d0036006801191ee233c00a802d089a00c2006c015005a00ec2de85b90b765f6c25a84b3002200342f385e30802234446d841d014a54f403e8494814b00b404dce610886129a00ac5bd0b7216ec00a84d9014a12d42598005013502962de85bb11ee23ec46788c707f20fec2ec8f48802b00b400a808f888e0e9a00ac0a509c2023c05788f7119e0052047c02d007602c4223808e816300b422384a6814b02d4460882711ea033405297db016102d62dc85bb016a12d425980051c8d02d647b88cf019a029405a80b18162005675880a5005a00ec05e80d50ed23b2c0aa8e430a1a005206ac02d1cf611cc75680e91df502f606680951b4902d647b88cf014a033401d80b5016202f46f18ecb1b5502f605a88f7119e029401d80bd08ca3b2c23940bd805e23dc46780a5013a02f41f78eb2817b112401640b19bba0274754409b801a177450083fa80b71da4a61402d80b6167402d80e70059016e2dc85b71a525f4c05e859f0b6e34640168445085a16f42db8d0d00b6124c248812315ea34c45b682d915ca338a02dc09501b6016c7348e7f0c0a384a047c30908b100b601d802d063a129a016c0db01c60f7c302803b01ba0f4c02d85b909f200b41d384e701aa026c1ee402d81c60f7c0478473005a0ea401d80dd07a613e406d86ed07ca14b4b148452805b016c06d802d01ed023e01d80dd07a613e402d80db01c60f7c30286ed005a02c427383a70ed2361c3cf87b70f761f04047831b0bee07540c781a707c619a41ee40b1807603741e984f900b6036c07183df0c0a1bb42de85b901aa0f741b9962902264f94210878b058a17dc058861d0a7d038e01d80dd07a61bb406d805b0b7616dc071847309f210e4b1683dd0e7e1da43b597df074e101446e84e701d9038e06d860100b610e470983dc81bb016c06d84e12fb623e447d88db118e3fb41ef97df01b9036e06d85bd0b72038c247859d1a15038ebe985b70076038c04a8e6100b62fa40ea83191e89039e2de85b9091e342a071c43f01b702dc24a40bd8b7216dc5f4859d17cd02de761803a806316f42dd80cd07f600c46e240af8dce041c5fa4095863a00ea02dc03b00b60c746fa405b812a3834017805b09ae02f204ac05b09ae00ec27e8e252fb623e446d80951c320f8420a84411c6d025621583e080b70f8402d843f1c19016e02d83e10076138401784e71c4a38ac37685d3016e38c405787690f6e1eec2ba808f0a5e025205bc3e10c0211142168e37016e386205ac0b52701016e02d8e0d005e02f2068c16f0197151c2ad40bd87c210b470c8445009638da02dc43f07c100ee02d843f007501f62188f7680d300a40178da4809701f420a403b80b6012c068803b088e10b471b8e0d1c32194c20a88cd118225149c58df5062e4d64703405b809600ec1f0805b00d20f4c05e849509d6129cb488009008902f6025844d07c101a626f806880b7012c1f0805b00d3113424a405b80960f8406883df0076016c24080290c0601a41f6405b80960f8401d80d107be016c253938b00d32304466841500cb10ec1ee405b80960f840aa80448097012c01d80d107be01941e9805b074e13bc03480bd07e2125205ec06507a6016c1d384ef012216e41f284eb01ce026e2c78d1680d3012c01d80d107be01941e9805b074e13bc30180910b7a16e4253810f062e0c6c3d58fd507ba10cc2c78bc703da116429681d907c61b4c1b495830d3a01a464381171af60b44586405b8c0616ec2db809b092a00b427283ed118e244405e855906361d2c02d84050622129a05ec4e50b7616dc2ac874b0616101204dc0651fde0f4a032c065092a026c21983dc8137019424a85bd285a237447d8a7f2f0501960168ee8809700ec0328603013602f40168ee901aa012c2168fc6809700ec032809b017a036c3d5860301aa16f42dc842d1e9a012c46c848f16ed012e2db859d0b3e032c248849300962bfa06dc42d0c0603542dc85b701b63f3427785d31ab6168c6b240db805a180c1f680d5118a2524463895101b6172c7a6874b06163c8a065c5bd0b6e1ba425e8d3e817b026c01d80650b7a10fc2dc85b7017a16b42cf85a71af235243d5849109263d146ba8b090536531464240bd8b7a16e405e859d091e34f205ec5bd0b7216dc69f8d5b0922124c2d18aff1aca1eac7a2804b85365314025409b8136019401d80bd019610fc071842d1eed038e2de8653285a23344a2831726b23d12065c0bd019613a421f8e60819710fc7c440bd8c0613942168f3e813700ec032860314fe02f404d85bd085a3f547bb409b817a00ec03286030b7a00b477484eb019610b404d8fd51cd1032e2de842d1faa3f1a052c5bd0b76596a04dc0bd09ae026c7208531014a13d204dc5d301c6043c2e985b90b6e032c04d85931a51038e2de85b90b6e07e46a840a5821e174c05280cb0b7a16e42db85a51a9102f62de85b70ba6343401d806514fe03ec21684930ba61eac30180bd074a3d147098f4c817b1eac30185bd01c613ac07780fd017903be0778e6881fb))) (q (ReplayFast.packedGroup 6 0x16875802b250200149418685004a49d40059265053e480c31f8d551a4100960159281000a4a0c34290eb004a015c14f80f9240618fc8ea9621085e210cb70926e800b43ac02b80f9000a49ac00592650066480c01592810c3a009401c95a124de51a41fb842d08aa49d435d858a8073009442688cb27f500ce012802b250208fcb1086ad10864d7c31f825723a9002e015803d2501001602b80f921d6011c901829b24b6013c002843f00da49d2002c03900ae03e433690eb004a3cbc93280330c0a16844b0821300e601dc03d807502ca230446585e10c9a49bc0058827109a0ff41ff842d013211540a587e7043e0754002404f8072015c07c802b25021ab435d9275087e4994b71863f11a5011e02b80f921d600ac9408079007a00ce87592650c0a14da015c047250600cc93a86b70c5a00ac05686cf2ca900ae023803324ea18b402b90eb01be1b3c0154033806610fc93240338066011e02382ab21d5011e023927501be024431680570e4e00aa023c0570882499415590eb01f2016a01ec03d087e49d201ec03d08f618fc013864a807b005c027400ba4ca41dc012809101a6002c2ed86070c0a4a14941831d053e0aa434385c52406496c23584af06da13ea005d07700fe034c29b800b00f25474901829f2506234c31f8191250100ce0c8928280632be457d8af515c6075c55c4027804e205c01886850e260df2018c027102e000c01887b901ad00c6001803100660c0c013807f01ea19043ae8047102e00f433d805d0a4d011e01881e3004e205c02380030da20aa40514047804e00c433597870a2500c6013800300021a141f8847f0e36157c0354027a4c6009c2e4400f801e15a400183f1027a157c0d0400f8166113432594c3197e44e44ec85690c921a5c30d800307e2492c2d78c97087e0fc42d682ad0abe011c14a84f7006238e4514800f24b5011e3e38bff12e241dc71c91d504e60f1a00bc69f00d2005c12d8201008e079a034c01700ca1d8489c9370802f1a7c0478083002e00cc034881f0d921f6c342806500fa41dc9419275012e499401481050caa025204bc01700d21b2434f80650fb6207c047808300fa49d401994c324d6025c21b926e812f41dc07286ad0912025614e9202811f005c0198069103e1b24342806500fe1ab471c800f21d64a0c93a80c9298649ac036c87f2751005e034881f103a1b243ed80650d3e01fca61806d011e005c3bc408f80665a8c32d86a900fb25c4abd86b280db01a403294c3103a1f6c34f80832e3901a634f8685277608cc032843f0191019600180650c8201a4398806b0142531c9f08307014d01a603286410d3e1be405089f905261ce2032c8171e8501762b8856d2895016e140824c80830d645df40078682001c11b83410362229a003c1cb0682001c0cb400d9f062ce41a98c38800f019401983410396000430f85b100b601a4003826100820a440064041902e0834398861f26d2029c186805d2ed5001e3988041000d01a61a080330396000434f869d0d321b04baa86c5002e085a032c0330682072c00085b103fe016c41982ef00831cc440b861f041a0c343c9976b0082017622383ad0559016e40b805b068200cc0e580010c3e09a417b83b105260eb405185f680b700cc1a081cb000244e401983410396000430f813f02721a8402d97b50cee02aa02dc0330682072c00087310272056c182800680971f5c04940478006109c023819526d1011614f94da807f01fcb65403d8d2e09aa01dc3ad0b6500c629c959c805f0c6476587692bca1bc40cb83cd00b90016002955c805b00146274015800a5762008c0051069003615c8096800b0014016808f0022003402d803a801b0034016844707510046008802f00fa00c2008c02d000a023c00a800d005a00ec01e80950a0a00441d484a7007e0f4c376852d2c520f74022845107bd00f601e802c802b00b400a803d888e11ca00ac02d000a00f41d384311f9a011400a403d805a003401e80651b9612046d581e5012a375c29580691b4a13846e8804b055637a2032c03d014a027401684651d6610c40228e9e807b00b4155802d053a00f2022c6b900d900f6016803d07c63b8c21886b900da3b3201ec02d0b720ac401e83df086226bc7eb403d8c0200f435c8402807f1384bee8982805f001401683a708863e22002c005062600ea002c005023a01142a181a1007e139c01780651b7205c45b3809b1bae5f6cb158434813713e401d4065800a00fc273802f0b7616dc0684045887a0034002803f09ce00bc01d85bb0b6e0c4c78f8171019500fe006802d007e00b405b8495008a37140749706808b00b401d8319008a021c14e853a808b00140b78057023a150c2dd85b7280e348c5b6823b2b9d00160168005012a026a01fcf7108860ea2002c005016200b401d85010dda514c022810f00125bfc0ee81e1013e1b840af803e800b00342dc85bb0b6e02547388e6509b202f4032952102ca02d42ad800501e6242a032c0951ce213640068e650b7616dc03480af1cf6019430e8bf90ab102be04a8da500d239c426c80b5015e05cc72840af8076260c46088f5015e0bf472540bd812a39c4253802d007603a40348da5016a05cc1898e50816b16ec2db84d90ab601962dc85bb1216244447a88c71c8e12ca00ac449202500360168447014a) (q (ReplayFast.packedGroup 6 0x5c00c820d2ca6161c3da809d05261d8c2f94019902e525c2b8869f007201841188092802f066cb8a400b801a004400585670182055c04380150a861a7c00c801704665c5200cc087001a00bc1ce96890a7600e425880c6802f005c6168c45188e31040f98c2280170034043801928e6066c3b1800b298d005e00686ad00620b4c51e8a3f002e338a00cc19b002215d40068087002a150c00680870d3e1ab409e811908c21d34a6394fd00620a140a382d3147a28fc00bcbd519721c5467440158d3e44e401b4011802a004400e801901ea24ec0d04015801a021c34f80170da90046043800d00ca005c00a802128e60014008973305a60432008d33b002100860ad800c802b01946168ce719c600540ad8c92803f406c65c4015802e0c841a5933b000a5b94008c73b009e55c413289ac801b1724006801515860b44603839b002233b42928041074a0d64a1980330bf100469318ae5001a00546228803182a2b0c1688c070736308c1da8b2f19da1bec11281492e5a3104292958b07725e7c06c811d1246247c4508967002201340d58ba6802b003493182d70c962be402c86330496005400f8adb15ca2a9c3d089f1280e2bd200fc359002b003416b805f07362b7c1e88bbf1aae2bd457d8ab9002a0a143de8bda802b0e942fc400d801a295452b8ce51886017c1cd8ccb002a531400f8d3900060f446ab8d310dee406c5f5401f80062efa00acaf7001a3394621805f0736332c142800314ae29541e88bbf1aae34c469c8beb072206ac0db901b115e0384434400d87861722004c155015a03c40018015001a5134004801f114e002424e800d00ce001200fc015001a1274004976c802b00340118055005600340118b5a801b009c02d8ba7004e311c0068ba3006a009c034815508f6002403f901f124224944ad8953003e0e4c1f38341015a55cc01286b9002a18fcb65802111be03aa00ac00d002a009c24e800900ae4ae45b28552804b00340348035101211ec0a981f10dfa1f3c35f862d00ae1df200fc027003d0036013800d003f0094616400d804e01a46228015006a016c23d8009078600b459c800d2b26155caef808106ae248c00f885d1142259c175805d183d00b61e1802700d2311400a805b093a11ec004807f005a0d5c1c98b1517560d4caef80491246007c42e88a112ce0bac02e8ba0805b0f0c0138069188a016c23d800900fe564c58a83e706822ca408a802d02d20112016c47b00d2002402d8027188a564c58a901f1242256c432891f11520f9c01a8809087e05543c281f306ee523c9ea941d015a0224192401580d200d4404802700b6127423d800907160e74016803f00a2010c622959309262c54b968b3107ce407c191868b0029010e01f802d0716009c034847b0012010c59c4051801201165958043ab26311201fc3a5004e30b2016c05b001212741d28b21073a0e2c03480351012009c21f815508f600fc17f82a718422cb461c8ba513de27b4ab9901f011a06ac78d83791256304c044811f005a124c05d8c2e807f11ec0218069008a0f9c1a083a5004e0554004807f05fe0a9cab98f1b007e03aa022c05b001212741d2802702aa11ec17f82a7162a55cc78d8ba1068a07d2021c3a5071601a40aa847b00120bfc15395731e36048448c4035806a009e01380732b1e016c0368068804f0b5401386b90c5a01ccac7806900b611ec03f80ad00de33a45ea80450376010c65c402785aa01ccac78ce905aa009c039958f19ce01cc056847b00b601a4ac78009093a2c8424980510cda010c0318cb900d211ec66d8285000600fc156406380b62f52028d4b126b61f3c34494b929fe2f5a013c0732b1e1cfc03182d5001225c41a0849d02aa01fc249864b0b2a0144472802680c701ccac782d500c60b5402d8009093a01ccac78b2100d218cc23d8d250e7e01fc1b084930c9601640298c930036337a039c025010d01b623d800900fe34e45f58b6f19ca0d3c1f34069804a12740348ce280d7244cb52405b82aa02a202bc15501522e8c011849d08f6015c02c805b068207d202dc05700b6237c41089f480af2e8c02b8087008b000c06280450f1a1a9c45240578006016c0aa80a91746008c24e847b001202b4021803f055a0a1400591e509f626440e2403f86320a6c01f94da8047008c00180c280471b0c04987910f1e015c1f983af0b5a008a02bc6c300fe015c30f808a80af16b424e8009101e1c6400186ea804701fc0d48613093a05540048447004655cc14c84d300ad00fe01f878c80d3127403f8d3105aa3102033c5ad2139018e0048b56804f09f438e400f804e003a02ec22702922b740314015923e1d0c00a405b9746021a02bd6b90aee06a415d4013abca004c3b48003019101362ab8725010a0d342f482e30dfa013202ac5f1075e1a1c311404f8bea17c433b84b8808f0d04003813b00a900f63ec80668017000c00540398d3e1be2012c3a5004900de341878680670a140e2402f851e021a015c9f7101e1c641d787e30c361f42014d59d0afa0012012c00308d5004e01782ec801709840ca4005800a070c83b400580564a040059265002618fc8ea803704e6009494184ff088e0012012c01300564a0431f91d50016499400282a51aaa097401240138016499401480050d5a1a1414e92830026480a012c44924e9) (ReplayFast.packedGroup 4 0x24001800d2496000c0068087000a4f84142828f000e000402c872708f6002c1c78ac303360a6c14e8047040500060068087000a4f840cd829b000210fc007400b934e0712003c087001a0014a9a843f03360002002c00d010e001c00280150281001600391390f3e0044009800b001a001c45380870e4e11ec00b800515c62be455383e70aae2ae41c38018800b005c006872708f60044009800b000e229c115824b003a014c00d80052e5a0b4c2ca401b914e02e404385430ba2248c450801b03ea1d241c3838e803700a4169801b0441007600684910e4d005e0fd800c8027007457a4007801a021c40b8f43010e0034032854300160044115869f0c82024c0258793007a05040098007003e00743ff85cd002e247c1ed8a2b00d6293a00fcae315860d3c553401d9eb6310200bc00d0d5a005c16989f3174e1c546114017947a033c5ea4013810e0034032869f009605040498641007a1e4c00985430022002c0388685117211ec223801920fa43bc00b87ab0076080a00ccae315ea5afc56f4017801a1a14008800b00e21ab483e90ef0f561d2416985af147a28fc671801f17a9004600689a7010d002e0068087134e004400680870d3e002c00b804b006d005e006800b0022005c0098236802f0034008800b102e021c34f9497198a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38902 : (runProg 6 (evenMask 217) (s38902,get4 s38902 0) p38902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h86 h88 h90 h100 h102 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3268 63),Z6664,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),(R Z4248 u84 84),Z7422,(R u79 Z744 79)⟩,⟨Z1791,(R Z5209 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2544 49),Z6054,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3517,Z6831,(R u1 Z213 1)⟩,⟨(R u24 Z989 24),Z4684,Z7679,(R u24 Z989 24)⟩,⟨Z2040,Z5491,Z2040,Z2040⟩,⟨(R u102 Z2793 102),Z6164,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3713,Z6992,(R u1 Z415 1)⟩,⟨(R u90 Z1320 90),Z4886,Z7807,(R u90 Z1320 90)⟩,⟨Z2172,Z5750,Z2172,Z2172⟩,⟨Z2976,Z6428,Z2976,Z2976⟩⟩,⟨⟨Z593,Z3881,Z7128,Z593⟩,⟨Z1494,Z5038,Z1494,Z1494⟩,⟨Z2295,Z5874,Z2295,Z2295⟩,⟨Z3123,Z6544,Z3123,Z3123⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3300 127),Z6703,(R u65 Z32 65)⟩,⟨(R u15 Z761 15),Z4452,Z7583,(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R Z5247 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2632 113),Z6076,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3575,Z6867,(R u86 Z276 86)⟩,⟨(R u86 Z1110 86),(R Z4734 u84 84),Z7706,(R u86 Z1110 86)⟩,⟨Z2076,(R (R Z5611 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u127 Z2846 127),Z6264,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z470,Z3759,Z7026,Z470⟩,⟨Z1341,Z4917,Z7846,Z1341⟩,⟨Z2197,(R (R Z5774 u36 36) u100 100),Z2197,Z2197⟩,⟨Z3018,Z6460,Z3018,Z3018⟩⟩,⟨⟨Z615,Z4024,Z7149,Z615⟩,⟨(R u90 Z1533 90),(R Z5060 u84 84),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u110 Z2381 110),Z5956,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3182,Z6570,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3359,Z6729,(R u1 Z104 1)⟩,⟨(R u79 Z793 79),(R (R Z4516 u36 36) u100 100),Z7615,(R u79 Z793 79)⟩,⟨(R u102 Z1962 102),(R (R (R Z5273 u36 36) u84 84) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2678,Z6106,Z2678,Z2678⟩⟩,⟨⟨(R u79 Z328 79),Z3632,Z6896,(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R Z4773 u84 84),Z7731,(R Z1179 u88 88)⟩,⟨Z2113,Z5660,Z2113,Z2113⟩,⟨Z2886,Z6306,Z2886,Z2886⟩⟩,⟨⟨(R Z507 u66 66),Z3799,Z7071,(R Z507 u66 66)⟩,⟨Z1394,Z4963,Z1394,Z1394⟩,⟨Z2241,Z5820,Z2241,Z2241⟩,⟨Z3073,Z6492,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z658 79),Z4100,Z7171,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5116,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5988,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3222 110),Z6600,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3439,Z6791,(R Z164 u36 36)⟩,⟨Z960,Z4628,Z7642,Z960⟩,⟨Z1990,Z5451,Z1990,Z1990⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3670,Z6972,(R u24 Z369 24)⟩,⟨(R u24 (R Z1208 u22 22) 24),Z4846,Z7757,(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2145,(R (R Z5712 u36 36) u100 100),Z2145,Z2145⟩,⟨(R u49 Z2926 49),Z6342,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3854,Z7106,(R u79 Z557 79)⟩,⟨Z1430,Z5010,Z1430,Z1430⟩,⟨(R Z2267 u36 36),Z5847,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3107,Z6524,Z3107,Z3107⟩⟩,⟨⟨Z708,Z4176,Z7352,Z708⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5147,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2514 49),Z6018,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),Z6631,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3272 63),Z6672,(R u1 Z7 1)⟩,⟨(R u79 Z748 79),Z4344,Z7450,(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5215 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z6060,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z237 65),Z3524,Z6836,(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),Z4700,Z7686,(R Z1045 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5503,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2806,Z6236,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3722,Z6998,(R u65 Z434 65)⟩,⟨(R u90 Z1324 90),Z4894,Z7817,(R u90 Z1324 90)⟩,⟨Z2176,(R (R Z5762 u36 36) u100 100),Z2176,Z2176⟩,⟨(R Z2988 u26 26),Z6438,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z601,Z3886,Z7132,Z601⟩,⟨Z1499,Z5042,Z1499,Z1499⟩,⟨(R Z2318 u46 46),Z5910,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3140 63),Z6551,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z6708,(R u1 Z39 1)⟩,⟨(R u15 Z765 15),Z4468,Z7588,(R u15 Z765 15)⟩,⟨Z1923,(R Z5256 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6082,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3589,Z6875,(R u86 Z287 86)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z4745,Z7712,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2089,(R (R Z5615 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u127 Z2852 127),Z6275,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z481,Z3763,Z7034,Z481⟩,⟨Z1349,(R Z4924 u84 84),Z1349,Z1349⟩,⟨Z2212,(R (R Z5779 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u63 Z3037 63),Z6468,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4044,Z7153,(R u15 Z620 15)⟩,⟨(R u90 Z1539 90),(R Z5066 u84 84),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5966,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3192,Z6575,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,Z6737,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4564 u36 36) u100 100),Z7621,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1966 102),(R Z5294 u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),Z6112,(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z3639,Z6920,(R u79 Z340 79)⟩,⟨(R u24 Z1188 24),(R Z4781 u84 84),Z7739,(R u24 Z1188 24)⟩,⟨Z2122,(R (R Z5668 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2902,Z6314,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z518 15),Z3813,Z7079,(R u15 Z518 15)⟩,⟨Z1402,Z4986,Z1402,Z1402⟩,⟨Z2246,Z5828,Z2246,Z2246⟩,⟨Z3086,Z6500,Z3086,Z3086⟩⟩,⟨⟨Z671,Z4116,Z7330,Z671⟩,⟨(R Z1653 u88 88),Z5127,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2475 u46 46),Z5994,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3233 63),Z6608,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z3456,Z6815,(R (R Z188 u66 66) u84 84)⟩,⟨(R (R Z965 u81 81) u84 84),Z4640,Z7653,(R (R Z965 u81 81) u84 84)⟩,⟨Z2004,Z5458,Z2004,Z2004⟩,⟨(R u113 Z2745 113),Z6139,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z392,Z3689,Z6976,Z392⟩,⟨(R Z1260 u26 26),Z4857,Z7762,(R Z1260 u26 26)⟩,⟨Z2152,(R (R Z5716 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2940 113),Z6347,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z568,Z3861,Z7113,Z568⟩,⟨Z1439,(R (R Z5015 u36 36) u100 100),Z1439,Z1439⟩,⟨Z2274,Z5853,Z2274,Z2274⟩,⟨Z3111,Z6528,Z3111,Z3111⟩⟩,⟨⟨(R u110 Z717 110),(R Z4204 u84 84),Z7360,(R u110 Z717 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5153 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2519 49),Z6023,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3256 127),Z6642,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3292 127),Z6682,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4360,Z7478,(R u79 Z752 79)⟩,⟨Z1871,(R Z5235 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2598 49),Z6066,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3547,Z6840,Z247⟩,⟨(R u86 Z1052 86),Z4712,Z7691,(R u86 Z1052 86)⟩,⟨(R u102 Z2059 102),Z5597,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u63 Z2821 63),Z6248,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3729,Z7015,(R u65 Z446 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z4901,Z7825,(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u110 Z2180 110),(R (R Z5766 u36 36) u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2994,Z6446,Z2994,Z2994⟩⟩,⟨⟨Z606,Z3954,Z7137,Z606⟩,⟨Z1510,Z5047,Z1510,Z1510⟩,⟨(R u110 Z2327 110),Z5930,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3154 127),Z6559,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z6713,Z88⟩,⟨(R u79 Z785 79),Z4488,Z7594,(R u79 Z785 79)⟩,⟨(R u102 Z1954 102),(R Z5261 u84 84),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2656,Z6091,Z2656,Z2656⟩⟩,⟨⟨Z300,Z3596,Z6882,Z300⟩,⟨(R u24 Z1130 24),Z4750,Z7717,(R u24 Z1130 24)⟩,⟨Z2102,Z5639,Z2102,Z2102⟩,⟨Z2862,Z6286,Z2862,Z2862⟩⟩,⟨⟨(R Z485 u26 26),Z3769,Z7057,(R Z485 u26 26)⟩,⟨Z1369,(R Z4929 u84 84),Z1369,Z1369⟩,⟨Z2219,(R (R Z5783 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u127 Z3051 127),Z6474,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4064,Z7158,(R u15 Z632 15)⟩,⟨Z1553,(R Z5072 u84 84),Z1553,Z1553⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5972,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R Z3201 u46 46),Z6584,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,Z6746,(R u65 Z129 65)⟩,⟨Z926,(R (R Z4572 u36 36) u100 100),Z7630,Z926⟩,⟨(R u110 (R u102 Z1970 102) 110),(R Z5300 u84 84),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u49 Z2705 49),Z6123,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3645,Z6961,(R u79 Z346 79)⟩,⟨(R u24 Z1192 24),(R (R Z4803 u36 36) u100 100),Z7746,(R u24 Z1192 24)⟩,⟨Z2133,Z5693,Z2133,Z2133⟩,⟨(R Z2909 u88 88),Z6322,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3823,Z7097,(R u79 Z539 79)⟩,⟨Z1412,Z4991,Z1412,Z1412⟩,⟨Z2254,Z5834,Z2254,Z2254⟩,⟨Z3091,Z6507,Z3091,Z3091⟩⟩,⟨⟨Z683,(R Z4124 u84 84),Z7335,Z683⟩,⟨(R Z1657 u88 88),Z5135,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2479,Z5999,Z2479,Z2479⟩,⟨(R u63 Z3239 63),Z6618,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),Z3463,Z6819,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u24 Z975 24),Z4656,Z7666,(R u24 Z975 24)⟩,⟨Z2024,(R (R Z5465 u36 36) u100 100),Z2024,Z2024⟩,⟨(R (R Z2776 u22 22) u38 38),Z6147,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3694,Z6981,(R Z402 u88 88)⟩,⟨(R u90 Z1267 90),(R (R Z4862 u36 36) u100 100),Z7775,(R u90 Z1267 90)⟩,⟨Z2164,Z5735,Z2164,Z2164⟩,⟨(R u113 Z2952 113),Z6410,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z581,Z3868,Z7119,Z581⟩,⟨Z1454,(R (R Z5019 u36 36) u100 100),Z1454,Z1454⟩,⟨Z2284,Z5858,Z2284,Z2284⟩,⟨Z3115,Z6535,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z731 15),(R Z4212 u84 84),Z7378,(R u15 Z731 15)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),Z5167,(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2531 113),Z6028,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6647,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3296 127),Z6686,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R (R Z4432 u36 36) u100 100),Z7573,(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),(R Z5243 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2621 113),Z6071,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3559,Z6847,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1075 u81 81),Z4724,Z7696,(R Z1075 u81 81)⟩,⟨Z2066,Z5604,Z2066,Z2066⟩,⟨(R u127 Z2834 127),Z6255,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3739,Z7020,(R u65 Z452 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z4909,Z7832,(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2189,(R (R Z5770 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u90 Z3004 90),Z6454,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z611,Z4000,Z7144,Z611⟩,⟨(R u90 Z1527 90),Z5053,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u110 Z2331 110),Z5942,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3165 127),Z6564,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3352,Z6721,(R u1 Z92 1)⟩,⟨(R u79 Z789 79),Z4504,Z7604,(R u79 Z789 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5267 u84 84),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2670 u36 36),Z6096,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u15 Z314 15),Z3615,Z6891,(R u15 Z314 15)⟩,⟨Z1167,(R (R Z4758 u36 36) u100 100),Z7724,Z1167⟩,⟨Z2108,(R (R Z5653 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u24 Z2872 24),Z6291,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u90 Z491 90),Z3793,Z7063,(R u90 Z491 90)⟩,⟨Z1389,(R Z4936 u84 84),Z1389,Z1389⟩,⟨Z2236,(R (R Z5787 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u127 Z3062 127),Z6486,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4081 u36 36) u100 100),Z7164,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5097,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5983,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3211 110),Z6595,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨Z146,Z3420,Z6769,Z146⟩,⟨Z937,(R (R Z4580 u36 36) u100 100),Z7636,Z937⟩,⟨Z1980,(R Z5311 u84 84),Z1980,Z1980⟩,⟨(R u49 Z2719 49),Z6127,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3663,Z6968,(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),Z4827,Z7752,(R u24 Z1202 24)⟩,⟨Z2138,Z5706,Z2138,Z2138⟩,⟨(R u49 Z2914 49),Z6330,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3845,Z7101,(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),Z5006,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2263 u36 36),Z5841,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3097,Z6512,Z3097,Z3097⟩⟩,⟨⟨(R Z694 u46 46),Z4160,Z7341,(R Z694 u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5141,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z6008,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),Z6624,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3498,Z6826,(R u1 Z200 1)⟩,⟨Z979,Z4668,Z7671,Z979⟩,⟨Z2029,(R (R Z5470 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2782 102),Z6158,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z406,Z3701,Z6987,Z406⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z4866 u36 36) u100 100),Z7786,(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u110 Z2168 110),Z5741,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2958 113),Z6420,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z588,Z3876,Z7123,Z588⟩,⟨Z1471,Z5033,Z1471,Z1471⟩,⟨Z2291,Z5865,Z2291,Z2291⟩,⟨Z3119,Z6540,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z737 15),(R Z4232 u84 84),Z7390,(R u15 Z737 15)⟩,⟨(R Z1786 u36 36),Z5184,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2537 113),Z6038,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3264,Z6652,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3269 63),Z6667,(R u1 Z4 1)⟩,⟨(R u79 Z745 79),Z4320,Z7429,(R u79 Z745 79)⟩,⟨Z1808,(R Z5210 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6056,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3519,Z6832,(R u65 Z221 65)⟩,⟨Z990,Z4688,Z7680,Z990⟩,⟨Z2050,Z5495,Z2050,Z2050⟩,⟨(R u86 Z2794 86),Z6167,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u1 Z420 1),Z3716,Z6993,(R u1 Z420 1)⟩,⟨(R u90 Z1321 90),Z4890,Z7809,(R u90 Z1321 90)⟩,⟨(R u110 Z2173 110),Z5751,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2977,Z6430,Z2977,Z2977⟩⟩,⟨⟨Z595,Z3882,Z7129,Z595⟩,⟨Z1495,Z5039,Z1495,Z1495⟩,⟨Z2312,Z5882,Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z6546,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3316,Z6704,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u15 Z762 15),Z4456,Z7585,(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R (R Z5248 u36 36) u84 84) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2633 113),Z6078,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3578,Z6868,(R u102 Z277 102)⟩,⟨(R u86 Z1111 86),Z4736,Z7707,(R u86 Z1111 86)⟩,⟨(R Z2081 u100 100),(R (R Z5612 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2847 127),Z6267,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z472,Z3760,Z7028,Z472⟩,⟨Z1343,Z4918,Z7847,Z1343⟩,⟨Z2198,(R (R Z5775 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u63 Z3024 63),Z6463,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z616,Z4028,Z7150,Z616⟩,⟨(R u86 Z1534 86),(R Z5061 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5958,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3184,Z6571,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,Z6730,(R u65 Z115 65)⟩,⟨(R u79 Z794 79),Z4548,Z7616,(R u79 Z794 79)⟩,⟨(R u102 Z1963 102),(R (R (R Z5274 u36 36) u84 84) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6107,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z331 79),Z3633,Z6898,(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z4774 u36 36) u84 84) u100 100),Z7732,(R Z1180 u88 88)⟩,⟨Z2115,Z5661,Z2115,Z2115⟩,⟨Z2888,Z6308,Z2888,Z2888⟩⟩,⟨⟨Z512,Z3800,Z7072,Z512⟩,⟨Z1399,Z4979,Z1399,Z1399⟩,⟨Z2242,Z5821,Z2242,Z2242⟩,⟨Z3075,Z6494,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z659 79),Z4104,Z7172,(R u79 Z659 79)⟩,⟨Z1606,(R (R Z5117 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5990,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3223 110),Z6603,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3451,Z6807,(R Z165 u36 36)⟩,⟨Z961,Z4632,Z7646,Z961⟩,⟨Z1996,Z5453,Z1996,Z1996⟩,⟨(R u113 Z2739 113),Z6132,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z370 24),Z3680,Z6973,(R u24 Z370 24)⟩,⟨Z1235,(R (R Z4849 u36 36) u100 100),Z7758,Z1235⟩,⟨Z2146,(R (R Z5713 u36 36) u100 100),Z2146,Z2146⟩,⟨(R u49 Z2929 49),Z6343,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z562,Z3858,Z7108,Z562⟩,⟨(R u90 Z1432 90),Z5011,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2269,Z5848,Z2269,Z2269⟩,⟨Z3108,Z6525,Z3108,Z3108⟩⟩,⟨⟨(R u110 Z710 110),Z4180,Z7354,(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5150 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2515 49),Z6019,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z6632,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3273 63),Z6678,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4348,Z7451,(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R Z5218 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2595 49),Z6062,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3525,Z6837,(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z4704,Z7688,(R Z1046 u22 22)⟩,⟨(R Z2054 u38 38),Z5506,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),Z6242,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3725,Z6999,(R u65 Z437 65)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z4895,Z7818,(R u90 (R u82 Z1325 82) 90)⟩,⟨Z2177,(R (R Z5763 u36 36) u100 100),Z2177,Z2177⟩,⟨(R Z2989 u26 26),Z6440,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z602,Z3902,Z7134,Z602⟩,⟨Z1500,Z5043,Z1500,Z1500⟩,⟨(R Z2319 u46 46),Z5914,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3151 127),Z6552,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,Z6710,(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R (R Z4475 u36 36) u100 100),Z7589,(R u15 Z766 15)⟩,⟨(R u102 Z1951 102),(R Z5257 u84 84),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2645,Z6083,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z288 102),Z3591,Z6876,(R u102 Z288 102)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4747,Z7713,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2090,(R (R Z5616 u36 36) u100 100),Z2090,Z2090⟩,⟨Z2855,Z6276,Z2855,Z2855⟩⟩,⟨⟨(R Z482 u26 26),Z3764,Z7035,(R Z482 u26 26)⟩,⟨Z1355,(R Z4925 u84 84),Z1355,Z1355⟩,⟨Z2214,(R (R Z5780 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u127 Z3045 127),Z6470,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4048,Z7155,(R u15 Z621 15)⟩,⟨(R u86 Z1541 86),(R Z5069 u84 84),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u110 (R u102 Z2389 102) 110),Z5967,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3195,Z6576,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3378,Z6738,(R u65 Z126 65)⟩,⟨Z917,(R (R Z4565 u36 36) u100 100),Z7622,Z917⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z5295 u84 84),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),Z6119,(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z3641,Z6922,(R u79 Z341 79)⟩,⟨(R u24 Z1189 24),(R Z4782 u84 84),Z7740,(R u24 Z1189 24)⟩,⟨Z2125,(R (R Z5669 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2906,Z6316,Z2906,Z2906⟩⟩,⟨⟨(R u15 Z519 15),Z3814,Z7080,(R u15 Z519 15)⟩,⟨Z1403,Z4988,Z1403,Z1403⟩,⟨Z2248,Z5830,Z2248,Z2248⟩,⟨Z3087,Z6502,Z3087,Z3087⟩⟩,⟨⟨Z676,Z4117,Z7331,Z676⟩,⟨(R Z1654 u88 88),(R (R Z5128 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2476 u46 46),Z5995,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3234 63),Z6610,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3458,Z6816,(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z966 u81 81) u84 84),Z4644,Z7655,(R (R Z966 u81 81) u84 84)⟩,⟨Z2015,Z5460,Z2015,Z2015⟩,⟨Z2750,Z6140,Z2750,Z2750⟩⟩,⟨⟨Z397,Z3690,Z6977,Z397⟩,⟨(R u90 Z1262 90),Z4858,Z7766,(R u90 Z1262 90)⟩,⟨Z2156,Z5727,Z2156,Z2156⟩,⟨(R u113 Z2943 113),Z6348,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z576,Z3863,Z7115,Z576⟩,⟨(R Z1445 u84 84),(R (R Z5016 u36 36) u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2275,Z5855,Z2275,Z2275⟩,⟨Z3112,Z6530,Z3112,Z3112⟩⟩,⟨⟨Z718,(R Z4208 u84 84),Z7361,Z718⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5154 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2520 49),Z6024,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3257 127),Z6643,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3293 127),Z6683,(R u1 Z13 1)⟩,⟨(R u79 Z753 79),Z4364,Z7486,(R u79 Z753 79)⟩,⟨Z1886,(R Z5236 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2607 49),Z6067,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z249,Z3551,Z6841,Z249⟩,⟨(R u86 Z1053 86),Z4716,Z7692,(R u86 Z1053 86)⟩,⟨(R u102 Z2060 102),(R (R Z5598 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2823 63),Z6250,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7016,(R u65 Z447 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z4902,Z7826,(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u110 Z2181 110),(R (R Z5767 u36 36) u100 100),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u90 Z2995 90),Z6448,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z607,Z3966,Z7138,Z607⟩,⟨Z1516,Z5049,Z1516,Z1516⟩,⟨(R u110 Z2328 110),Z5931,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3162 127),Z6560,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z6718,(R u1 Z89 1)⟩,⟨(R u79 Z786 79),Z4492,Z7595,(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5264 u84 84),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2665,Z6092,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z305 15),Z3601,Z6883,(R u15 Z305 15)⟩,⟨(R u24 Z1132 24),(R Z4751 u84 84),Z7718,(R u24 Z1132 24)⟩,⟨Z2104,Z5642,Z2104,Z2104⟩,⟨(R u24 Z2866 24),Z6287,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z486,Z3771,Z7058,Z486⟩,⟨Z1381,(R Z4933 u84 84),Z1381,Z1381⟩,⟨Z2223,(R (R Z5784 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6476,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4072,Z7160,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5090,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u110 Z2397 110),Z5978,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R Z3202 u46 46),Z6590,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,Z6747,(R u65 Z130 65)⟩,⟨Z934,(R (R Z4576 u36 36) u100 100),Z7631,Z934⟩,⟨(R u102 Z1973 102),(R Z5307 u84 84),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2706 49),Z6124,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z353,Z3649,Z6963,Z353⟩,⟨(R u24 Z1199 24),Z4806,Z7747,(R u24 Z1199 24)⟩,⟨Z2134,Z5694,Z2134,Z2134⟩,⟨(R Z2910 u88 88),Z6323,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z543 79),Z3829,Z7098,(R u79 Z543 79)⟩,⟨Z1413,Z4996,Z1413,Z1413⟩,⟨Z2255,Z5836,Z2255,Z2255⟩,⟨Z3092,Z6508,Z3092,Z3092⟩⟩,⟨⟨Z685,Z4140,Z7336,Z685⟩,⟨Z1659,Z5136,Z1659,Z1659⟩,⟨(R u110 Z2491 110),Z6002,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3241 63),Z6620,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z194,Z3464,Z6821,Z194⟩,⟨(R u24 Z976 24),Z4660,Z7667,(R u24 Z976 24)⟩,⟨Z2025,(R (R Z5466 u36 36) u100 100),Z2025,Z2025⟩,⟨(R (R Z2777 u22 22) u38 38),Z6148,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3696,Z6982,(R Z403 u88 88)⟩,⟨(R u90 Z1268 90),(R (R Z4863 u36 36) u100 100),Z7777,(R u90 Z1268 90)⟩,⟨Z2165,Z5737,Z2165,Z2165⟩,⟨(R u113 Z2953 113),Z6411,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z585,Z3873,Z7120,Z585⟩,⟨Z1465,(R (R Z5020 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2287,Z5859,Z2287,Z2287⟩,⟨Z3116,Z6536,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4213 u36 36) u84 84) u100 100),Z7382,(R u15 Z732 15)⟩,⟨Z1765,Z5177,Z1765,Z1765⟩,⟨(R u113 Z2532 113),Z6030,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6648,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3297 127),Z6687,(R u65 Z27 65)⟩,⟨Z758,Z4440,Z7577,Z758⟩,⟨(R Z1896 u38 38),(R Z5244 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2622 113),Z6073,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3560,Z6862,(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z4728,Z7700,(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u102 Z2070 102),Z5605,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 Z2837 127),Z6256,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z455,Z3741,Z7021,Z455⟩,⟨(R u90 Z1333 90),Z4910,Z7836,(R u90 Z1333 90)⟩,⟨Z2191,(R (R Z5771 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u90 Z3007 90),Z6455,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z612,Z4004,Z7145,Z612⟩,⟨(R u86 Z1528 86),Z5055,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2347,Z5950,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6566,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3353,Z6724,(R u1 Z100 1)⟩,⟨(R u79 Z790 79),Z4512,Z7610,(R u79 Z790 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R (R Z5269 u36 36) u84 84) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R Z2671 u36 36),Z6098,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z315 15),Z3618,Z6893,(R u15 Z315 15)⟩,⟨Z1168,Z4760,Z7725,Z1168⟩,⟨Z2109,Z5655,Z2109,Z2109⟩,⟨(R u24 Z2875 24),Z6292,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u90 Z497 90),Z3794,Z7066,(R u90 Z497 90)⟩,⟨Z1390,Z4955,Z1390,Z1390⟩,⟨Z2237,Z5817,Z2237,Z2237⟩,⟨(R u127 Z3063 127),Z6488,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4084 u36 36) u100 100),Z7165,(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5099,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5984,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3215 110),Z6596,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨Z158,Z3433,Z6774,Z158⟩,⟨Z939,(R (R Z4584 u36 36) u100 100),Z7638,Z939⟩,⟨Z1983,(R Z5312 u84 84),Z1983,Z1983⟩,⟨(R u113 Z2727 113),Z6128,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z364,Z3665,Z6969,Z364⟩,⟨(R u24 (R Z1203 u22 22) 24),(R (R Z4828 u36 36) u100 100),Z7753,(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2139,Z5707,Z2139,Z2139⟩,⟨(R u49 Z2917 49),Z6332,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3847,Z7102,(R u79 Z551 79)⟩,⟨(R u90 Z1423 90),Z5007,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2264 u36 36),Z5843,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3099,Z6514,Z3099,Z3099⟩⟩,⟨⟨(R Z695 u46 46),Z4164,Z7343,(R Z695 u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5144,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),Z6010,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3249 127),Z6625,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3500,Z6827,(R u1 Z201 1)⟩,⟨Z980,Z4676,Z7672,Z980⟩,⟨Z2030,(R (R Z5471 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u86 Z2783 86),Z6159,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z408 1),Z3703,Z6989,(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),(R (R Z4867 u36 36) u100 100),Z7790,(R u90 Z1317 90)⟩,⟨(R u110 Z2169 110),Z5747,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z2961,Z6422,Z2961,Z2961⟩⟩,⟨⟨Z589,Z3878,Z7125,Z589⟩,⟨Z1490,Z5035,Z1490,Z1490⟩,⟨(R Z2292 u100 100),Z5867,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3120,Z6541,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z741 15),(R Z4236 u84 84),Z7391,(R u15 Z741 15)⟩,⟨(R Z1787 u36 36),Z5189,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6040,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨(R u63 Z3265 63),Z6654,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3270 63),Z6668,(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z4332 u36 36) u100 100),Z7445,(R u79 Z746 79)⟩,⟨Z1809,(R Z5211 u84 84),Z1809,Z1809⟩,⟨(R u49 Z2547 49),Z6058,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3521,Z6833,(R u65 Z226 65)⟩,⟨Z1023,Z4692,Z7681,Z1023⟩,⟨(R (R Z2051 u36 36) u38 38),Z5499,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6168,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u1 Z423 1),Z3718,Z6994,(R u1 Z423 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z4891,Z7811,(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u110 Z2174 110),Z5752,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z2986,Z6432,Z2986,Z2986⟩⟩,⟨⟨Z599,Z3883,Z7130,Z599⟩,⟨Z1496,Z5040,Z1496,Z1496⟩,⟨Z2313,Z5890,Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6547,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z6706,(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4460,Z7586,(R u15 Z763 15)⟩,⟨(R u102 Z1906 102),(R Z5251 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2634 113),Z6079,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3579,Z6872,(R u86 Z281 86)⟩,⟨(R u86 Z1112 86),Z4740,Z7709,(R u86 Z1112 86)⟩,⟨Z2083,(R (R Z5613 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2849 127),Z6268,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z477,Z3761,Z7029,Z477⟩,⟨Z1344,Z4920,Z7848,Z1344⟩,⟨Z2203,(R (R Z5776 u36 36) u100 100),Z2203,Z2203⟩,⟨(R u63 Z3025 63),Z6464,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z617,Z4032,Z7151,Z617⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5062 u84 84),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5959,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3188,Z6572,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z6735,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4557 u36 36) u100 100),Z7617,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R (R Z5275 u36 36) u84 84) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R (R Z2695 u84 84) u114 114),Z6108,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩⟩,⟨⟨(R u79 Z334 79),Z3635,Z6899,(R u79 Z334 79)⟩,⟨Z1181,(R Z4777 u84 84),Z7733,Z1181⟩,⟨Z2119,Z5662,Z2119,Z2119⟩,⟨Z2891,Z6310,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z513 15),Z3810,Z7074,(R u15 Z513 15)⟩,⟨Z1400,Z4980,Z1400,Z1400⟩,⟨Z2243,Z5824,Z2243,Z2243⟩,⟨Z3082,Z6495,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),Z4108,Z7295,(R u79 Z660 79)⟩,⟨(R u24 Z1617 24),Z5125,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5991,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z6604,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3452,Z6808,(R Z167 u36 36)⟩,⟨Z962,Z4636,Z7647,Z962⟩,⟨Z2001,(R (R Z5454 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z6135,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3684,Z6974,(R u24 Z372 24)⟩,⟨(R Z1256 u26 26),Z4852,Z7760,(R Z1256 u26 26)⟩,⟨Z2150,(R (R Z5714 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u49 Z2930 49),Z6344,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z565,Z3859,Z7111,Z565⟩,⟨(R u90 Z1433 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2271,Z5849,Z2271,Z2271⟩,⟨Z3109,Z6526,Z3109,Z3109⟩⟩,⟨⟨(R u110 Z715 110),Z4184,Z7356,(R u110 Z715 110)⟩,⟨Z1712,(R (R Z5151 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2516 49),Z6020,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),Z6635,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3274 63),Z6679,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4352,Z7452,(R u79 Z750 79)⟩,⟨(R Z1815 u100 100),(R Z5220 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2596 49),Z6063,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3545,Z6838,(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z4708,Z7689,(R Z1048 u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5507,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),Z6244,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3726,Z7000,(R u65 Z440 65)⟩,⟨(R u90 Z1326 90),Z4897,Z7822,(R u90 Z1326 90)⟩,⟨Z2178,(R (R Z5764 u36 36) u100 100),Z2178,Z2178⟩,⟨(R Z2990 u26 26),Z6441,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z604,Z3914,Z7135,Z604⟩,⟨Z1503,Z5045,Z1503,Z1503⟩,⟨Z2321,Z5915,Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z6557,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,Z6711,(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R (R Z4476 u36 36) u100 100),Z7590,(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z5258 u36 36) u84 84) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2647,Z6084,Z2647,Z2647⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3593,Z6877,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4748,Z7715,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2095,Z5632,Z2095,Z2095⟩,⟨Z2859,Z6283,Z2859,Z2859⟩⟩,⟨⟨(R Z483 u26 26),Z3765,Z7036,(R Z483 u26 26)⟩,⟨Z1364,(R Z4926 u84 84),Z1364,Z1364⟩,⟨Z2217,(R (R Z5781 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u127 Z3049 127),Z6472,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4052,Z7156,(R u15 Z622 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5070 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5968,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R Z3198 u46 46),Z6580,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3380,Z6740,(R u65 Z127 65)⟩,⟨Z922,(R (R Z4568 u36 36) u100 100),Z7625,Z922⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5297 u84 84),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2700,Z6120,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3642,Z6927,(R u79 Z343 79)⟩,⟨(R u24 Z1190 24),(R Z4783 u84 84),Z7741,(R u24 Z1190 24)⟩,⟨Z2130,(R (R Z5671 u36 36) u100 100),Z2130,Z2130⟩,⟨(R Z2907 u88 88),Z6319,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3816,Z7081,(R u15 Z524 15)⟩,⟨Z1404,Z4989,Z1404,Z1404⟩,⟨Z2249,Z5831,Z2249,Z2249⟩,⟨Z3088,Z6503,Z3088,Z3088⟩⟩,⟨⟨Z677,Z4119,Z7332,Z677⟩,⟨Z1655,Z5131,Z1655,Z1655⟩,⟨(R Z2477 u46 46),Z5996,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3235 63),Z6611,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z3460,Z6817,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R (R Z967 u81 81) u84 84),Z4648,Z7660,(R (R Z967 u81 81) u84 84)⟩,⟨Z2016,Z5462,Z2016,Z2016⟩,⟨Z2753,Z6143,Z2753,Z2753⟩⟩,⟨⟨(R Z400 u88 88),Z3691,Z6979,(R Z400 u88 88)⟩,⟨(R u90 Z1264 90),(R (R Z4860 u36 36) u100 100),Z7767,(R u90 Z1264 90)⟩,⟨(R Z2158 u46 46),Z5731,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u113 Z2946 113),Z6404,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z579,Z3864,Z7117,Z579⟩,⟨Z1447,(R (R Z5017 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2278,Z5856,Z2278,Z2278⟩,⟨Z3113,Z6532,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z727 15),(R Z4209 u84 84),Z7368,(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),(R (R Z5155 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2524 49),Z6026,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6644,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3294 127),Z6684,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4424,Z7487,(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2609 49),Z6068,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3553,Z6845,(R Z269 u38 38)⟩,⟨(R u86 Z1057 86),Z4720,Z7694,(R u86 Z1057 86)⟩,⟨Z2064,Z5602,Z2064,Z2064⟩,⟨(R u63 Z2824 63),Z6252,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3735,Z7017,(R u65 Z449 65)⟩,⟨(R u90 Z1330 90),(R Z4904 u84 84),Z7830,(R u90 Z1330 90)⟩,⟨Z2182,(R (R Z5768 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u90 Z2998 90),Z6450,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z608,Z3976,Z7139,Z608⟩,⟨(R (R Z1525 u22 22) u26 26),Z5050,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u110 Z2329 110),Z5934,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3163 127),Z6562,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,Z6719,(R u1 Z90 1)⟩,⟨(R u79 Z787 79),Z4496,Z7596,(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),(R Z5265 u84 84),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2668 u36 36),Z6094,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u15 Z308 15),Z3604,Z6888,(R u15 Z308 15)⟩,⟨(R u24 Z1133 24),Z4756,Z7721,(R u24 Z1133 24)⟩,⟨Z2105,Z5648,Z2105,Z2105⟩,⟨Z2870,Z6288,Z2870,Z2870⟩⟩,⟨⟨(R u90 Z488 90),Z3773,Z7061,(R u90 Z488 90)⟩,⟨Z1382,(R Z4934 u84 84),Z1382,Z1382⟩,⟨Z2229,(R (R Z5785 u36 36) u100 100),Z2229,Z2229⟩,⟨(R u127 Z3057 127),Z6482,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4076,Z7161,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5091,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2401,Z5980,Z2401,Z2401⟩,⟨(R Z3203 u46 46),Z6592,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z6767,Z139⟩,⟨Z935,(R (R Z4577 u36 36) u100 100),Z7632,Z935⟩,⟨Z1977,(R Z5308 u84 84),Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6125,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z354,Z3651,Z6965,Z354⟩,⟨(R u24 Z1200 24),Z4811,Z7748,(R u24 Z1200 24)⟩,⟨Z2135,Z5700,Z2135,Z2135⟩,⟨(R Z2911 u88 88),Z6326,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u79 Z544 79),Z3830,Z7099,(R u79 Z544 79)⟩,⟨Z1414,Z5001,Z1414,Z1414⟩,⟨Z2258,Z5839,Z2258,Z2258⟩,⟨Z3094,Z6510,Z3094,Z3094⟩⟩,⟨⟨Z688,Z4144,Z7338,Z688⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5138 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u110 Z2493 110),Z6003,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3242 63),Z6622,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3465,Z6822,(R u1 Z195 1)⟩,⟨(R u24 Z977 24),Z4661,Z7668,(R u24 Z977 24)⟩,⟨Z2027,(R (R Z5467 u36 36) u100 100),Z2027,Z2027⟩,⟨(R (R Z2778 u22 22) u38 38),Z6150,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z404 u88 88),Z3697,Z6984,(R Z404 u88 88)⟩,⟨Z1277,(R (R Z4864 u36 36) u100 100),Z7781,Z1277⟩,⟨Z2166,Z5738,Z2166,Z2166⟩,⟨(R u113 Z2955 113),Z6412,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z586,Z3874,Z7121,Z586⟩,⟨Z1469,Z5029,Z1469,Z1469⟩,⟨(R Z2289 u100 100),Z5863,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3117,Z6538,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4216 u36 36) u84 84) u100 100),Z7387,(R u15 Z734 15)⟩,⟨Z1783,Z5178,Z1783,Z1783⟩,⟨(R u113 Z2534 113),Z6031,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),Z6649,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3298 127),Z6688,(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4444,Z7578,(R u15 Z759 15)⟩,⟨Z1897,(R Z5245 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6074,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3561,Z6864,(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z4732,Z7703,(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 Z2071 102),Z5606,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u127 Z2840 127),Z6260,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z459,Z3756,Z7024,Z459⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z4911 u36 36) u100 100),Z7841,(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2192,(R (R Z5772 u36 36) u100 100),Z2192,Z2192⟩,⟨(R u90 Z3010 90),Z6456,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z613,(R (R Z4012 u36 36) u100 100),Z7146,Z613⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5056,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5954,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3175,Z6567,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3355,Z6726,(R u1 Z101 1)⟩,⟨(R u79 Z791 79),(R (R Z4513 u36 36) u100 100),Z7611,(R u79 Z791 79)⟩,⟨(R u102 Z1960 102),(R (R (R Z5270 u36 36) u84 84) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2672 u36 36),Z6099,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3619,Z6894,(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),(R Z4769 u84 84),Z7726,(R Z1176 u88 88)⟩,⟨Z2110,Z5656,Z2110,Z2110⟩,⟨(R u24 Z2878 24),Z6300,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z501 90),Z3795,Z7067,(R u90 Z501 90)⟩,⟨Z1392,(R (R Z4956 u36 36) u100 100),Z1392,Z1392⟩,⟨Z2238,Z5818,Z2238,Z2238⟩,⟨Z3068,Z6490,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),Z4092,Z7166,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5101,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5986,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3217 110),Z6597,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨Z162,Z3434,Z6776,Z162⟩,⟨Z940,(R (R Z4588 u36 36) u100 100),Z7640,Z940⟩,⟨Z1984,Z5431,Z1984,Z1984⟩,⟨(R u113 Z2731 113),Z6129,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3666,Z6970,(R u24 Z365 24)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z4838,Z7754,(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2140,(R (R Z5710 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z6338,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3848,Z7104,(R u79 Z555 79)⟩,⟨(R u90 Z1424 90),Z5008,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2265,Z5844,Z2265,Z2265⟩,⟨Z3105,Z6516,Z3105,Z3105⟩⟩,⟨⟨Z702,Z4168,Z7348,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5145,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2511 49),Z6011,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3250 127),Z6627,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3501,Z6828,(R u1 Z206 1)⟩,⟨(R u24 Z987 24),Z4680,Z7673,(R u24 Z987 24)⟩,⟨Z2038,(R (R Z5472 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u86 Z2788 86),Z6160,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z411 1),Z3704,Z6990,(R u1 Z411 1)⟩,⟨(R u90 Z1318 90),Z4880,Z7796,(R u90 Z1318 90)⟩,⟨Z2170,Z5748,Z2170,Z2170⟩,⟨Z2965,Z6423,Z2965,Z2965⟩⟩,⟨⟨Z590,Z3879,Z7126,Z590⟩,⟨Z1491,Z5036,Z1491,Z1491⟩,⟨(R Z2293 u100 100),Z5870,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3121,Z6542,Z3121,Z3121⟩⟩,⟨⟨(R u79 Z742 79),(R Z4240 u84 84),Z7397,(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5191,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),Z6042,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z6656,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3271 63),Z6669,(R u1 Z6 1)⟩,⟨(R u79 Z747 79),Z4340,Z7446,(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5212 u36 36) u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2549 49),Z6059,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3522,Z6834,(R u65 Z232 65)⟩,⟨Z1037,Z4696,Z7685,Z1037⟩,⟨(R (R Z2052 u36 36) u38 38),Z5502,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6234,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3719,Z6995,(R u1 Z426 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z4892,Z7816,(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u110 Z2175 110),(R (R Z5761 u36 36) u100 100),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z2987 u26 26),Z6437,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z600,Z3885,Z7131,Z600⟩,⟨Z1497,Z5041,Z1497,Z1497⟩,⟨(R Z2317 u46 46),Z5891,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3136 63),Z6548,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,Z6707,(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4464,Z7587,(R u15 Z764 15)⟩,⟨Z1911,(R Z5255 u84 84),Z1911,Z1911⟩,⟨(R u113 Z2635 113),Z6080,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3585,Z6873,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R (R Z4741 u36 36) u100 100),Z7711,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2084,(R (R Z5614 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6272,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3762,Z7030,(R Z480 u26 26)⟩,⟨Z1345,(R Z4922 u84 84),Z7852,Z1345⟩,⟨Z2204,(R (R Z5777 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u63 Z3036 63),Z6467,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z618,Z4040,Z7152,Z618⟩,⟨(R u90 Z1538 90),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z5960,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨Z3190,Z6574,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,Z6736,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4560 u36 36) u100 100),Z7620,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R (R Z5276 u36 36) u84 84) u100 100),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6110,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z3637,Z6900,(R u79 Z335 79)⟩,⟨(R u24 Z1187 24),(R Z4780 u84 84),Z7736,(R u24 Z1187 24)⟩,⟨Z2121,(R (R Z5667 u36 36) u100 100),Z2121,Z2121⟩,⟨Z2897,Z6312,Z2897,Z2897⟩⟩,⟨⟨(R u15 Z517 15),Z3811,Z7075,(R u15 Z517 15)⟩,⟨Z1401,(R (R Z4981 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2245,Z5826,Z2245,Z2245⟩,⟨Z3085,Z6496,Z3085,Z3085⟩⟩,⟨⟨Z669,Z4112,Z7322,Z669⟩,⟨Z1629,Z5126,Z1629,Z1629⟩,⟨Z2454,Z5992,Z2454,Z2454⟩,⟨(R u63 Z3232 63),Z6607,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z172,Z3454,Z6811,Z172⟩,⟨(R (R Z964 u81 81) u84 84),Z4637,Z7651,(R (R Z964 u81 81) u84 84)⟩,⟨Z2002,Z5457,Z2002,Z2002⟩,⟨(R u113 Z2744 113),Z6136,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z386,Z3686,Z6975,Z386⟩,⟨(R Z1259 u26 26),Z4855,Z7761,(R Z1259 u26 26)⟩,⟨Z2151,(R (R Z5715 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u49 Z2932 49),Z6346,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z567,Z3860,Z7112,Z567⟩,⟨(R u90 Z1436 90),(R (R Z5014 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2272,Z5850,Z2272,Z2272⟩,⟨Z3110,Z6527,Z3110,Z3110⟩⟩,⟨⟨(R u110 Z716 110),(R Z4196 u84 84),Z7357,(R u110 Z716 110)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5152 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2518 49),Z6022,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6636,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3291 127),Z6680,(R u1 Z10 1)⟩,⟨(R u79 Z751 79),Z4356,Z7469,(R u79 Z751 79)⟩,⟨Z1817,(R Z5221 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2597 49),Z6064,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3546,Z6839,Z244⟩,⟨(R u86 Z1051 86),Z4709,Z7690,(R u86 Z1051 86)⟩,⟨(R u102 Z2058 102),Z5587,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u63 Z2820 63),Z6246,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3727,Z7008,(R u65 Z441 65)⟩,⟨(R u90 Z1327 90),Z4899,Z7824,(R u90 Z1327 90)⟩,⟨(R u110 Z2179 110),(R (R Z5765 u36 36) u100 100),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R Z2991 u26 26),Z6444,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z605,Z3946,Z7136,Z605⟩,⟨Z1504,Z5046,Z1504,Z1504⟩,⟨(R u110 Z2326 110),Z5918,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3153 127),Z6558,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3324,Z6712,(R u1 Z44 1)⟩,⟨(R u15 Z768 15),Z4484,Z7592,(R u15 Z768 15)⟩,⟨(R u102 Z1953 102),(R Z5260 u84 84),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2652,Z6090,Z2652,Z2652⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3595,Z6881,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1129,Z4749,Z7716,Z1129⟩,⟨Z2096,Z5638,Z2096,Z2096⟩,⟨Z2860,Z6284,Z2860,Z2860⟩⟩,⟨⟨(R Z484 u26 26),Z3767,Z7055,(R Z484 u26 26)⟩,⟨Z1366,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1366,Z1366⟩,⟨Z2218,(R (R Z5782 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u127 Z3050 127),Z6473,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4056 u84 84),Z7157,(R u15 Z631 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5071 u84 84),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5970,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R Z3200 u46 46),Z6582,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,Z6745,(R u65 Z128 65)⟩,⟨Z925,(R (R Z4571 u36 36) u100 100),Z7626,Z925⟩,⟨(R u102 Z1969 102),(R Z5299 u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u49 Z2701 49),Z6122,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3644,Z6960,(R u79 Z344 79)⟩,⟨(R u24 Z1191 24),Z4802,Z7745,(R u24 Z1191 24)⟩,⟨Z2131,Z5692,Z2131,Z2131⟩,⟨(R Z2908 u88 88),Z6320,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3817,Z7096,(R u15 Z531 15)⟩,⟨Z1411,Z4990,Z1411,Z1411⟩,⟨Z2252,Z5833,Z2252,Z2252⟩,⟨Z3089,Z6504,Z3089,Z3089⟩⟩,⟨⟨Z682,Z4120,Z7333,Z682⟩,⟨(R Z1656 u88 88),Z5134,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2478 u46 46),Z5998,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3238 63),Z6612,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z3462,Z6818,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R Z969 u81 81),Z4652,Z7662,(R Z969 u81 81)⟩,⟨Z2022,Z5463,Z2022,Z2022⟩,⟨(R Z2774 u38 38),Z6144,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z401,Z3692,Z6980,Z401⟩,⟨(R u90 Z1265 90),(R (R Z4861 u36 36) u100 100),Z7768,(R u90 Z1265 90)⟩,⟨(R u110 Z2163 110),Z5732,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u113 Z2947 113),Z6408,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z580,Z3866,Z7118,Z580⟩,⟨Z1452,(R (R Z5018 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2281,Z5857,Z2281,Z2281⟩,⟨Z3114,Z6534,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z730 15),(R Z4211 u84 84),Z7372,(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R (R Z5156 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2530 113),Z6027,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6646,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3295 127),Z6685,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4428,Z7488,(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R Z5241 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2610 49),Z6070,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3557,Z6846,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1058 86),Z4721,Z7695,(R u86 Z1058 86)⟩,⟨Z2065,Z5603,Z2065,Z2065⟩,⟨(R u63 Z2826 63),Z6254,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3737,Z7019,(R u65 Z450 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z4908,Z7831,(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2186,(R (R Z5769 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u90 Z3001 90),Z6452,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z609,Z3992,Z7143,Z609⟩,⟨(R (R Z1526 u22 22) u26 26),Z5052,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u110 Z2330 110),Z5935,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3164 127),Z6563,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3351,Z6720,(R u1 Z91 1)⟩,⟨(R u79 Z788 79),Z4500,Z7603,(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z5266 u84 84),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2669,Z6095,Z2669,Z2669⟩⟩,⟨⟨(R u15 Z309 15),Z3613,Z6890,(R u15 Z309 15)⟩,⟨Z1148,Z4757,Z7722,Z1148⟩,⟨Z2107,Z5652,Z2107,Z2107⟩,⟨Z2871,Z6290,Z2871,Z2871⟩⟩,⟨⟨Z489,Z3774,Z7062,Z489⟩,⟨Z1388,(R Z4935 u84 84),Z1388,Z1388⟩,⟨Z2230,(R (R Z5786 u36 36) u100 100),Z2230,Z2230⟩,⟨(R u127 Z3061 127),Z6484,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4080,Z7162,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5092 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5982,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3209 110),Z6594,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z6768,Z141⟩,⟨Z936,(R (R Z4579 u36 36) u100 100),Z7633,Z936⟩,⟨Z1978,(R Z5310 u84 84),Z1978,Z1978⟩,⟨(R u49 Z2717 49),Z6126,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3661,Z6966,(R u24 Z356 24)⟩,⟨(R u24 Z1201 24),Z4812,Z7751,(R u24 Z1201 24)⟩,⟨Z2136,Z5704,Z2136,Z2136⟩,⟨Z2912,Z6328,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z545 79),Z3842,Z7100,(R u79 Z545 79)⟩,⟨(R Z1415 u26 26),(R (R Z5002 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2261,Z5840,Z2261,Z2261⟩,⟨Z3096,Z6511,Z3096,Z3096⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4152 u36 36) u100 100),Z7340,(R Z693 u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2505,Z6007,Z2505,Z2505⟩,⟨(R u63 Z3247 63),Z6623,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3467,Z6824,(R u1 Z199 1)⟩,⟨Z978,Z4664,Z7670,Z978⟩,⟨Z2028,(R (R Z5469 u36 36) u100 100),Z2028,Z2028⟩,⟨(R (R Z2779 u22 22) u38 38),Z6152,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z405 u88 88),Z3699,Z6985,(R Z405 u88 88)⟩,⟨(R Z1287 u81 81),(R (R Z4865 u36 36) u100 100),Z7782,(R Z1287 u81 81)⟩,⟨(R u110 Z2167 110),Z5739,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2956 113),Z6416,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z587,Z3875,Z7122,Z587⟩,⟨Z1470,Z5031,Z1470,Z1470⟩,⟨(R Z2290 u100 100),Z5864,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3118,Z6539,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z735 15),(R Z4224 u84 84),Z7389,(R u15 Z735 15)⟩,⟨Z1784,Z5179,Z1784,Z1784⟩,⟨(R u113 Z2535 113),Z6032,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),Z6651,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3299 127),Z6702,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4448,Z7582,(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),(R Z5246 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2624 113),Z6075,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z275,Z3572,Z6866,Z275⟩,⟨(R u86 (R u82 Z1109 82) 86),Z4733,Z7704,(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u102 Z2072 102),Z5607,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2841 127),Z6263,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z460,Z3758,Z7025,Z460⟩,⟨(R u90 Z1337 90),Z4914,Z7842,(R u90 Z1337 90)⟩,⟨Z2193,(R (R Z5773 u36 36) u100 100),Z2193,Z2193⟩,⟨(R Z3012 u114 114),Z6459,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨Z614,Z4020,Z7147,Z614⟩,⟨(R u90 Z1532 90),(R Z5058 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z5955,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3177,Z6568,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3357,Z6728,(R u1 Z103 1)⟩,⟨(R u79 Z792 79),(R (R Z4515 u36 36) u100 100),Z7613,(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R (R Z5271 u36 36) u84 84) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2673 u36 36),Z6100,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u15 Z320 15),Z3620,Z6895,(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R Z4772 u84 84),Z7730,(R Z1177 u88 88)⟩,⟨Z2112,Z5659,Z2112,Z2112⟩,⟨Z2880,Z6304,Z2880,Z2880⟩⟩,⟨⟨(R u90 Z504 90),Z3797,Z7069,(R u90 Z504 90)⟩,⟨Z1393,Z4959,Z1393,Z1393⟩,⟨Z2240,Z5819,Z2240,Z2240⟩,⟨Z3071,Z6491,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4096,Z7170,(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5115,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5987,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3220 110),Z6599,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3437,Z6781,(R Z163 u36 36)⟩,⟨Z941,Z4624,Z7641,Z941⟩,⟨Z1989,Z5443,Z1989,Z1989⟩,⟨(R u113 Z2733 113),Z6130,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z366,Z3668,Z6971,Z366⟩,⟨(R u24 (R Z1206 u22 22) 24),(R (R Z4839 u36 36) u100 100),Z7756,(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2144,(R (R Z5711 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u49 Z2921 49),Z6340,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3849,Z7105,(R u79 Z556 79)⟩,⟨Z1427,Z5009,Z1427,Z1427⟩,⟨(R Z2266 u36 36),Z5845,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3106,Z6522,Z3106,Z3106⟩⟩,⟨⟨(R u110 Z704 110),Z4172,Z7350,(R u110 Z704 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5146,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2513 49),Z6012,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3251 127),Z6628,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3505,Z6829,(R u1 Z207 1)⟩,⟨(R u24 Z988 24),Z4681,Z7677,(R u24 Z988 24)⟩,⟨Z2039,Z5490,Z2039,Z2039⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6163,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u1 Z414 1),Z3706,Z6991,(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z4885,Z7802,(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2171,Z5749,Z2171,Z2171⟩,⟨Z2966,Z6424,Z2966,Z2966⟩⟩,⟨⟨Z591,Z3880,Z7127,Z591⟩,⟨Z1493,Z5037,Z1493,Z1493⟩,⟨(R Z2294 u100 100),Z5872,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3122,Z6543,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z743 79),(R Z4244 u84 84),Z7413,(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z5192,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),Z6052,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z6663,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38902 ok38902)
