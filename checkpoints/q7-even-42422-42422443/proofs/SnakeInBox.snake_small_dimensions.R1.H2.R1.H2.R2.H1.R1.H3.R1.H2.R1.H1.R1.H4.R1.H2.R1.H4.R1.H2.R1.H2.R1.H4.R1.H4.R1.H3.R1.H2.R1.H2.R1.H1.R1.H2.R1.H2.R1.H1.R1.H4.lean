import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s31834 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13086457880) (lf 101160438923312) (lf 90117)) (node (lf 8633913991695816810658) (lf 774711497837576220) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434513) (lf 118760074371160) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445950812216) (lf 882782497342357516) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 13624270987) (lf 1335386) (lf 8560172056890246201400) (lf 13624270987)) (node (lf 91880723694654925561987088) (lf 100066832859176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2105505) (lf 107764957872164) (lf 2105505) (lf 2105505)) (node (lf 8658034801) (lf 1062930883168043028) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046451145187332) (lf 92368640737296) (lf 8707836088069808390212) (lf 10182981046451145187332)) (node (lf 138001394393259) (lf 1080958476085788716) (lf 138001394393259) (lf 138001394393259)) (node (lf 132506789404841) (lf 134148203995184) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244337) (lf 891806189405683748) (lf 3244337) (lf 3244337))) (node (node (lf 4362346525) (lf 864783491727163416) (lf 4362346525) (lf 4362346525)) (node (lf 6912860231) (lf 1015892) (lf 6912860231) (lf 6912860231)) (node (lf 111225344864161882050265136) (lf 1098989367538212938) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3539291) (lf 891803990382477350) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 117660831105048) (lf 972885277557686320) (lf 1597575)) (node (lf 26941055082509) (lf 819750793317302300) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972369477) (lf 891789698409218060) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956185273) (lf 7453331359479384997900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940485) (lf 107215269298240) (lf 8707809059874974351416) (lf 9731940485)) (node (lf 1089973376418857106) (lf 9150449844055423057960) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892515) (lf 134153237332004) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 7453331363877431509012) (lf 3178765) (lf 3178765))) (node (node (lf 963870385950048390) (lf 6715398548333900709904) (lf 9003074066341757288518) (lf 963870385950048390)) (node (lf 68723839311901) (lf 136351119769646) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255266891) (lf 101161445752888) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 129749620228132) (lf 3440961) (lf 3440961))) (node (node (lf 88255274378863047984037892) (lf 94566321848344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094343) (lf 8855301946572114755638) (lf 7047094343) (lf 7047094343)) (node (lf 8255332403) (lf 1044953867785855064) (lf 8255332403) (lf 8255332403)) (node (lf 3375473) (lf 8560181054193896308774) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 13087244316) (lf 129749620490288) (lf 10000375941)) (node (lf 129754989961356) (lf 963870381587218460) (lf 129754989961356) (lf 129754989961356)) (node (lf 103367511432038939215052822) (lf 105013292859412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 972854491232206860) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706439) (lf 136352529055828) (lf 8560181066288524214332) (lf 13892706439)) (node (lf 1515577) (lf 783720901484331052) (lf 1515577) (lf 1515577)) (node (lf 7852564517) (lf 1098969576328912934) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 8560181044298291658772) (lf 3490073) (lf 3490073))) (node (node (lf 102264984453258) (lf 819734302656217104) (lf 9003056058540317540434) (lf 102264984453258)) (node (lf 1564855) (lf 95665833803822) (lf 1564855) (lf 1564855)) (node (lf 13429734148749317144620) (lf 909834883244310596) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457353) (lf 103359462211620) (lf 3457353) (lf 3457353))) (node (node (lf 6715398561535624495238) (lf 16643981336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328519691862294538) (lf 963875879145603136) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 68727597867093) (lf 7748299120674179547148) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473785) (lf 7305739408983605051434) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9664774276) (lf 11678277678) (lf 1044932977064804402) (lf 9664774276)) (node (lf 35737416622121) (lf 7084324435803647606824) (lf 35737416622121) (lf 35737416622121)) (node (lf 5973401625) (lf 972882532805312532) (lf 5973401625) (lf 5973401625)) (node (lf 974943) (lf 6936723450620822208532) (lf 974943) (lf 974943))) (node (node (lf 5570453523) (lf 927820693310210064) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 136901614297257) (lf 819749698503360556) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577798375) (lf 105015977410608) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 8707836061681529323540) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 79173159436304) (lf 188431) (lf 188431)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 16175194319) (lf 945864779774967878) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 972888576092618788) (lf 3227987) (lf 3227987))) (node (node (lf 12416524455) (lf 105561438289944) (lf 12416524455) (lf 12416524455)) (node (lf 44535523139655) (lf 1117005965339344974) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130775) (lf 6936723446222775697420) (lf 16712130775) (lf 16712130775)) (node (lf 3506559) (lf 8707746001783609655338) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 90119) (lf 107213926793240) (lf 1062950674377408560) (lf 90119)) (node (lf 1417261) (lf 92367298560028) (lf 1417261) (lf 1417261)) (node (lf 50033618231379) (lf 666609717040283660) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554777) (lf 1044912086343614476) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7969885253729721565240) (lf 7453250302387237781643)) (node (lf 1466419) (lf 131952670539816) (lf 1466419) (lf 1466419)) (node (lf 942181) (lf 111063492804644) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 8707664924895688933396) (lf 2105593) (lf 2105593))) (node (node (lf 10000416900) (lf 9150341744470226436112) (lf 7748542346939895201862) (lf 10000416900)) (node (lf 9224227824150620029082) (lf 963864886579478572) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835899561) (lf 97862910869554) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359031) (lf 1062942977795899428) (lf 3359031) (lf 3359031))) (node (node (lf 12953329809) (lf 1116985074618007576) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 16643981402) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192107241) (lf 127556167467088) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309923) (lf 9002812839971183280166) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597587) (lf 13087244312) (lf 108857020432432) (lf 1597587)) (node (lf 59926672416781) (lf 1080959575597105180) (lf 59926672416781) (lf 59926672416781)) (node (lf 46734814781461) (lf 105012756348940) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445854497302812360888) (lf 8560136003903971360780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1171471) (lf 1080971125838446656) (lf 9002983986652628320312) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1080956277062582312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990851) (lf 860288695038050342) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 9002857866071852417044) (lf 3375377) (lf 3375377))) (node (node (lf 10330428900450345598996) (lf 9150368766067990708240) (lf 1098989367538090058) (lf 10330428900450345598996)) (node (lf 105565801365676) (lf 8855256906177794457646) (lf 105565801365676) (lf 105565801365676)) (node (lf 15906726091) (lf 1098979471933562936) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 1098976173398310948) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 95663149137944) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047159877) (lf 8855401025763917086774) (lf 7047159877) (lf 7047159877)) (node (lf 16443662547) (lf 1098997064119607384) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 9002956955159259398182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171591) (lf 864783498371137576) (lf 1044953867785797680) (lf 1171591)) (node (lf 91277957943849737030778894) (lf 102262903357468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804250415303) (lf 860280997248581652) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 9002956940865608237068) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 26939175854093) (lf 117660831416406) (lf 1044938474622943292) (lf 26939175854093)) (node (lf 31339772715033) (lf 113261241024556) (lf 31339772715033) (lf 31339772715033)) (node (lf 15638241477) (lf 882810541734133802) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 7748542319452104507412) (lf 3440925) (lf 3440925))) (node (node (lf 10477894764999764770828) (lf 7600923328666862616592) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 35737953509409) (lf 1080959576402952238) (lf 35737953509409) (lf 35737953509409)) (node (lf 16175177957) (lf 945863680263340100) (lf 16175177957) (lf 16175177957)) (node (lf 3260747) (lf 1098981670956531748) (lf 3260747) (lf 3260747))) (node (node (lf 8486322024707295297670) (lf 100061195714584) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 105561438453824) (lf 1663173) (lf 1663173)) (node (lf 136355885498596) (lf 747674506507878412) (lf 136355885498596) (lf 136355885498596)) (node (lf 3219847) (lf 8707691958588081111082) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11275468932) (lf 927848737299611694) (lf 9002983983354093436978) (lf 11275468932)) (node (lf 62126769446959) (lf 774711500924616744) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426865689) (lf 1098959680724000788) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105583) (lf 9002758786880050085908) (lf 2105583) (lf 2105583))) (node (node (lf 14161191059) (lf 1116971880478343184) (lf 8560199085085080240196) (lf 14161191059)) (node (lf 136352328261814) (lf 864785692092792876) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 108858027065392) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 9003074038853966594068) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 229400) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 117660629778496) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 1062958376529264710) (lf 16040911055) (lf 16040911055)) (node (lf 3490133) (lf 127550328799268) (lf 3490133) (lf 3490133))) (node (node (lf 127555698237606) (lf 1080977167783411736) (lf 127555698237606) (lf 127555698237606)) (node (lf 100949364644900102929432590) (lf 131948912263252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577781975) (lf 765688905688498188) (lf 16577781975) (lf 16577781975)) (node (lf 107212047581200) (lf 1044928579018293290) (lf 107212047581200) (lf 107212047581200))))) (node (node (node (node (lf 1106053) (lf 1597464) (lf 103359462211632) (lf 1106053)) (node (lf 59926672416811) (lf 864785690750451740) (lf 59926672416811) (lf 59926672416811)) (node (lf 102158438002440724053245970) (lf 860280996711710732) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775325369) (lf 9002812825677532119052) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9887652990688889487364) (lf 864791194952532022) (lf 7969903268128231079992) (lf 9887652990688889487364)) (node (lf 11289920815357025861650) (lf 7600878305864728363048) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892581) (lf 115461539381284) (lf 1892581) (lf 1892581)) (node (lf 2105537) (lf 7305739396888977145876) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 6715389541134645952528) (lf 1062958370958999622) (lf 3691192343)) (node (lf 35738222026797) (lf 1080958476891324460) (lf 35738222026797) (lf 35738222026797)) (node (lf 1080992019110461608) (lf 1062954527366152242) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326265) (lf 103358119936036) (lf 3326265) (lf 3326265))) (node (node (lf 319523) (lf 819749693805658136) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 16644014200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507124990184) (lf 134148203995216) (lf 132507124990184) (lf 132507124990184)) (node (lf 3228009) (lf 7969822193439333613606) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483134469) (lf 107214061027356) (lf 1098987168514752560) (lf 2483134469)) (node (lf 59927477723149) (lf 12482723868) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610133) (lf 972882532268441612) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445854496202495295672) (lf 7748515293456293724172) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5301985295) (lf 113262784577614) (lf 7305793462074738245692) (lf 5301985295)) (node (lf 135802102669491) (lf 6715398563727063498796) (lf 135802102669491) (lf 135802102669491)) (node (lf 7315726437) (lf 105014501179430) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 7748515297854340235284) (lf 3522833) (lf 3522833))) (node (node (lf 10330573028833030774806) (lf 105562780467216) (lf 1098993765584617552) (lf 10330573028833030774806)) (node (lf 12886450348) (lf 864786791604420654) (lf 12886450348) (lf 12886450348)) (node (lf 16846250187) (lf 945860937725395004) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 101160438923300) (lf 3260741) (lf 3260741))) (node (node (lf 88859811084653856798556166) (lf 95665833492504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237858288402502) (lf 7600923351756606799930) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 16846315731) (lf 1099005860212703327) (lf 16846315731) (lf 16846315731)) (node (lf 3277173) (lf 882798990016774186) (lf 3277173) (lf 3277173)))) (node (node (node (lf 11208351879) (lf 13087637548) (lf 1099005860212703280) (lf 11208351879)) (node (lf 855780147877691534) (lf 105561438289948) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 972895731106496662) (lf 882810540257738772) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14020102025498824900668) (lf 81367081975828) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10035389090458612408334) (lf 131954482577520) (lf 8560262131081817030716) (lf 10035389090458612408334)) (node (lf 66524816023593) (lf 131952938975276) (lf 66524816023593) (lf 66524816023593)) (node (lf 1099008067021611204) (lf 945860936517435434) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3359007) (lf 972858889278717972) (lf 3359007) (lf 3359007))) (node (node (lf 10478020867438799912972) (lf 8855301925681393827856) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 96718788228421268019740704) (lf 113261912113206) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1080994218402152620) (lf 1062957277017636932) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3440975) (lf 1044942872669356068) (lf 3440975) (lf 3440975))) (node (node (lf 57727112241189) (lf 927843783054671896) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663117) (lf 963875881695756352) (lf 1663117) (lf 1663117)) (node (lf 16645005540) (lf 846753699786424332) (lf 16645005540) (lf 16645005540)) (node (lf 3441021) (lf 7969840210036866383914) (lf 3441021) (lf 3441021)))) (node (node (node (lf 5033271307) (lf 1116999921649516590) (lf 7969840217733447778360) (lf 5033271307)) (node (lf 62125695672361) (lf 95668786282536) (lf 62125695672361) (lf 62125695672361)) (node (lf 16644776150) (lf 105014769303588) (lf 16644776150) (lf 16644776150)) (node (lf 2056383) (lf 9002776801278559600660) (lf 2056383) (lf 2056383))) (node (node (lf 14161240211) (lf 783705503086903312) (lf 1044942872669454404) (lf 14161240211)) (node (lf 1531963) (lf 9150449846254446313516) (lf 1531963) (lf 1531963)) (node (lf 9076870068535266164902) (lf 6375997488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 882796790993436708) (lf 3195179) (lf 3195179))) (node (node (lf 1269903) (lf 5637373976) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 12885917760) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 111057050402890) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 1062968266563715108) (lf 3424599) (lf 3424599))) (node (node (lf 90068884532266470469812234) (lf 136347495596056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532684431) (lf 1080981565830021206) (lf 131405532684431) (lf 131405532684431)) (node (lf 2039929) (lf 7305676342096147333132) (lf 2039929) (lf 2039929)) (node (lf 13087408144) (lf 8707908131370195288106) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 1597573) (lf 107215269134360) (lf 1098981670956531760) (lf 1597573)) (node (lf 33538124898317) (lf 1080958476085461020) (lf 33538124898317) (lf 33538124898317)) (node (lf 133055269986498) (lf 860290892316508172) (lf 133055269986498) (lf 133055269986498)) (node (lf 136905641238745) (lf 8560117989505461846028) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 95117487743115) (lf 1080971125167358006) (lf 1044936275599687736) (lf 95117487743115)) (node (lf 133603213598867) (lf 864783493069537320) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876131) (lf 127556167467044) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 8560117993903508357140) (lf 3252619) (lf 3252619))) (node (node (lf 14429642899) (lf 8855211853688846254096) (lf 9002956972751445442630) (lf 14429642899)) (node (lf 68723570860077) (lf 105564793733166) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 891817741928415288) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 5369102372) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 963864884028997656) (lf 1400995) (lf 1400995)) (node (lf 5436399685) (lf 8855274924974350483510) (lf 5436399685) (lf 5436399685)) (node (lf 1990771) (lf 1062964973599031378) (lf 1990771) (lf 1990771)) (node (lf 3244397) (lf 7748515307749944885286) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 107215269134364) (lf 1062960569982206000) (lf 4630814725)) (node (lf 130304812884109) (lf 16107044892) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 1062954524816015372) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 7969885229540465754124) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 117660831105108) (lf 8707746011679214305340) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 783720898799976492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852630117) (lf 972868785353195558) (lf 7852630117) (lf 7852630117)) (node (lf 3375385) (lf 9002893894868871446548) (lf 3375385) (lf 3375385))) (node (node (lf 6107144219) (lf 131951059927056) (lf 1099005860212703312) (lf 6107144219)) (node (lf 516151) (lf 864786794288775214) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 1098983325056270396) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 1098979471933243428) (lf 3211591) (lf 3211591))) (node (node (lf 127005338443943) (lf 13825064984) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979607051) (lf 927847081992372288) (lf 58829979607051) (lf 58829979607051)) (node (lf 2007157) (lf 666609713886167052) (lf 2007157) (lf 2007157)) (node (lf 3375481) (lf 1044928579018031146) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13356032135) (lf 94568939421740) (lf 9002893911361545863218) (lf 13356032135)) (node (lf 26941189365801) (lf 131949717749788) (lf 26941189365801) (lf 26941189365801)) (node (lf 1777753) (lf 105013293219860) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 972858889278357524) (lf 1007735) (lf 1007735))) (node (node (lf 87970662170764) (lf 783705503086870544) (lf 891820483728162884) (lf 87970662170764)) (node (lf 11511308769138242404392) (lf 7600878308063751618604) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7449927719) (lf 1098983323848310826) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 7969939277134040809492) (lf 3490079) (lf 3490079))) (node (node (lf 778273) (lf 1080943082922999824) (lf 778273) (lf 778273)) (node (lf 1153027620231151800) (lf 12214829110) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927759) (lf 909835989198389318) (lf 7449927759) (lf 7449927759)) (node (lf 3260753) (lf 972886377069330468) (lf 3260753) (lf 3260753))) (node (node (lf 31339370061861) (lf 963875879145439256) (lf 31339370061861) (lf 31339370061861)) (node (lf 15906414733) (lf 1080969472007602240) (lf 15906414733) (lf 15906414733)) (node (lf 7986798679) (lf 972854491231846412) (lf 7986798679) (lf 7986798679)) (node (lf 3359103) (lf 7453367404769078444074) (lf 3359103) (lf 3359103)))) (node (node (node (lf 10403029131) (lf 13826023502) (lf 7305793459875714990136) (lf 10403029131)) (node (lf 35737416572945) (lf 783718699776720936) (lf 35737416572945) (lf 35737416572945)) (node (lf 778327) (lf 105015708942372) (lf 778327) (lf 778327)) (node (lf 1153058960071049406) (lf 81369229557780) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 46731190542357) (lf 79170877227024) (lf 8560235113882099269700) (lf 46731190542357)) (node (lf 103916399648939) (lf 9150512896649229615148) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584161833) (lf 127556167467056) (lf 7584161833) (lf 7584161833)) (node (lf 3457327) (lf 93461709930532) (lf 3457327) (lf 3457327))) (node (node (lf 1564815) (lf 774711497837576216) (lf 1564815) (lf 1564815)) (node (lf 15369543813) (lf 13825441870) (lf 15369543813) (lf 15369543813)) (node (lf 62129722499121) (lf 1044946177043005514) (lf 62129722499121) (lf 62129722499121)) (node (lf 3391835) (lf 1099008059235991588) (lf 3391835) (lf 3391835))) (node (node (lf 129205167038635) (lf 1117010363385823256) (lf 129205167038635) (lf 129205167038635)) (node (lf 130855776862350) (lf 131949717749850) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528305946681) (lf 8707628891700623392780) (lf 66528305946681) (lf 66528305946681)) (node (lf 963877532305375248) (lf 846777889042399280) (lf 963877532305375248) (lf 963877532305375248)))))) (node (node (node (node (node (lf 155653) (lf 92369915805720) (lf 945857082320945200) (lf 155653)) (node (lf 8633859947400709554314) (lf 11274616860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7583965201) (lf 127556167467103) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445145505848) (lf 891789696731316236) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11476885643) (lf 1597530) (lf 8707746009480191049784) (lf 11476885643)) (node (lf 91882494649641645491191848) (lf 105564391079976) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 17181638816) (lf 107758515421220) (lf 17181638816) (lf 17181638816)) (node (lf 8658034753) (lf 1098959680723877908) (lf 8658034753) (lf 8658034753))) (node (node (lf 10000416900) (lf 7084306408210998558736) (lf 9002983993249698086980) (lf 10000416900)) (node (lf 102816351084699) (lf 1116987273641623596) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904835915945) (lf 860288695843356722) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 93463857414180) (lf 3162419) (lf 3162419))) (node (node (lf 2214797329) (lf 927833887449874456) (lf 2214797329) (lf 2214797329)) (node (lf 5302181895) (lf 14362034262) (lf 5302181895) (lf 5302181895)) (node (lf 111225898279995991998988336) (lf 115455096930384) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3318163) (lf 91264834207782) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 131954482479128) (lf 1044942872669356080) (lf 1204363)) (node (lf 59926672416805) (lf 864786790262095900) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327403610195) (lf 909832137485139980) (lf 64327403610195) (lf 64327403610195)) (node (lf 141303956054201) (lf 846753701128798220) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11611021453) (lf 963877535526600768) (lf 9002956965054864048184) (lf 11611021453)) (node (lf 8929061901273685835922) (lf 864783495753891880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990891) (lf 134148203995172) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 846758099175309332) (lf 3244301) (lf 3244301))) (node (node (lf 31337759301653) (lf 7084333429808762830864) (lf 945866977925791818) (lf 31337759301653)) (node (lf 68723570745373) (lf 11677958190) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181262891) (lf 972882535221231672) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 134148203610148) (lf 3473729) (lf 3473729))) (node (node (lf 10773348921001831055364) (lf 11677319192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159879) (lf 9150449851752004452406) (lf 7047159879) (lf 7047159879)) (node (lf 7718199347) (lf 1062968272133914712) (lf 7718199347) (lf 7718199347)) (node (lf 3408241) (lf 972868784883367974) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221601413) (lf 774711505823563816) (lf 134148203872304) (lf 13221601413)) (node (lf 1433647) (lf 1080963973643681820) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 81370236092436) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889558125) (lf 1044912086343876620) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13892968591) (lf 13087244372) (lf 8707755018878469062716) (lf 13892968591)) (node (lf 35737953558569) (lf 100067101294636) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 105014769352746) (lf 6778560549) (lf 6778560549)) (node (lf 3522841) (lf 8707754996888236507156) (lf 3522841) (lf 3522841))) (node (node (lf 15944730714125) (lf 8855256889685120040976) (lf 9003074085033454960744) (lf 15944730714125)) (node (lf 1564847) (lf 1080959575597465646) (lf 1564847) (lf 1564847)) (node (lf 13429788191944845590572) (lf 107764957970500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162443) (lf 972880879511109668) (lf 3162443) (lf 3162443))) (node (node (lf 8486322024707362447522) (lf 1015832) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15772278987) (lf 105559156752448) (lf 15772278987) (lf 15772278987)) (node (lf 13724918087124272316500) (lf 8559955859918876213260) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3506553) (lf 828755795293700138) (lf 3506553) (lf 3506553)))) (node (node (node (lf 92368641507460) (lf 13087653934) (lf 1098976173398556722) (lf 92368641507460)) (node (lf 26941189333009) (lf 7600833269868454576168) (lf 26941189333009) (lf 26941189333009)) (node (lf 66526426882073) (lf 972858889748545556) (lf 66526426882073) (lf 66526426882073)) (node (lf 115457138689183988937637950) (lf 7231871355800711905300) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10134659219) (lf 79170474541072) (lf 9002902928456405270596) (lf 10134659219)) (node (lf 136902151184553) (lf 7084387488397454164012) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638257863) (lf 107764957872176) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 9002983966861419020308) (lf 3260709) (lf 3260709))) (node (node (lf 778263) (lf 9150666003643397701648) (lf 778263) (lf 778263)) (node (lf 565315) (lf 12483264570) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 972886377539240006) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 1062960569982205988) (lf 3277139) (lf 3277139))) (node (node (lf 128105521160359) (lf 113255335444504) (lf 128105521160359) (lf 128105521160359)) (node (lf 61028197556295) (lf 113258019897422) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130743) (lf 747674509326467084) (lf 16712130743) (lf 16712130743)) (node (lf 3539327) (lf 891806190077001770) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 95668450738200) (lf 1098979471933243440) (lf 155659)) (node (lf 26941055131685) (lf 783720896249823260) (lf 26941055131685) (lf 26941055131685)) (node (lf 63227757764691) (lf 105012755988492) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905775554745) (lf 1062926485121531916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1155085) (lf 16107724912) (lf 8560181064089500958776) (lf 1155085)) (node (lf 63225878470707) (lf 136350717116456) (lf 63225878470707) (lf 63225878470707)) (node (lf 876647) (lf 111057050353700) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 9002812830075578630164) (lf 17249018049) (lf 17249018049))) (node (node (lf 10000416900) (lf 756683910557270032) (lf 945864778902536262) (lf 10000416900)) (node (lf 9224227824150619963546) (lf 1116987273641672748) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803241) (lf 945860937054306354) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 1098971775351734308) (lf 3424567) (lf 3424567))) (node (node (lf 1319057) (lf 92367298560024) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 1015898) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419347177) (lf 127550328922192) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342691) (lf 7231952430489609371686) (lf 3342691) (lf 3342691)))) (node (node (node (lf 7158066364012550996100) (lf 107213658325020) (lf 972886377069330480) (lf 7158066364012550996100)) (node (lf 33538124849165) (lf 1116988373152940060) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135158293) (lf 76972189941772) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445854497302812229816) (lf 8707709956493916209164) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3154255887) (lf 1116998271643877440) (lf 8707908139066776682552) (lf 3154255887)) (node (lf 93696104730989123407757334) (lf 9150666016837537234984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990819) (lf 882810541465698342) (lf 1990819) (lf 1990819)) (node (lf 3440913) (lf 7305793440084505690132) (lf 3440913) (lf 3440913))) (node (node (lf 10330573015638421454868) (lf 783705508321542160) (lf 7969939306820854759498) (lf 10330573015638421454868)) (node (lf 12886450362) (lf 9150404811357684154414) (lf 12886450362) (lf 12886450362)) (node (lf 15906726059) (lf 882810542942093372) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 846777889042399268) (lf 3178821) (lf 3178821))) (node (node (lf 30239724199943) (lf 963865983540641816) (lf 30239724199943) (lf 30239724199943)) (node (lf 7047159889) (lf 963870384137617462) (lf 7047159889) (lf 7047159889)) (node (lf 16443662515) (lf 1062977068226936936) (lf 16443662515) (lf 16443662515)) (node (lf 3506545) (lf 8707908129171172032550) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1237127) (lf 1080956280485314600) (lf 1062968266563715120) (lf 1237127)) (node (lf 96218744414351) (lf 963875879145439260) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 105013292957716) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020102025499227619388) (lf 8707836057283482812428) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 44533509398541) (lf 131954482479194) (lf 1062952873400860732) (lf 44533509398541)) (node (lf 66524279136297) (lf 11543412780) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443613413) (lf 891817740988891178) (lf 16443613413) (lf 16443613413)) (node (lf 3473693) (lf 7969903248337021779988) (lf 3473693) (lf 3473693))) (node (node (lf 10478020867438799962132) (lf 864770298930003984) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 70922862534705) (lf 1116988373421981742) (lf 70922862534705) (lf 70922862534705)) (node (lf 132507057823917) (lf 972885278027612228) (lf 132507057823917) (lf 132507057823917)) (node (lf 3293515) (lf 891820483057057828) (lf 3293515) (lf 3293515))) (node (node (lf 1384489) (lf 1080963973643681816) (lf 1384489) (lf 1384489)) (node (lf 15906463941) (lf 963875879414054976) (lf 15906463941) (lf 15906463941)) (node (lf 16645005554) (lf 765688905285795852) (lf 16645005554) (lf 16645005554)) (node (lf 3375485) (lf 7231970447087142141994) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1138699) (lf 107214061338670) (lf 9003056040948131495986) (lf 1138699)) (node (lf 62125695688721) (lf 8855211866882985787432) (lf 62125695688721) (lf 62125695688721)) (node (lf 8120901657) (lf 1098983322371915796) (lf 8120901657) (lf 8120901657)) (node (lf 2105535) (lf 6936741465019331723284) (lf 2105535) (lf 2105535))) (node (node (lf 12013723795) (lf 79173158895632) (lf 9002920942854914785348) (lf 12013723795)) (node (lf 136351858475176) (lf 7896071249239915102252) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781959) (lf 111063492804656) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 91262686642212) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 100059182235672) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 12885639232) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 1062958370959122502) (lf 16040911023) (lf 16040911023)) (node (lf 3539285) (lf 129749620490276) (lf 3539285) (lf 3539285))) (node (node (lf 1400875) (lf 117653516222488) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 136347495645268) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781943) (lf 6789167508031340363788) (lf 16577781943) (lf 16577781943)) (node (lf 774708755769425936) (lf 1062942977796210730) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1138821) (lf 100066497314840) (lf 972880879511109680) (lf 1138821)) (node (lf 33538124898341) (lf 94563637493788) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 105012756086796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 141303956283625) (lf 6936804511016068513804) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887652997286160605194) (lf 878307492667850806) (lf 8560199078488010473528) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 819747496795750440) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925349) (lf 115455096930340) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 828743700665794580) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 7084324422609508073488) (lf 1098987168514834502) (lf 5838675991)) (node (lf 35738222026781) (lf 1116987273910353964) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129425576) (lf 1098983324385181746) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359035) (lf 107756703318052) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 864785690750451736) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 7084387493895012302902) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140753663541484) (lf 972892981051457618) (lf 140753663541484) (lf 140753663541484)) (node (lf 3309929) (lf 8560118003799113007142) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630618117) (lf 1335324) (lf 111056043720752) (lf 4630618117)) (node (lf 103915460059277) (lf 12885426204) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 972854491702034444) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315))) (node (node (lf 9731956875) (lf 963883583041880142) (lf 882808886426894396) (lf 9731956875)) (node (lf 101717107859607) (lf 6862972516317008347180) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852597349) (lf 91265841102886) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 7969876226739257507860) (lf 3277077) (lf 3277077))) (node (node (lf 10330573028833030774804) (lf 113259361976336) (lf 1044953867785797712) (lf 10330573028833030774804)) (node (lf 1564735) (lf 864786792007073838) (lf 1564735) (lf 1564735)) (node (lf 16846250155) (lf 972882535489667132) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 972878680487821348) (lf 3293509) (lf 3293509))) (node (node (lf 88859811120682653817520134) (lf 12214255640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477237858288402500) (lf 7896071256936496496698) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699)) (node (lf 3309941) (lf 891806189405732906) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13355835527) (lf 878307491996762156) (lf 1099008059235991600) (lf 13355835527)) (node (lf 1071961176664260774) (lf 113255738097692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108004270019068054) (lf 882786897200971796) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056891) (lf 828743699055018004) (lf 1056891) (lf 1056891))) (node (node (lf 10035389090458612408332) (lf 79166716444688) (lf 9002983988851651575868) (lf 10035389090458612408332)) (node (lf 66524816023577) (lf 136350985551916) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 972882534281707562) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 1044916484390387732) (lf 3408159) (lf 3408159))) (node (node (lf 270363) (lf 9150449830861283524624) (lf 270363) (lf 270363)) (node (lf 106115557171361) (lf 12214501430) (lf 106115557171361) (lf 106115557171361)) (node (lf 1957999) (lf 1062957271447494724) (lf 1957999) (lf 1957999)) (node (lf 3457359) (lf 1062957271447273508) (lf 3457359) (lf 3457359))) (node (node (lf 31339370061863) (lf 1080966172666970136) (lf 31339370061863) (lf 31339370061863)) (node (lf 15906463885) (lf 1080969471202115648) (lf 15906463885) (lf 15906463885)) (node (lf 8121147479) (lf 882782497342259212) (lf 8121147479) (lf 8121147479)) (node (lf 3473789) (lf 8560136020396645777450) (lf 3473789) (lf 3473789)))) (node (node (node (lf 5033385995) (lf 13087719478) (lf 8560136028093227171896) (lf 5033385995)) (node (lf 35737416605713) (lf 6715398561528040243240) (lf 35737416605713) (lf 35737416605713)) (node (lf 12765696389844703002650) (lf 4228251684) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2023663) (lf 828743699055116308) (lf 2023663) (lf 2023663))) (node (node (lf 14161436819) (lf 9663905808) (lf 1062957271447371844) (lf 14161436819)) (node (lf 33539064487979) (lf 864785694777147436) (lf 33539064487979) (lf 33539064487979)) (node (lf 1908841) (lf 115461539381296) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 91264834125860) (lf 3309867) (lf 3309867))) (node (node (lf 1564827) (lf 117653515763736) (lf 1564827) (lf 1564827)) (node (lf 1613893) (lf 13825114190) (lf 1613893) (lf 1613893)) (node (lf 62129856946225) (lf 945866978798223434) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473751) (lf 1098997064119549988) (lf 3473751) (lf 3473751))) (node (node (lf 102816082665643) (lf 8322187288) (lf 102816082665643) (lf 102816082665643)) (node (lf 130855776895174) (lf 1117010363385856086) (lf 130855776895174) (lf 130855776895174)) (node (lf 70926621122617) (lf 765688907835981836) (lf 70926621122617) (lf 70926621122617)) (node (lf 878307490117713936) (lf 882803388063301680) (lf 878307490117713936) (lf 878307490117713936))))) (node (node (node (node (lf 1138823) (lf 113262784528408) (lf 891820483057057840) (lf 1138823)) (node (lf 59927477723179) (lf 1116987273641295900) (lf 59927477723179) (lf 59927477723179)) (node (lf 117661905731730) (lf 882810539720867852) (lf 117661905731730) (lf 117661905731730)) (node (lf 136905641238713) (lf 8707691942095406694412) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731940491) (lf 1116992774085738550) (lf 1062950674377605176) (lf 9731940491)) (node (lf 837769598262853778) (lf 7896071247040891846696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1925351) (lf 127550328922148) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 9002839851673342902292) (lf 3285391) (lf 3285391))) (node (node (lf 12282159239) (lf 9150359758868735950864) (lf 8560262136579375169606) (lf 12282159239)) (node (lf 68723570860061) (lf 11677630510) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 891813887665029176) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 115454224236580) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 94564040146968) (lf 1466531) (lf 1466531)) (node (lf 5973270597) (lf 7600923349557583544374) (lf 5973270597) (lf 5973270597)) (node (lf 7986913395) (lf 1062964968028889170) (lf 7986913395) (lf 7986913395)) (node (lf 3309933) (lf 7969876236634862157862) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1155205) (lf 113262784528412) (lf 115454224498736) (lf 1155205)) (node (lf 103365704237196) (lf 16643981340) (lf 103365704237196) (lf 103365704237196)) (node (lf 65426780905495) (lf 1062926485121916940) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315707) (lf 8707754992490189996044) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222795) (lf 10939482196) (lf 9002893916859104002108) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 7895990184446622285868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315693637) (lf 1044940128051331110) (lf 7315693637) (lf 7315693637)) (node (lf 3408153) (lf 891794095449096212) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 136349106503696) (lf 1099008059235991632) (lf 6107389979)) (node (lf 516143) (lf 95663552102446) (lf 516143) (lf 516143)) (node (lf 68726792478765) (lf 891820491177246788) (lf 68726792478765) (lf 68726792478765)) (node (lf 3342663) (lf 882808885621522468) (lf 3342663) (lf 3342663))) (node (node (lf 100616656707719) (lf 688152) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175328519692063694914) (lf 927847082395025472) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727597867123) (lf 6936642381429482881036) (lf 68727597867123) (lf 68727597867123)) (node (lf 3408249) (lf 1062942977795948586) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11342585991) (lf 107213927120940) (lf 8707755013380910923826) (lf 11342585991)) (node (lf 35737416622125) (lf 6420241649148895789096) (lf 35737416622125) (lf 35737416622125)) (node (lf 5973401685) (lf 81370236452884) (lf 5973401685) (lf 5973401685)) (node (lf 1007727) (lf 1044916484390027284) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 9663873040) (lf 7748524331441874059332) (lf 1204243)) (node (lf 11511308769138242289688) (lf 819749695819005996) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7986798631) (lf 1098971775352168490) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 8560235087493820203028) (lf 3522847) (lf 3522847))) (node (node (lf 221207) (lf 1116971880478834704) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 105565599039546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119)) (node (lf 3293521) (lf 1044943972181000228) (lf 3293521) (lf 3293521))) (node (node (lf 57727649128485) (lf 105559156588568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1941645) (lf 113255738146894) (lf 1941645) (lf 1941645)) (node (lf 7986667575) (lf 1044912086343516172) (lf 7986667575) (lf 7986667575)) (node (lf 3383707) (lf 882798990822244394) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11476770955) (lf 1335380) (lf 882806687403638840) (lf 11476770955)) (node (lf 62126769446953) (lf 8855220874082240544808) (lf 62126769446953) (lf 62126769446953)) (node (lf 778319) (lf 103358321360932) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 945837291111579668) (lf 8658067577) (lf 8658067577))) (node (node (lf 10182981046451145187346) (lf 79173158928400) (lf 8707809066472044118084) (lf 10182981046451145187346)) (node (lf 103916399648923) (lf 927836089560449068) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121032745) (lf 129755190755376) (lf 8121032745) (lf 8121032745)) (node (lf 3506479) (lf 828755793682972708) (lf 3506479) (lf 3506479))) (node (node (lf 855771900466610318) (lf 783718697226534936) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 125357547602052) (lf 737364) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454063665) (lf 1044946171204460618) (lf 62129454063665) (lf 62129454063665)) (node (lf 3440987) (lf 6936741474914936373286) (lf 3440987) (lf 3440987))) (node (node (lf 102816082649227) (lf 131948912263192) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071970524325265550) (lf 136347764326490) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66527500640313) (lf 801717702841729036) (lf 66527500640313) (lf 66527500640313)) (node (lf 107212048121872) (lf 882806686598234160) (lf 107212048121872) (lf 107212048121872)))))) (node (node (node (node (node (lf 286725) (lf 107213658325016) (lf 972878680487821360) (lf 286725)) (node (lf 8633913990596238000266) (lf 864783491727163420) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1513271052884099088) (lf 134153237332063) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 113643749955257345633878072) (lf 76971183046668) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13624369291) (lf 16107044899) (lf 9002893914660080746552) (lf 13624369291)) (node (lf 91882494582086001678942224) (lf 113260972589096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 843877) (lf 108864469516324) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 801722102901522452) (lf 8657969217) (lf 8657969217))) (node (node (lf 10000416900) (lf 7600815242275805528080) (lf 8707908145663846449220) (lf 10000416900)) (node (lf 7010609527555859234970) (lf 94566322176044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136905372803301) (lf 882810542271004722) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 972870983906312228) (lf 3277107) (lf 3277107))) (node (node (lf 4362346521) (lf 92364614205464) (lf 4362346521) (lf 4362346521)) (node (lf 6912925767) (lf 131955757547606) (lf 6912925767) (lf 6912925767)) (node (lf 111225898279995991730552880) (lf 118760074313808) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3514795) (lf 972868784883105830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 136350381572120) (lf 1062957271447273520) (lf 1597579)) (node (lf 33538393350157) (lf 95663149137948) (lf 33538393350157) (lf 33538393350157)) (node (lf 48933972369429) (lf 909804096918732812) (lf 48933972369429) (lf 48933972369429)) (node (lf 136904835801273) (lf 7748479264659274694668) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11610988677) (lf 107215269347392) (lf 8560262128882793775160) (lf 11610988677)) (node (lf 1499191) (lf 8855364989270316662824) (lf 1499191) (lf 1499191)) (node (lf 1925315) (lf 105014500917286) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 8560136008302017871892) (lf 3293453) (lf 3293453))) (node (node (lf 31338296188949) (lf 783705505637187600) (lf 1044946171204337738) (lf 31338296188949)) (node (lf 106115557187757) (lf 7084369475098456277038) (lf 106115557187757) (lf 106115557187757)) (node (lf 16040960235) (lf 1062954527768805432) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 828760191729549348) (lf 3506497) (lf 3506497))) (node (node (lf 10773348923200854310916) (lf 819750793317302296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352517) (lf 864791192335286326) (lf 5973352517) (lf 5973352517)) (node (lf 16577896691) (lf 1062968266563772504) (lf 16577896691) (lf 16577896691)) (node (lf 3441009) (lf 1044926379995037734) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221666949) (lf 783718705078321192) (lf 1044950569250865200) (lf 13221666949)) (node (lf 26941189349415) (lf 100063880069148) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415315) (lf 860278798225293332) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727329366077) (lf 1062926485121794060) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 117660831137878) (lf 8707773033276978577468) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 102266124582956) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906709733) (lf 860288695306485802) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 9002902902068126203924) (lf 3375389) (lf 3375389))) (node (node (lf 33537050976269) (lf 9150404794865009737744) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 1116988373153300526) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 107758515519556) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 1044938474622779428) (lf 3195211) (lf 3195211))) (node (node (lf 8486285992611741450374) (lf 864791188308672536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 1080969471202066496) (lf 13893197963) (lf 13893197963)) (node (lf 13724936101522781798484) (lf 8707529812508821061644) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3539321) (lf 7969822195638356869162) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11275387012) (lf 819750800632234030) (lf 8707809056576439468082) (lf 11275387012)) (node (lf 62125695688745) (lf 774711500521963560) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120901717) (lf 1044916484390510612) (lf 8120901717) (lf 8120901717)) (node (lf 2105595) (lf 747678907372978196) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 79170877194256) (lf 909834882237677636) (lf 10403094675)) (node (lf 105565532897448) (lf 837764097012875308) (lf 105565532897448) (lf 105565532897448)) (node (lf 15638257831) (lf 107758515421232) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 8707908119275567382548) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 94560953008152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 113262583201856) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 1044943978019749958) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 115454224498724) (lf 3293523) (lf 3293523))) (node (node (lf 15637749927) (lf 963883575726948376) (lf 15637749927) (lf 15637749927)) (node (lf 61028197556239) (lf 117653784674388) (lf 61028197556239) (lf 61028197556239)) (node (lf 16577880279) (lf 8560036924712169029644) (lf 16577880279) (lf 16577880279)) (node (lf 1597475) (lf 8707755008982864412714) (lf 1597475) (lf 1597475))))) (node (node (node (node (lf 286739) (lf 107214061027352) (lf 882808885621522480) (lf 286739)) (node (lf 33538393350187) (lf 11543085084) (lf 33538393350187) (lf 33538393350187)) (node (lf 102158438020456222141603906) (lf 76972189581324) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775456473) (lf 1098955282677366796) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 24740957921293) (lf 1335420) (lf 8707755016679445807160) (lf 24740957921293)) (node (lf 11289920815357227327522) (lf 11275305000) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 942187) (lf 12818448420) (lf 942187) (lf 942187)) (node (lf 2105585) (lf 6936804515414115024916) (lf 2105585) (lf 2105585))) (node (node (lf 1220740) (lf 6420241635954756255760) (lf 972886377069412422) (lf 1220740)) (node (lf 9224227823600260169882) (lf 94566322225196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465828) (lf 972882534818578482) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 97859890708516) (lf 3506487) (lf 3506487))) (node (node (lf 1581217) (lf 783720896249823256) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 136355548954736) (lf 118211393151111) (lf 118211393151111)) (node (lf 1153054011731837160) (lf 129755190755408) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3178857) (lf 7305739406784581795878) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1089541) (lf 107213926793244) (lf 1044943972181000240) (lf 1089541)) (node (lf 59927477723173) (lf 95665833492508) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327403610181) (lf 945860934504169484) (lf 64327403610181) (lf 64327403610181)) (node (lf 9187586568371679461560) (lf 7453367388276404027404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5301739535) (lf 1116999922857476160) (lf 9003056044246666379320) (lf 5301739535)) (node (lf 101717107957927) (lf 1080956277868068904) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929278100447367282850) (lf 882796792805621798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 7453367392674450538516) (lf 3457297) (lf 3457297))) (node (node (lf 84628054252200188107210772) (lf 100065222246416) (lf 9002956974950468698186) (lf 84628054252200188107210772)) (node (lf 105565801365676) (lf 819750798014988334) (lf 105565801365676) (lf 105565801365676)) (node (lf 16040943819) (lf 909832140706365500) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 882806686598234148) (lf 3195205) (lf 3195205))) (node (node (lf 56628540203047) (lf 1080959575597105176) (lf 56628540203047) (lf 56628540203047)) (node (lf 1477229061658427460) (lf 9150666024534118629430) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16577880275) (lf 1062977062656868447) (lf 16577880275) (lf 16577880275)) (node (lf 3539313) (lf 828755793683021866) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1368199) (lf 783720904101576748) (lf 1098997064119550000) (lf 1368199)) (node (lf 131403384971431) (lf 1080969471201902620) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 860285395295158292) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 8707908114877520871436) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10035389081661512728588) (lf 13087244378) (lf 1098981670956695612) (lf 10035389081661512728588)) (node (lf 66524279136281) (lf 117659287601196) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906676933) (lf 909832139498405930) (lf 15906676933) (lf 15906676933)) (node (lf 3490077) (lf 9002920916466635718676) (lf 3490077) (lf 3490077))) (node (node (lf 10478020867438799962124) (lf 7896071233846752313360) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 96718788228421268288241696) (lf 102266795671606) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175177901) (lf 1044942878508122180) (lf 16175177901) (lf 16175177901)) (node (lf 3342667) (lf 107757508788260) (lf 3342667) (lf 3342667))) (node (node (lf 26940786663461) (lf 1116992771199516696) (lf 26940786663461) (lf 26940786663461)) (node (lf 13624713357) (lf 8855401031261475225664) (lf 13624713357) (lf 13624713357)) (node (lf 136355885498596) (lf 76969035464716) (lf 136355885498596) (lf 136355885498596)) (node (lf 3391869) (lf 7305757423382114566186) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1006739467) (lf 963877534318641198) (lf 9003074055346641010738) (lf 1006739467)) (node (lf 35737416605737) (lf 9150359772062875484200) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900403601495457816) (lf 1098959680724262932) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2056439) (lf 7231889370199221420052) (lf 2056439) (lf 2056439))) (node (node (lf 14161207443) (lf 756683904920027152) (lf 945863679390908484) (lf 14161207443)) (node (lf 1116998273120780456) (lf 864785692495446060) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16577781927) (lf 111057050353712) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 828753594659684388) (lf 3260711) (lf 3260711))) (node (node (lf 1564833) (lf 102258473926680) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 1098987168514957382) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 134148203872292) (lf 3359063) (lf 3359063))) (node (node (lf 90067113590792198824411146) (lf 6040485912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 113813078204559) (lf 131949717749844) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 6936741460621285212172) (lf 16577650871) (lf 16577650871)) (node (lf 878296495001272336) (lf 1098971775352045610) (lf 878296495001272336) (lf 878296495001272336))))) (node (node (node (node (lf 1204357) (lf 107214597963800) (lf 1044938474622779440) (lf 1204357)) (node (lf 24741897609229) (lf 963864884028997660) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222074355730) (lf 860285394758287372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956283609) (lf 828739302619283468) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9887652997285959254020) (lf 927848737836482614) (lf 945857082321141816) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 9150404808059149271080) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 118760074313764) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 7748461254658811691028) (lf 3187075) (lf 3187075))) (node (node (lf 5838921751) (lf 7600833256674315042832) (lf 7969939304621831503942) (lf 5838921751)) (node (lf 68723839311931) (lf 100067235512366) (lf 68723839311931) (lf 68723839311931)) (node (lf 1117024664621465768) (lf 1098976173398679602) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391803) (lf 108856349163556) (lf 3391803) (lf 3391803))) (node (node (lf 417827) (lf 927836086473162776) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 7896044233139708969014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140753663541480) (lf 972892974609006674) (lf 140753663541480) (lf 140753663541480)) (node (lf 3342697) (lf 8707709970787567370278) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483200005) (lf 1597468) (lf 972888576092618800) (lf 2483200005)) (node (lf 130304812884139) (lf 13825064988) (lf 130304812884139) (lf 130304812884139)) (node (lf 12544308436063486623812) (lf 1044940126306500620) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389615707) (lf 9002893890470824935436) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956871) (lf 113262784626766) (lf 7969876248729490063420) (lf 9731956871)) (node (lf 135802102669479) (lf 7084333445201925619756) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258181) (lf 945860936248999974) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 8560172037099036901396) (lf 3293461) (lf 3293461))) (node (node (lf 1269787) (lf 9664364560) (lf 1098997064119550032) (lf 1269787)) (node (lf 532543) (lf 8855301942174068244526) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 1044940129527726140) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 1044936275599491108) (lf 3342661) (lf 3342661))) (node (node (lf 100617059377319) (lf 12482723864) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 8855301948771138011194) (lf 1663051) (lf 1663051)) (node (lf 16309182643) (lf 1099008059235991647) (lf 16309182643) (lf 16309182643)) (node (lf 3342709) (lf 93463857463338) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11208417415) (lf 927836092177694764) (lf 8560118010396182773810) (lf 11208417415)) (node (lf 1071961176664260750) (lf 117653784674332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108004270018969750) (lf 891794096455729172) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056879) (lf 846758097832935444) (lf 1056879) (lf 1056879))) (node (node (lf 9731956877) (lf 756683904919994384) (lf 8707908141265799938108) (lf 9731956877)) (node (lf 66524279021593) (lf 11543740460) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 1044940128319766570) (lf 7047274567) (lf 7047274567)) (node (lf 3440927) (lf 1062930883168305172) (lf 3440927) (lf 3440927))) (node (node (lf 270359) (lf 864770301614358544) (lf 270359) (lf 270359)) (node (lf 141300197728441) (lf 131953610063926) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584211023) (lf 1098986074036666436) (lf 7584211023) (lf 7584211023)) (node (lf 3490127) (lf 1098986069003108388) (lf 3490127) (lf 3490127))) (node (node (lf 57727649128487) (lf 927847081589604376) (lf 57727649128487) (lf 57727649128487)) (node (lf 1941701) (lf 105561438502976) (lf 1941701) (lf 1941701)) (node (lf 8121147447) (lf 891789696731217932) (lf 8121147447) (lf 8121147447)) (node (lf 3506557) (lf 8707709972986590625834) (lf 3506557) (lf 3506557)))) (node (node (node (lf 5033517067) (lf 12886237248) (lf 8707709980683172020280) (lf 5033517067)) (node (lf 62126769446957) (lf 7084333443002902364200) (lf 62126769446957) (lf 62126769446957)) (node (lf 12765696389844702937114) (lf 12818186276) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2023615) (lf 846758097833033748) (lf 2023615) (lf 2023615))) (node (node (lf 7748434236364146507923) (lf 819734300642738192) (lf 1098986069003206724) (lf 7748434236364146507923)) (node (lf 94902964506261946789871642) (lf 927836086876094508) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274537) (lf 115455096930352) (lf 7047274537) (lf 7047274537)) (node (lf 3326251) (lf 1044926379994693668) (lf 3326251) (lf 3326251))) (node (node (lf 1237135) (lf 6040027160) (lf 1237135) (lf 1237135)) (node (lf 5704818693) (lf 131955220676686) (lf 5704818693) (lf 5704818693)) (node (lf 62129722695761) (lf 972888583004946506) (lf 62129722695761) (lf 62129722695761)) (node (lf 3277145) (lf 1062977062656868388) (lf 3277145) (lf 3277145))) (node (node (lf 96218878664843) (lf 117653784674328) (lf 96218878664843) (lf 96218878664843)) (node (lf 113813011087502) (lf 117656066408534) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528306077785) (lf 7969759128750899150860) (lf 66528306077785) (lf 66528306077785)) (node (lf 927848735286345744) (lf 97861903990832) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 1204359) (lf 13086916632) (lf 107757508788272) (lf 1204359)) (node (lf 59926403964941) (lf 94566321848348) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089988771729391762) (lf 882782499154460684) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905641107641) (lf 7231970430594467725324) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11610988683) (lf 1116999922186387510) (lf 1098979471933440056) (lf 11610988683)) (node (lf 1089973376620322978) (lf 864783493472190504) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990887) (lf 129755190755364) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 7231970434992514236436) (lf 3318163) (lf 3318163))) (node (node (lf 14429642887) (lf 774698309066784784) (lf 8707908146763358076998) (lf 14429642887)) (node (lf 35738221912093) (lf 11677679662) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315742795) (lf 909832140437930040) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 118753161773092) (lf 3375425) (lf 3375425))) (node (node (lf 10773096719422698307588) (lf 1080958476085461016) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 7047012421) (lf 864791189650931766) (lf 7047012421) (lf 7047012421)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251)) (node (lf 3342701) (lf 8560172046994641551398) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1220741) (lf 13086916636) (lf 118753162035248) (lf 1220741)) (node (lf 129754989961386) (lf 1015836) (lf 129754989961386) (lf 129754989961386)) (node (lf 103366625961301253300994070) (lf 1098983321835044876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250171) (lf 909804095912099852) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892706443) (lf 13086965844) (lf 891816085681651772) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 8855220876281263800364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7315693605) (lf 1062954526560845862) (lf 7315693605) (lf 7315693605)) (node (lf 3424537) (lf 7748524305053594992660) (lf 3424537) (lf 3424537))) (node (node (lf 12550627475) (lf 9664692240) (lf 8707836095766389784658) (lf 12550627475)) (node (lf 1581247) (lf 1080959575597416494) (lf 1581247) (lf 1581247)) (node (lf 68727060930605) (lf 891820484734795844) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375433) (lf 891816085010481188) (lf 3375433) (lf 3375433))) (node (node (lf 127005875314855) (lf 14362001432) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175256455500754599946) (lf 8855365002464456196160) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727329415253) (lf 7231790286609372577804) (lf 68727329415253) (lf 68727329415253)) (node (lf 3424633) (lf 9002812842170206535722) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11342585989) (lf 963877534184423468) (lf 9002902918560800620594) (lf 11342585989)) (node (lf 26941189365777) (lf 94569274638376) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106603545) (lf 945860935041040404) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007711) (lf 1062930883167944724) (lf 1007711) (lf 1007711))) (node (node (lf 3422724115) (lf 819734300642705424) (lf 7969885260326791331908) (lf 3422724115)) (node (lf 106115288719529) (lf 7896026213243641315372) (lf 106115288719529) (lf 106115288719529)) (node (lf 6912794663) (lf 105015306240048) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 8707809040083765051412) (lf 3178789) (lf 3178789))) (node (node (lf 221199) (lf 963849491134988304) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 12482936890) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175194347) (lf 108864469598278) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 1062958370958917668) (lf 3162451) (lf 3162451))) (node (node (lf 57728185999397) (lf 1080969471201902616) (lf 57728185999397) (lf 57728185999397)) (node (lf 129755929673868) (lf 1117005965339295822) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130803) (lf 1062926485121433612) (lf 16712130803) (lf 16712130803)) (node (lf 3408255) (lf 7969876238833885413418) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13624254603) (lf 1597524) (lf 7748515317645549535288) (lf 13624254603)) (node (lf 62125695639569) (lf 9150368779262130241576) (lf 62125695639569) (lf 62125695639569)) (node (lf 2105561) (lf 105015977410596) (lf 2105561) (lf 2105561)) (node (lf 8658067569) (lf 972858889278455828) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182981044251920580612) (lf 6346436645261274316816) (lf 9002956971651933814852) (lf 10182981044251920580612)) (node (lf 138001394393267) (lf 963864884029325356) (lf 138001394393267) (lf 138001394393267)) (node (lf 108807751488355205487820840) (lf 129749620613168) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178801) (lf 846770192460890148) (lf 3178801) (lf 3178801))) (node (node (lf 2214830105) (lf 11274616856) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 16107044948) (lf 1630279) (lf 1630279)) (node (lf 111225898279995991999184976) (lf 1062960569982378058) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3473755) (lf 7231889380094826070054) (lf 3473755) (lf 3473755))) (node (node (lf 129205167022219) (lf 136347495645208) (lf 129205167022219) (lf 129205167022219)) (node (lf 7583965263) (lf 105013293342740) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950943320) (lf 828739301008605196) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (node (lf 1116999919636250640) (lf 891813885987192880) (lf 1116999919636250640) (lf 1116999919636250640)))))) (node (node (node (node (node (lf 548869) (lf 94568939094040) (lf 1044936275599491120) (lf 548869)) (node (lf 8633913991695749628042) (lf 1080956277062172700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 136905775554793) (lf 972854491231944716) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13624500363) (lf 16107462768) (lf 891813886658396216) (lf 13624500363)) (node (lf 91882494649641645356941328) (lf 11274977320) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 876645) (lf 108858027065380) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 7748434233061047418900) (lf 17249018097) (lf 17249018097))) (node (node (lf 1220754) (lf 8855193839290336739344) (lf 9003056050843736145988) (lf 1220754)) (node (lf 9224227824150620029098) (lf 963864884297777196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789388457) (lf 105015306485810) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309875) (lf 1044928579017981988) (lf 3309875) (lf 3309875))) (node (node (lf 4362346513) (lf 1080956277062172696) (lf 4362346513) (lf 4362346513)) (node (lf 5839052807) (lf 16107044954) (lf 5839052807) (lf 5839052807)) (node (lf 111225898279994892218925104) (lf 118753631862864) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3162467) (lf 1044926379994775590) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 136352529055768) (lf 1098986069003108400) (lf 1335443)) (node (lf 59927477755949) (lf 95663551791132) (lf 59927477755949) (lf 59927477755949)) (node (lf 64327135158341) (lf 76971183169548) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360920) (lf 7969840193544191967244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 774698310208405636) (lf 1080969474624847936) (lf 8707836081472738623544) (lf 774698310208405636)) (node (lf 31339772796967) (lf 1080956277062533160) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925283) (lf 860285396503117862) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 8707709960891962720276) (lf 3326221) (lf 3326221))) (node (node (lf 48932092846101) (lf 8855220860888101011472) (lf 1062960569982255178) (lf 48932092846101)) (node (lf 105565801365676) (lf 819750795330633774) (lf 105565801365676) (lf 105565801365676)) (node (lf 16846266603) (lf 1098983324787834936) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 97861903990820) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 864786790262095896) (lf 1368103) (lf 1368103)) (node (lf 7047094341) (lf 1080963973643927606) (lf 7047094341) (lf 7047094341)) (node (lf 16846332147) (lf 1098997069152944216) (lf 16846332147) (lf 16846332147)) (node (lf 3457393) (lf 1098969576328790054) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4765048839) (lf 13087604776) (lf 1098993765584617520) (lf 4765048839)) (node (lf 91277957943850287122169870) (lf 864793387331960860) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748119) (lf 747678908379611156) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619436) (lf 1098955282677628940) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1187857) (lf 1080981571400237142) (lf 972880879511273532) (lf 1187857)) (node (lf 66524816023607) (lf 105564659515436) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443580645) (lf 860290894329774122) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 909808493958610964) (lf 3391773) (lf 3391773))) (node (node (lf 85835946946058649289785356) (lf 819734305340571664) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222010417) (lf 9150666020136072118318) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906726061) (lf 945863686705791044) (lf 15906726061) (lf 15906726061)) (node (lf 3244363) (lf 1062952873400696868) (lf 3244363) (lf 3244363))) (node (node (lf 8486322021408760414342) (lf 927841584031383576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053955576127045770) (lf 1116998268757901376) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 136355885498596) (lf 9002677717688710758412) (lf 136355885498596) (lf 136355885498596)) (node (lf 3187075) (lf 8560118005998136262698) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11275468934) (lf 878307492130979886) (lf 9002956961756329164850) (lf 11275468934)) (node (lf 35737416622097) (lf 7895981175048344272936) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973385241) (lf 1062954525352886292) (lf 5973385241) (lf 5973385241)) (node (lf 2105591) (lf 7748380189865518874644) (lf 2105591) (lf 2105591))) (node (node (lf 12013707411) (lf 1080943082922508304) (lf 7969903274725300846660) (lf 12013707411)) (node (lf 1116998273120780456) (lf 7600923344060025405484) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16040911047) (lf 108864469516336) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 95660598853656) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 12885590080) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 1044943972181205062) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 118753162035236) (lf 3342675) (lf 3342675))) (node (node (lf 15637881001) (lf 113255738097688) (lf 15637881001) (lf 15637881001)) (node (lf 100949364644900102929465358) (lf 1117010363385823316) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247)) (node (lf 13086916643) (lf 972870983906623530) (lf 13086916643) (lf 13086916643))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1335320) (lf 891816085010481200) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 819749693805658140) (lf 26941055131661) (lf 26941055131661)) (node (lf 102157552558725185994768402) (lf 860278797688422412) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 136905775456441) (lf 801717704855011340) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 80999653353768227677749252) (lf 1597564) (lf 909828285167910968) (lf 80999653353768227677749252)) (node (lf 11289920813158002606098) (lf 7084369471799921393704) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 6375997476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 7231952420594004721684) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237015) (lf 94567664025616) (lf 1044943972181082182) (lf 1237015)) (node (lf 1548349) (lf 9150666019036560490540) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063144) (lf 1044940128856637490) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3277113) (lf 101158828245028) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 11543085080) (lf 303139) (lf 303139)) (node (lf 1035945575865442498) (lf 16107143280) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153054011731837160) (lf 129749620613200) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3211625) (lf 828753596270444582) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409392645) (lf 95668450738204) (lf 1062958370958917680) (lf 1409392645)) (node (lf 59926403915789) (lf 12214255644) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933972254741) (lf 945832893937762316) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302006923448) (lf 882782498147827724) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5301723143) (lf 107215269625920) (lf 9003074058645175894072) (lf 5301723143)) (node (lf 101717107957911) (lf 95669054717996) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 891817740720455718) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 882786896194338836) (lf 3490065) (lf 3490065))) (node (node (lf 10330573028832560988180) (lf 102264245534736) (lf 8707908148962381332554) (lf 10330573028832560988180)) (node (lf 12685099180) (lf 837765196524503086) (lf 12685099180) (lf 12685099180)) (node (lf 16040943787) (lf 105015977574460) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 891813885987192868) (lf 3227973) (lf 3227973))) (node (node (lf 56628540137479) (lf 1116988373152940056) (lf 56628540137479) (lf 56628540137479)) (node (lf 1477237858288320580) (lf 1080963974449463350) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16577880243) (lf 1099005865245966440) (lf 16577880243) (lf 16577880243)) (node (lf 3178869) (lf 846770192460939306) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1630343) (lf 11544059948) (lf 1062977062656868400) (lf 1630343)) (node (lf 131403384971407) (lf 1116998268757737500) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108004270019068102) (lf 860290892853379092) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 9003074034455920082956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10035389090457605750796) (lf 1117024662070427760) (lf 9002956967253887303740) (lf 10035389090457605750796)) (node (lf 35737953443865) (lf 11543461932) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 105014769614890) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 945837291111841812) (lf 3522845) (lf 3522845))) (node (node (lf 10478020865789331144716) (lf 864770299332657168) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 96718788228421268288176160) (lf 105565330604086) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906676909) (lf 1044942872669577284) (lf 15906676909) (lf 15906676909)) (node (lf 3359055) (lf 972885277557686308) (lf 3359055) (lf 3359055))) (node (node (lf 31338833174565) (lf 864793387331960856) (lf 31338833174565) (lf 31338833174565)) (node (lf 1941707) (lf 9150548936441364922432) (lf 1941707) (lf 1941707)) (node (lf 16443654372) (lf 828739301008506892) (lf 16443654372) (lf 16443654372)) (node (lf 3416479) (lf 846770193803214890) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2885787659) (lf 1116988376039227438) (lf 846777890384609336) (lf 2885787659)) (node (lf 26941055115281) (lf 774711503206318120) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711885015) (lf 105014500835364) (lf 16711885015) (lf 16711885015)) (node (lf 2056431) (lf 765693305882492948) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 774698303697944592) (lf 972885277557784644) (lf 12013756563)) (node (lf 136352328261800) (lf 8855301941074556616748) (lf 136352328261800) (lf 136352328261800)) (node (lf 15503777959) (lf 12818448432) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 846767993437601828) (lf 3162411) (lf 3162411))) (node (node (lf 1269911) (lf 105557411463192) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 136352327729216) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 111063492853834) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 1044953867785797668) (lf 3408215) (lf 3408215))) (node (node (lf 90068884478223274941366282) (lf 131948912214040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 136347764326484) (lf 131405532717199) (lf 131405532717199)) (node (lf 9150697582724241866934) (lf 7231889365801174908940) (lf 9150697582724241866934) (lf 9150697582724241866934)) (node (lf 878297594512916496) (lf 8707836073776157229098) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 1335429) (lf 105564055535640) (lf 1062952873400696880) (lf 1335429)) (node (lf 59926403964965) (lf 94564040146972) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 141303956283577) (lf 7969822179145682452492) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887652997286160605188) (lf 107214598209590) (lf 972878680488017976) (lf 9887652997286160605188)) (node (lf 133602945163411) (lf 7600923341861002149928) (lf 133602945163411) (lf 133602945163411)) (node (lf 1876163) (lf 118753631862820) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 7969822183543728963604) (lf 3219847) (lf 3219847))) (node (node (lf 12282159251) (lf 774698306382430224) (lf 8707809067571555745862) (lf 12282159251)) (node (lf 33539064438813) (lf 102266258800686) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117024664621449384) (lf 882810542673657912) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3440955) (lf 111055640854564) (lf 3440955) (lf 3440955))) (node (node (lf 1368227) (lf 94563637493784) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 837769592289312822) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753663525096) (lf 1044950569250971730) (lf 140753663525096) (lf 140753663525096)) (node (lf 3178861) (lf 882796791798988838) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4630683653) (lf 105564055535644) (lf 1044946171204288560) (lf 4630683653)) (node (lf 130303739125901) (lf 688156) (lf 130303739125901) (lf 130303739125901)) (node (lf 12544308436063486623764) (lf 1044912086343999500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389615675) (lf 891789697402585100) (lf 8389615675) (lf 8389615675))) (node (node (lf 11745239183) (lf 113262784905294) (lf 8560172059089269456956) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 7600842279266732589100) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7047258149) (lf 972882534013272102) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 8707745989688981749780) (lf 3326229) (lf 3326229))) (node (node (lf 3959660571) (lf 9664413712) (lf 1062977062656868432) (lf 3959660571)) (node (lf 516155) (lf 9150449847353957941294) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 1062954528037240892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 1062950674377408548) (lf 3162439) (lf 3162439))) (node (node (lf 96218610196615) (lf 12885426200) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 864793391358541882) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056519836713138) (lf 666609713080860684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3252619) (lf 972870983906361386) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355901063) (lf 927848737165393964) (lf 882803388868755506) (lf 13355901063)) (node (lf 1071961176664227982) (lf 136347495645212) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108003719927611542) (lf 909808494965243924) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056863) (lf 81369229459476) (lf 1056863) (lf 1056863))) (node (node (lf 10805715085) (lf 774698303697911824) (lf 9003056046445689634876) (lf 10805715085)) (node (lf 11511056563710617518104) (lf 7084369473998944649260) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047274535) (lf 1062954526829281322) (lf 7047274535) (lf 7047274535)) (node (lf 3473695) (lf 1098959680724140052) (lf 3473695) (lf 3473695))) (node (node (lf 270351) (lf 79170877685776) (lf 270351) (lf 270351)) (node (lf 869299194305118368) (lf 136351656640566) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991)) (node (lf 3211601) (lf 108857020432420) (lf 3211601) (lf 3211601))) (node (node (lf 57728185999399) (lf 105558753935384) (lf 57728185999399) (lf 57728185999399)) (node (lf 1613965) (lf 9150666030031676768320) (lf 1613965) (lf 1613965)) (node (lf 7986896983) (lf 76971182948364) (lf 7986896983) (lf 7986896983)) (node (lf 3539325) (lf 7305793452179133595690) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9597722763) (lf 13087801408) (lf 9002857885863061717048) (lf 9597722763)) (node (lf 62125695672337) (lf 7600842277067709333544) (lf 62125695672337) (lf 62125695672337)) (node (lf 778331) (lf 105015306240036) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 882786895388868628) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 864770297587531792) (lf 7969939303522319876164) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 7896134299634698403884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 118760074313776) (lf 8121098345) (lf 8121098345)) (node (lf 3359023) (lf 1062940778772611108) (lf 3359023) (lf 3359023))) (node (node (lf 1564823) (lf 131948911755288) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 136353267253326) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722695729) (lf 972888576562495562) (lf 62129722695729) (lf 62129722695729)) (node (lf 3359067) (lf 1099005860212703268) (lf 3359067) (lf 3359067))) (node (node (lf 102815948431499) (lf 1080981565829988376) (lf 102815948431499) (lf 102815948431499)) (node (lf 130855776895118) (lf 1117024657037197402) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528306077753) (lf 8560054939110678544396) (lf 66528306077753) (lf 66528306077753)) (node (lf 107212048072720) (lf 1098976173398310960) (lf 107212048072720) (lf 107212048072720))))) (node (node (node (node (lf 1335431) (lf 117658683621400) (lf 945863679390810160) (lf 1335431)) (node (lf 33538393350181) (lf 11677319196) (lf 33538393350181) (lf 33538393350181)) (node (lf 133055068520594) (lf 891817738975625228) (lf 133055068520594) (lf 133055068520594)) (node (lf 141303956185305) (lf 7305757406889440149516) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95117487743109) (lf 927848738507571264) (lf 7969939296925250109496) (lf 95117487743109)) (node (lf 1089971177395601554) (lf 8855301938875533361192) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1892547) (lf 129749620613156) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7305757411287486660628) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 95667175669776) (lf 9003056051943247773766) (lf 14429905047)) (node (lf 68723839311917) (lf 131953073193006) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742763) (lf 105015709139000) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 127550328537124) (lf 3408193) (lf 3408193))) (node (node (lf 10773348923201055662114) (lf 1116987273641295896) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5973352519) (lf 7896071254737473241142) (lf 5973352519) (lf 5973352519)) (node (lf 7852679219) (lf 1098993765584724050) (lf 7852679219) (lf 7852679219)) (node (lf 3285391) (lf 9002893904764476096550) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1613957) (lf 131954482479132) (lf 127550328799280) (lf 1613957)) (node (lf 129753983303820) (lf 864791188308672540) (lf 129753983303820) (lf 129753983303820)) (node (lf 103367511432038939215151126) (lf 1098955282677751820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138004951548090) (lf 945832893065330700) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 11745222791) (lf 131954482479188) (lf 7969885255928744820796) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 9150368781461153497132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564549) (lf 1098983323579875366) (lf 7852564549) (lf 7852564549)) (node (lf 3473689) (lf 7969885233938512265236) (lf 3473689) (lf 3473689))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 9002984000946279481426) (lf 12550627467)) (node (lf 1564859) (lf 1116988373153251374) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 909834889686761540) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424585) (lf 909830483788398628) (lf 3424585) (lf 3424585))) (node (node (lf 100617059360903) (lf 16107044888) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328513094792527882) (lf 927847084676726848) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727597867109) (lf 666609716033650700) (lf 68727597867109) (lf 68727597867109)) (node (lf 3449251) (lf 6936804527508742930474) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92368641507460) (lf 107213927170092) (lf 9002920932959310135346) (lf 92368641507460)) (node (lf 62125695688749) (lf 6715389554328785485864) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120901719) (lf 945837291984273428) (lf 8120901719) (lf 8120901719)) (node (lf 974959) (lf 1098959680723779604) (lf 974959) (lf 974959))) (node (node (lf 5570207763) (lf 864770297587499024) (lf 8560181070686570725444) (lf 5570207763)) (node (lf 136902151184567) (lf 9150404810258172526636) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040927463) (lf 105015708942384) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 9002956945263654748180) (lf 3195173) (lf 3195173))) (node (node (lf 778267) (lf 1116971880478883856) (lf 778267) (lf 778267)) (node (lf 1153027620231119008) (lf 131953878499386) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16175194343) (lf 108858027147334) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 111056043720740) (lf 3195219) (lf 3195219))) (node (node (lf 57728186064937) (lf 1116998268757737496) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695823) (lf 963883575995449422) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1098955282677268492) (lf 16712130791) (lf 16712130791)) (node (lf 3441023) (lf 8560172049193664806954) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11476787339) (lf 14362894422) (lf 7969876246530466807864) (lf 11476787339)) (node (lf 62126769446929) (lf 783718702461075496) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777825) (lf 103360468844580) (lf 1777825) (lf 1777825)) (node (lf 8658067521) (lf 1044916484390125588) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981046450943836164) (lf 6420223621556246741008) (lf 8560262135479863541828) (lf 10182981046450943836164)) (node (lf 103916399583387) (lf 94564040474668) (lf 103916399583387) (lf 103916399583387)) (node (lf 136905372803303) (lf 134153237332016) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 882798990016725028) (lf 3211569) (lf 3211569))) (node (node (lf 2214830097) (lf 819747494782369816) (lf 2214830097) (lf 2214830097)) (node (lf 5839118407) (lf 16643981396) (lf 5839118407) (lf 5839118407)) (node (lf 111225898279995991999184944) (lf 1098989372571549770) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3490139) (lf 828753594659766310) (lf 3490139) (lf 3490139))) (node (node (lf 6862972516324592599178) (lf 131949717749784) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465169) (lf 115461539487826) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950943288) (lf 846753699786522636) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 107212048400400) (lf 909828284765110320) (lf 107212048400400) (lf 107212048400400)))))))
set_option maxRecDepth 524288 in
private def p31834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4a904d0e321d60f8487a5207832e13940e1430b867e0c2a902c535010e081212bc34304ad07b60c9806f03d9480e12992018ad6159c25651ff832601bc0f851fd9616295c046895e86bf1a441af51fba3f647f45a782d316ad47f616282cd16dd47ee4e089b3058e26da8fcc66d0cca18ba8fbc67d0c951bce1b385230de647ca8fac03323e147ce0c9807503e147c625d83768e671e0c39946b58f061ad28f7c2d50b8547b626585c88d6f1c6c35b51eb8936127431f515989de45628f4c0b907ed0d6e19e8691031a0d6a8f3c691031a0d728f2c557067609ac0558246a3c702dc06c51e18cfe0d328efc18906b91d8e25c8762a3bb1bbc36e51db898a3d4a8eccf130af23d328ebc691239d475630786210cf1474e03a81ee8e071f1c38151d184ca09ec49151cf831a120a154c33905510a5e015915d052e0aea37bc7db0ded1b1e3e786c6838b065c0e25159832e45628e6c33d0d160b7c1af51c9867a0d7a8e3c13908e947162ab82650b0945b6061916ca37b01048ddd171005546b619f863d0aba19e28d5c18d06bd46a62da80f3053d466e247919b0a85469621980dd01fd468e25b81a28c63158c2c941a1895e068485284c91e6641fc0c780390c6206940d090a51e6613148d5469d845a0692318c6e50d3a1ccc0d090a5099241fc26384c5214e468c70b83631e6600e485484af23263a5c02091bb021518b631886670c59465e8d886e08d331db43ed86b88343465c85384cd20fe068434c5197a32e3cca8ccc49709220e4a8cbc5390d32469427984d12332465a8cec48f23371e5c3e38786a33314748cc51978d32424403e8e17010e3f1428f919b031e12bc8ce91970dc11e662bb85408d333ccc8d48f33235a3a5c01a818f095e068c37086990f3246f483f84cd238a429a8dcc0c700c146b679991ad0932125c8de907f007e00ac25784cd214e47248e391b8a3970f5c11f51b9831e348c3a18e17033e08248dc51c9a3523cca3a1c18f00621d0a8e3c6e10d321e648e2c3d70792385c84b9091238708bc8e0c575237f14742a051bd9e6600e41b1818f234a42a425791bf007a3a5c8de9192a37f3ccc01c818f235a469485484af0932125c01591bb237b1ccc34e86e52352068a8ddc36323260ddc74b842701d2427a8dcd1af22e2035405351b7873a41fa8dac04b009200448d791b385fe05ea8d8c7b70f3146be06b80a6a35b013c84483a1212d46ae85382232009469626791a520fd46a60ed9004a34b0e9c84b51a39e6608bc01890a9031e12bc0d28363095e125c24a86e50d3a1ccc1bb9193084e3a5c84f919f81d2107a3a1c22f03491a562f6811f0575068634a9091010e01f47e28e170342085479941a18d2a42448d187330d3a1b9439786990d4601f470b91a9095e01ac0d080908d2b46a425791a50e661a743728695214a131479990a7031e466c0d24695a352469439586950e860d8c248806b004a006c1ce908907260f7c1df85231f8a01ec70b8f33233e0884802519f8a463f1403d8e170e5e1a6435184af00d6467c04851a980723cca8d3c3a7214946961b184af092201ac012801b234a42a426584c7214e4294799851d073a466c844839307be0efc3a186950dba1e5c8a784f90a8146961b184af06ee109c84f8025092a008c20f51a386c612bc03e8e1700660ddc24a80250046425c20f83a7213e429421384c7215146863a187c70e55465e34c8799232d467e399869d0dca3ccc063801b0026467c8a741a180fa385c01980871f8a064c8d081a11e654686063801b0026467e0e58062a33b3ccc01881a4a33313348538f332336132485284af092201ac1b390970aea46642a09169077d466e10b822f1f8a01ec70b5199804a006c1ef83e1072642228cbc5410aee40128cac01b002601828c9c4bf006e10cc1bb51918856037c07f518f898206928c6c5ed023e114a8c5c0ff23131b8c359c79f0d65461e3a187c70d41461630386130cf1460e08985d3230304c48bfc60322fb1b043c287c2a2f715842c9517982d605a412b8673057904362b18256820f0ce408885d50556180c38487db0f7101a60868015020d019e034801100cd45de306861f0cf145d627281e3056601540e34597a2e2040a2c8c5910cd2165a8b9c51d0a8545c607280e302f545be26484cd1ee945b62b683f6a2d70d0c2b6825684ab0d0c12a4007800e00048b547a18cc616143ec87db0f411e3e3e387428e6f1a5439b46ef8f8e1bba002c0050002147c0f747638c8a150a388c02302051a7e34f87108d371a6c3b146978d2e1e3a382c69b0e091ce634b8738a2d714741df46f3877e1d2c37951698e861f1c3cb51678cfa1612375c7c90dd509461a182508e971a743a546f18dd61f2437851659ba613246ed46e98f8e1ba28b1c36b06f54586074810a8d5b1ea4356515f82320474015515d8236045c015435d867a0d728adc593098a16528acc059038d0d3e19a834ea2af039c14f45d180b6017401545cb8ba212542e551559bf237a41178fba9bf3088c110820b1bf1454e6e68f21043a3be28a8cf711e3a08a46ec4ddf9ef23c8c1148dde9c1b08bc1118e0ca15715ec2bc90aaa29f063c0d0514d832e127414a81c8a297452c2bc85752029452e80b857b21a90146028805502f54526134827f1251451e020810aa28b086c113822d1df1) (ReplayFast.packedGroup 6 0x2dfc51d925b01f21b2435e81328f6f2e2431a8a3b0a7219343ea86cd24b627023d1d2430255196e11787430b03465c2a1457f880624ea044c3c5011111d623a8a8b171a2e4492b867d061e15fc569853d09f216043d187b1234a19322bfc47514762a2c5c68b9124ae19f4187857f16de494c39287230e361e9c27c91c50b0a2c8432d855516ee45b41da87b7171115fe033818d0caa02d45bf920d138203e473c447594762a2c5c68b9124ae0c3c1fe84f908062ddc49d80b903162e2409c84750a7a195456944758c6a19f432687d50fa61c6c3d384750afe0ed42a991e8a4b72e245bf813924b303e40a5525784fa09c413d826512762b4c5b78b2124ab062405b8655814603622c3c2f703d609522c0c5870caa1602929c18124a31a141a7524f8d5e1c92926c0b704a9487e05b921ea497131c2895249a2f62dda923c55506fe0fa23d6c7270f59491609c81330296490e36386baa4831b04392523f86fe0ec291ec1390c6a48ee20484728d631ac4068523984f609e41308b8d12762c8405b81f3243f158c12a52178ada0952365c0d10d621612356c6ad0d95484e34d8730a4071ccc36c46f58dea1b6a8f8c049009605ea8f0c4c50a1d1ac635887aca3a715841fc405f8036017a1afc33d06bd474631a87b6a38f02b406851b59e2612fc79151af884e39da8d5c54d0c61469631a8b88a34703cc2da82a082170074085518f8f6219428c1c6bd026145e632584b90c990a5e1a082969d63006c8da4a958686480a4e6c197243d25fe23191828fc7399c54a4107859a041a3f0c26d1d6118e623b86388de701d437947df845a484a3eec343242d1f6e4bf89cc8f9f09f48e847cd866a47823e4c36323e11f1e29191d28f7f1a3c2c947b788ee471a3d4c16d22f11e1634691aa8f0700d48c7477f831e468a394c03b235d0efe01b91a4833b063c0ce4351866a0d42123c33b048d07c60c981f083df064c0f742ab86720aaa0d9c191036506c60c881b085230d9c1df4249867609220d1c18f0345067e0c7819e834b063c0d24195832a0a42146c19505190d3619a834c86ef0d8c1bb441186d210421c4c365071110361b4840c882b0da420a440f86d2103a23ac47708e90f9e23d83e68dab1ca436a47278e521c9a361c7290d851ac639486b082cb1e140b247698f0a1da2366c7850d991d563c287548e371e143bf46af8f0a1aba360c7850d811b9e38d86e68d4f1c6c353475b8f061d6a352c7830d491d963c187648f4f1ea43d347538f521d4a3a0c7a90e811be63d486f88ee31efc3b8473f8f7e1cfa3d8c7cf0f991de63e787788e2b1f3c38a47878fb61e1a349c7db0d251dde3ed87768edb1f6c3b6474f8fb61d3a389c7db0e251c263ed87088f3f1e7c3d847758f3e1dd2387c79f0e1d1d1e3db87468e031edc38046a38f6e1a8a3abc7c90ead1bfe3e486fe891f1f1c247400f8f8e003a3aec7c70eb9198e3f186628fb31f74331478b8fc2198a3c4c7df0cc51e1e3ec8662891f1e1c24746db8f16123a36cc789091d059636c81648daf1b5c0b246d58db60592368c6d502c91a4e3688164801f1a4c007469d831e12e434e42f5866e0bd217bc33705ed11ce23b8472887f11e421f443d88f210f2220c47908810fa623d83e8877b0d9c1de43c186ce0f021ddc3670775104e1b4841286f70dac1bd435f831a0d7a90dc197243548860cc9220a33f0dc48cf51db8992476a8f9c52323e548de0c491e2a3270d8c8c94743897a1d0a8ccc04f233104361a1810ca46b13248b142538686094a0ffc19903fd080e0cc82028403066410043c786de0f1a8abc19b22ad0ae61a082b8857b0d0415e42bf86820afa20cc37108310c3619f830c860f0cfc1834305867e0c120e3c197038d070e0cb81c28393065c0e442058332081214dc19b05350a7e0cd829e88370dc420d41c1832e07021cac36d07290ade1a082b685770d0415d42a383360a8a14ec19b05390a860cd82a0840f0664103439786da0e5a1c9c36d07250e3e1b6838e87230db41c8441f86e2107a1acc33d06b10d5e19e8356a40b066490251a9833646a234ac3410d2945d60cb9174a467131c2e452318ac6165235ec7bf0d791b4e3698164a45f12742e4470b8f7e1c2a916cf9f0b8548ae2b1858e9f3f1ccc3d94e639cc63e7a7ccc6b50f6513b627684e50c513b6605f80bb00553ac6137827112a1399e7338423086210b47584e679cce10ac2138eb29ccf3b6421990f6883b0dc420e4e639cc6399c2198f989cc710ac2138e62a4530d0c05b810ca1f310cc21590f8a44f02cc0bd5225898a144a367c7290d9d18e609d8639081211ca1bdc03f06f5488e2728512a19f157c2ae84ac8f7b1efc3de497fa19e488c4c082c712fd488e16982cd151d433e16a82cb05a227127d4cbc5179a10245e94a959d72440c21290fc883b16d420e49cd952a27327cfce691f5210a47cf50bb9d52433c21490baa08f409c7418429208d1076079841c9c4b38946dd84291c3948861b7853509590c2619f83089747013402f46f58e361bd254acba3059e0b1454a4ba395420b245d149cd939a262416189dea43f486490d521d807a041400e805ea43701340e3521989da13a433c521783e60c1a147c195051d48561358b36a427089c1188dcca4230dc4074841ca41f0dc420e520d807a0192905c36d09c6)) (q (ReplayFast.packedGroup 6 0x4a76058929ca5ff020403b83dca5fb1a2431552fb816602d4015524fa49e0d4297cc5eb057d4bde2ed811505554bd60c492f185c64bc2979c6e70db54bc634591c8a4b70c6c92d52efa5de077c0ec8f74a5df3c840ee904ea5db4b7c01551bd80f606648de52eb859a04442ea82aaa5d34ba411782291e3d4ba670482231bb54b9e9738dfd0446373a973c22f04523c3a70dce1b04423cda8a8cf75209e08847264b6f8c6a2dba725d1511c9608bc1118e069c97412c1108e4aa5cb047c22b52e38ba61802970c11102262b7296fc0f101da05ea96ec03f00c94b6e01e8104a5b3004c00d8064a3ef18d48fb52d786820b743c252d58d1e45ea969c6650c7618f48ad84ac9723080c2b28b90a5a315b406183f8a59f085463a4089817a0222966cf111bfe08547d752af822a4aba364c07b0a2f14ac1014515840601fc03d80d8828f14542488516825300ec05340c9826e0cdc0bf86c9028e032409486d08d931b24094c6bd02514ade2b692b6a59714cc10252c98c6a1932963c1310d821c32962c03d00c10ade08b82b6a58709440fd915ca58347c403052bf85263b6295ec0e705354aee08f84548cbf1d3c3b6865f07d106fe12b81b7037e0baa95cced904ad05762a9815ca56f030c12b52b58b5647b2957c5db05514ab68b692050e354a8e2aa86a90d5e1d3c3d592a2821700f40858060a52702fc03045878b0e1d42945c6cd029549be16e91c90cce19a45455267a4ca053292dc1370c6e499c0a652498d56033290bc6bd0da146ae937814a971b49943254b6f827211ca590c08b047d28ee0da825304a219cc51d4ad387d20f9c26a929307812a2e0da8257147705d415e49c189de01641ca493b83e61c6e061921688eb270449d818b138224ec23a8a3b171a4aa45b7871b2356028c569825b04da2c8454580b7021a07941ed8590a357270449d847514762e349548b6f0e36036405b928b1642096c5694a3b938224ec38d91ab255a2dbc13a8ad30316496a4e0ca3b13824adc9578b6e96ff0f3c2c949c194764ad45c691ab0e36032c23a868d138201a45bf80f91b760f6c924529b867e4a6a92bc03d23e200aa5c8c53507ed1c6e5c88a3b255a2dbc0c0928f0e3e1ec439286cd0e3619fc1909256a48705f407c81332486052295bc18d256a2e34347847506b94ad620191aaa55700f4944c0e7021146ae8d58b90a4f707dc95551ab94764a2423a91ab15a60c8c93d83db2196088c7a0527b9c4608847a051aba55a2dbc19084752356028c945927b17194a2651d8475256a0c8494452b588ea40421a7c34f029a4ace3668724a35746ac9568b6f127611d4569827320220c7451d52b1a02238141158f18a3574ab45b7893b256209fc1338b8d16421a348d552b194764ab45b7847520224abe1908b90a55b11d48f352698cde49a2955c29300554aa634791dea50f04dc94352a7827a05ea943c31b250d4a960888130a5470fa41d185848cbf197c22046cb89f21b2a950c6a70f394a7e2f28678a53b156c1f3529b8c760c2494cc5af0cf14a5e347835c848f156c12352958d2e1b7a949c74b0db14a460278060a51f0c8433f834ea51b1cfc1d8528b8a9a0902944d1e716dd4a1e31b82f6a50b14ac1005283899e458a940c2211be549fe33f9278a4fb1a3c2ca5279869e193493bc7b10e3d49b60da82bd02ea0432931c7550f15161e3b8844082bb02a40ae858697131a145c4456784a2095c2b382048d571af4355525b8146498a929c34d248349040985183a2ba0af25bbc0b107d1027e04f809900552d861bf85db022a11023dbc54d0b2115fe0da91fa88eb2e4451d8475061e15fc5c687b706620cf48c187848f6f1a3423a830f0a9a45ec2c9863116ee19dc590847b01620cec3db8b6f0cfe06045ab893b04ce49e41a74b578d1a062c93647b788ea0c3c3c2832505ba2d844e08b57026e05f408886930d8a496a2bfc57f17220c3c33e925315a614f451d89c102fa01a43db8b7f01f23b52929cb910cfa28ec187927716de060493d893b04fe494a93dc1810cfa062c05180d9016e2c841349253a4a649e6392871f0e361b343d89256a4ef11d41878691031a47248c1c2c105ba27045ab817d0222475c22c925b23061b2293acdd71be6082c70252738c7604f414c830ca4e3155c1348b88a4d307cc12a4b89a4a61eb42c1457f947611d41878b89127605fc2bf8b8d0d1a49242a68331067a475c3c2845905820b744e08b5716fe496c08880f90d921af4096457f971215fa8d2c7770d892e2651d8475061e062c9348b8d0d1a1bdc5bb8b8908f604e49368331067a1e148e282dd234a2c844e08b5724b60cec058811124df1b1c369526d8dee153405185930b2203642ae850701660dec935c3c707b949a60c58b9114760c3c33e926301462b4c29e89c1171205f431a925b24cf1934932c6cf0fad498e06c80b907fa2dda91cc207047d4716347923707b618c23e9c04d03891bde2b080b922f603641e983f688eb2e443e98b6f0cfe11d4545830f14760cc4195818124720d3c38e86f7238a019a930c4e50389497e927834ea4bb044c098524987fe492292bcb8916fe04e431a8473029610ac32551c58a9a1a340c580a301b208fc2c98631015207ac2a9824716411f4e23a830f14761f4c8d2c17d13811f4e0c6868d23920b048eb84591382) (ReplayFast.packedGroup 6 0x135c0e88191067e0d041a1829b257a0a740118c510b32128c01a82070efe332436e848f0a3e148c6a883d31a7d332e1228ce298530cfc1a1852b26b1307e117914e8a6f067c1b2d1970a81042661483d70a6e307c9c58365096e04249a38d3b1aba453c66786e119ce46c49c6851f0a3a332c9aa8d589abb04240e59314999f0d9469d8537183e4e2c25b914f0dc246c41d08cef271a147c28e8ccf26aa35ba69dcd6907aa30a229bcc2906e64e2c0848d5d0a6e34ea6aec10904124d0c9c58221042a330a614c36502124d1c614836502124d1c1d3839d1ab936ae1ce8ce698474e1c36e4c1fa716042401c8031183e34ec611937919c534ee084820926864e2c60882172701308e9c58039021214de1ec83cd0a6e4e0260fcc2302120d949c58039268e307c614cd3b0742350a60fc10906ca4e2c018934707b2307c1d08c28984704241b2938b096e4d1c98a81cb033e308c6c6cce7074233ba611d38b006200e41b286e1236236341eb8c23187136369c58365096e35443cc851f0a3a4dd26b4c10906ca4d1c6b483a11b19359609380fc86cb4e4c9c193951b564e449c584bd02124c540e5819f06820d0c02681c909a6063c9a38d6506ca1b74247849d09224d74687859f0b9e36ba9cad39527164e0c01c80311a9a0f6461a5395a726042498a81cb27064d1c6b2938b033a4e5461a83d91a9a0e646c45395a7064e5c66a806f271600c49c9939519f14e5e9c9810906820d0c02681c909364e0c98a8cf903964e2c19f9343040e08dc0358c35006206749cac6e50d4a02440658d88a7274e0c0848cf927160824105934319a94e4628f851d19aa4d546bc4c23a71a147c28e8c22a71f09741398b34984730449aa8c22a71b12c408485770a8208241088229268630429c5d383193204249a38c85074232329c4c04d25891a8635093878f1e0a429c2c26b04fe269a9c1c10906820d0c0f29206a703042410493432702338c67d8cc307b208546095381821208249a1822104164de460883d919ad4dfe2d4920ea6fb037c07e537b867e0d0c9b953798412082c9a18cc8a6ef1864286537599924d5469f5373848208ec2958206a6e3148c37a91f2a6df0b341698ad6a6db243c5578267158d4d0e19f8341068608049a181fea6d74dac25b84b519014dae6a684c319314da652d826714c14d9e34b84fca5c7044c9719365a2fa04b29b1c7310b3e4c663cf85c295034c6454053618bee11d29afc4a30b914d7619f834106860a7414d849d003a07229adc33f0682355465a8d04a6b301ec103535780de024229bc671067e19dc1a0834304124d5c24d85370392006c0ff5357867e0d0c1048223042e08046615355867e0d0c9a9c53526a3021c103534f8a460a4299bc4b3266d4d3623d80b102c94d2e46e82c711bd462606e9188a66f167c99b53498eca1b929a3c34106864d16277805903914d0e24d801b03914d0636e86e50dc21e3c35291b1052202442008540a66b01c499a533f8aea150299ec4432677013c1ca53398e660dda99bc5f50862170a99ac6e50d4a0252999c619264716a42e342a3867e0d0407985b505454c5e0229234a3ff1a8c04851ef97ae0b345d04f99867e0d0c6524adf95e20b1456f4cbf867e0d0c94247af858e0b1463742cb8b3e0374165828f0e0e1c0c35a87af23de03f2165c2c9059631be07e8f990b8504260848c6e99772db41338b1e996f12c43cc4cb58b560a72655c31316c5329e179851f23fd1a8e35186e0988b01149414c0f8c3a0ba2084c109262e079c0849323194e4c5c0e58341067a32ec25b8c0f195600e43bf86e30f3e0ea465b82e90be2187465f859f0b8610cc2138c45266232d2997c5a90b9d32f60a28cb1946628c418a8a3c994b01ec0ff4c0f997612dc084931703960d0419e8ca505d217c465e8ca5197619dc0bc866b02da0f646078cb101b21654065857b1271462607e91890efd4cb62f882e8997b32f41118577033e1b8436f91b10d2e4c862a0848b09f9484601a80fd2312068a657c443242132a62d180e1082104266549317039605dc1a08675067a47ec084932d265e18642818cb7263a32ac261839b034632bc372804f072a1ad42299321188a4cc601e9160a6434c84093842f01f94cbe0f49316a65b00b401c9283195504261a0833d195247ec33586750c5204240168039246a32aa084cca9197e0d0419e91fb0cd619d4314932d188a4c5c9918ca70b3e13042f881cb03461b8c3cf85c3263a00f46558109084e03a465a532d86820cf48fd93172646329c2cf84c10be2072c01a81a30dc61e7c2e18433263a32aa991d31703960cfc1a0833d053a46a495e85ab196a311465f842b006a13040d186e30f3e4c8c2f882e923f632a2995c1a5263f170c3cf86e2a62f0d0498f833d169e2a041a19316a65301148b15317a62e2c5298fc341067a0b9498f5327899e0dea992c59f0b854c8e19f8341053a16642d585c3197d4c8619f834101b6037414d8ca6a63f0cf498c8ca8a63b13241bd531b8b52467a98cd31905860b244db531992fa0b14541531784c2329298ac34106864c4e02681c0866f0cdc31b8786a6231c2438e530d893a0e4c986530f8332065c129530d882e115a985c6870a16163a94cc5b325314c2601a819ca60f155c201826b0b094c160c593038d1a120a980c16b07ed))) (q (q (ReplayFast.packedGroup 6 0x341e94a914e9a0701c40484cd980e214741484cd78dd6453a668c6b701f933362ce80df031e08bc3c186dd0dc61d743cf84110b86332e21c85f108e132862f692e4992307dc09f8304987303840ca8c39034931760e6914e989f068c0d986eb8dd61b7a626c6e50e66312601c84c306ed0efe0ca83bf06361712620c24519ed30f6260859f03460a3c61cc7030db90a2e9c0828a98534a3c349871c982b110c20c434f83020d3a5aec2331f312d3619f833d1b391e6610b8763898600e45ae428b8a860a2c6958c190072130c3b186e50e662d3469b87c9189e10a42198d311a7216a460a8799198d30565a68d370072130c3b186dd0dde04240c8821707a234b462e87c6981f4d343c54c078996173a5a6c03909861d8c36e8c29198e1bbc084819119c2082c12287c707a634b23b1c10903460734670428b8a8617cc3b18c1b182a301c01c84c31872069436e86e50dce1ad406e836302122d341538c171882303c61e82f30516304261ec3630212064419f8343162e06ac007806b26f50a2e0848191067e0d0c19e828b06262c640d681ab0db6003c28c806b040d303e1a0833d146e0efc2178c3d181e30c2620c33f067a2b145638313141930e61048213045a304465f8c388ec7150c2f9876318a217cc6828109067e0d0c6208cc905e6332c58b4c4181ba00d49aa8c291aba34fc6a885190926128c1b384bd18821b743738703021206441a185cf1aaa167c32286db051e06b45914c418212068c0d281cd0412084c7cc8cc296bb34ec0d247638ec60cfc19e8a3196ba2d9c1898a368ec70d0419e8763189a10cc2178d131a1a28c46078d02946331342198d130852342c2d4842f1a1a130c01c8109039e068c36f86970212172c2e785f10c32132c6878d1109ae13f42ba8d068f33357424985ce8ec704245188763085210cc2178799054e2d323cccc91098600e46248c41045a069437091b10f3132466148cd919a231de265932e988336cc6928d991b46335c2d4861d188235723ccc51d0f31312662493551aba35fc6ba8d1d0926128c635c61d0b9931261e88ccc9883124c2e647998f3233646628cd3181718742e547998a8215c46ae849b0926128c2e78d2719fe369c3cc8daf0c4a14323b1c4c3007231247cc8c291aba082463385190926128c0d286e123621d8c2e78c6a9463042419f834305e62c5c1228c4b05e60cfc4dac9b501f228c2397c7270f89150e2f98341067a31dc6408c0b0e5e31e49c08c911882150c219842f1942303c64a454398fa3204084833f0686150c63882f31add150e63e80dd0a85324619f938118fa17cc63b8c8118161cbc63c8c9118e20bcc08483431adf35bc58b4c919f3230a46ae82090a32128c63a919b0b46467c648519b993a12ec63e8363021206441a0833d23363284174861b1932135c8ce8798a33704240c8834106861914591919b035a2d622a1cf990412150a572c32115c9150e6148d5d193a146425d854281ff03fc359873106ed1ece99c87b2a687124c9af4b4d867e0d0419e8b4d169e0c4c5174d9d84720ca2397c72f1815333e271933c8e5f31d46468c7702120a9c33b866b06821cbc64e85930af22d52397cc7702120a9c1a08343185231c41228b148be717cc6674543806e0cfc19e83770e6a1cbc35b91b101fe150c190831b16b5333e151833f06820a6c95e829d00460cfc2518343040e31c46488c81188210a40848ccf1adf091463a4ccf86862c6a62ec24519c130b637481b097271cc48c945f3851217cc26184c126b517ce66793430be631749ae85f32686333c62e8c07054630b421480df007216746b781a317261b9437186b50f3e03f49ba85c29adf04240e68c1298bb042462e8d6f1b3a4d640e68cf8a6b300e49ac4d9d9a8636ba6b7cd6f0be200e415181091b3a10cc8c987350e621b9c3cf81a30b8607342ce8cf29b3b00e415181091b3a0ddc39a86e71a86068c0e68cfea70f147c2a04d9d885e10a46c986191b3935be1518d6f085210cc6a18d9c9adf4e1c6b78d59807235626b7cd6f02114e1e1a0833d05cf079c1734c5d867e0d0414e82a318ba350c63584271896128c6ae8c49007204240e6820b23214e0e2138376a7030cfc19e832aa6eb0d0419e82cd05a62e729aecd4318794d660d1925b8dca1ccc8c951919a76453a5c9cb930345351e0f38341067a18941764d43867e0d0465a45f3a686333c15181091a9a306c6a38c51006a4d649ae85f31726068c0e68ce29727167421580df0dba1b94371875d0d6a1e7c208919101fa170c2e2817d0cf625fa2f9c59d0856031c01a80df02120cfc1a0833d039e068c37286e30dc21ad43cf8701232203f42e185c5024a0b342f982d31726338c6a1925b044615e4143535999c64d641049375199230a46ae8d510a3204240e6853726f315e46a153758212338c0e6803526b208248a786dd0dde064412287c707a234fa9aec28926b54d6608481cd06820d0c19e8f991992082c122890d14b62ad4558827f157a142c55f82c703ce345a9a1c33f06824af26b7c1cd039e337a6b4c2450505357619f834326b1356669d81a2999f0cfc1a092bd199e35641d38c589ab3333c01c810903a21dfc3728733232600e408481d10efe0a8c19f83411ab232d46ce4d598dca1ccc21483769a774ce43724ccf8546351c1b48c1b0212) (ReplayFast.packedGroup 6 0x3cc239ec37f247e11043b6873ca6234bac988834ca2df0b1c4c84f79a2de17dc7bc542784d22afa531d42714c550be16282c914c1503e340940ea85b062c241542b874a3daaa14c2ff0106159aa13c37f14cd509646b827d12f1508e16982d514c1508603d825095bb044c088846f15b9507e2ed941d86fe1102a0bc99304fe235aa03d40704d209ec52d540794c2099455a53f188ea4f9656382d3131d3d2605c856e98ff06248e44c7b84fe246a552c26b157d242e557826b121d23b6476826b04d2244a476cab504fe243229dcac704fe243a04bd3e511da025c29d82271e8a3cac4858c7b154a1424a034aa5844e084477e849327de01ec101824d1dde074c2b68aa507a2507479f4c7b8cd20d645b6490b844e505a29dd3e511da2b44334809706b215e4a0b80930a762bcc1a38f308b3706d415e453b898e15e42cd4097812e131c7a282270a762b423cdc6a51a0514ee04b84c70125025e29d82270f36025c588864503ce3dda04bc53b1216191404b4bbd8baa180a04bc22715a9024e2bc8f688003025c0008092921715e47b6479b844e2b4411386690af24fc42cdc6451ed914ee1608f451e921e6c9f781e704223bf403d86690a760d740c481288a7719a4485853b155a09b45ec453b8cd2242c1088efd092601ec101824d1dde06442b6822909923cec1b18c7f18f612bc2a9853b0c8619041e88f3f177a09b45038181069a1c9438e86cd0f0e05442cd84db2407480c8c94bbd977a50767a083e11e7a506e027920aa83309cc1378a9e921709d413b853d04e2242c8ef8aa28f37079c334879b16224fc653793f104f6477c579479b89920b043348643282e29ac3cd8aef06ba0624033479b84f2098448c8abd016e3cec9d084af01160f4479f8a190a3a06042a0834d0f361c9439986cd23260542a0bc5791e815056a0a891304f623f2a0ac27d04fe29829f8ca6f04fa2472476c4930cd23d1c47683591e6e0d1c563820d27de3c2403d82030ada2d949f883fd1ed5504e16a8992a8231e2430148eda7ca23b40f38f74a81f1754a06c57d0c061ef43d2540b816e0942476cf4728164fc4334827111d9502e9f28ad1281609ec52e540ba2de3d4c7ba91e714c2099455a856d028e18947b8839b23323d72a04cb6d280f11d4a02c2d3137d500e1338abca8032aac13a8aa0a7ff15ec7b553fb873a3d4a9fbca0b04d22842562cad5158a0c6c50653e5a7ca4fec9fb93ef044e0e9c1eb8f3aa7fb02e49d053fba7ee4fbc1d383d71ea54fe60278392a7ef15ec56853f58e0606529f9c59f01ba06529f8cb8f064628e29f7d3ef044e08946ee53ef9ba208a47a353e3892612449f148ed84ea09dc9f6835d0312242c19188eca7db2a8c1918a04a7d703749ce53e994de28041908a60a7cf09e457753e59e824f941138f6aa7cb3dac2bb8ad0a7c709340e2801b04054f860418202a7bf093410053719ed6089c7a0533f83aa3bca29bc4bd0a6d30e62d18c38a62b0d9c9b852e388c64b8a969c66f25a506fe05f81bea5470ff4951429789520a5a758c2331d61470e25e91c29aab117c6aa4d0b8062342a974c4b1267d462601a9188a2a34ba48a852a583064a92938c68524e1273698a89cca773137c9dc4c1f8062307a9e7c0350345349e0c78d26a69b00cc1bb5173897645ca8e0c4b12381329e19d934c8437086c653524787fa491a10ec21d279d4f1e0f293c6a7bb1a3c8e453b182364ec2947c181251d47d61b191f48f8f064c3e34785867a1e123c1c18f0f051b2611b86c8a3a702e48e953db9fd209147d253d9843e082c7e953d782ce05c406c53d5843e082c7e753d387420e9c7a5484384c6097442153d1802e006486753cf80de147c0f753cd80f608cc024804d1d624f2e2b381fea79312d401c9392a57717b495d53c7898e186491153c589be138433c42a98baa0aa29e1c07b00ee09529e0c03f00c14efe339866f0b6e433a9dec05707214c3600e811926194eee29683c6a773149426284aca76f079c03353b589ce0e4a9d9c05302f54ec60dd82bca75f0e741d38f56a23f447c1ce83992271447e88f83a722254eb626b81b0a7574a641504821817205ea40fc81f104212b2469c181030e061446953a994662d9c07c89b6a74f159425653a5815a10042aa83e8a74701ec10253a1831603629cfc0b90cab062432a539d8b3e0a3a9cdc04d00c14e662d585c8a31700d48c581a2a72f0be415d51dd831e1e0c8ee87c69acb037c2128d64a72b10ac2e1539383ba068a9c8c1e124354e3603d8202a71716742e1537b806212dc11081db229d4dd60708194a6bf1e3c66c535d896e453a9adc52b04094d662d58c06a4c7498c1f45217a42e04aa9a0c03d03c235fa99cc04f24194b962669162a52b14ac2a85279896e00c40d2471180261c4293bc5fd0f131ef43c443c18a3a1d8434d87470e620f0400087c899a3334439a4bed97922fb41348b40a33b021c8cdc535078d46462d582a0864f0be41934daf807246426cec2bf05d1091e05882469b3349dc3254d7f809a01926b7c0e90835357602783909aab044c34182d324820d4269dc67f0c6a49e269cc19703d11d9635a876501fa118c2084d31808e06c2693c22f0f0534963a180710a3a4d02685c22b1a15347617c92048e0f1d943834d118dce1d0a687c22b0349342e0a2918b0349)) (q (ReplayFast.packedGroup 6 0x2af2a31d465280d515ea2b8a6a8b7b16f42474a6ba892501c5355457a7be0544a32543f8062054c9ab4001806200040a9c6a3229d05460a9815127bd2aa6312943e82a7054c554826d04e22db2554c15300be088c10f9457153e022c5038aad03022aa433f92678272499c964545782a6017c10f822304ea022c5028aa3153a2a6433e92c90faa1b340a780f91301054e9ef815302a319a463f91d718160f5c0a884d082a750ec56841518c4a051a0a7c14f02a60542a2ac035229d4f8e1118df904424f8c6f351d9a3b245920aac6050f861b04099c13302aa04baa22c22304424544a0ac57b1c894f9e1ce8e3a82b7056c0a553dfa2ca47648b28271272f09f44875165a2ca2a228eccad104de24e28b2ca5d04ee24026eec4330ec52b4e3f0941514d64f9c48c4097872602fc128405f8cd219cc04b91d91bba017c56991c918fe05a48b28ba928fe4e5c0f482bd0a12476a9cbc493092219cc026824d27be4e5c0e451dba90209dca3d51658cd231fca374ad3a3b22b4c04b8ddd00be476c02d945522ca13245d4849309225164a22856d07260e64a3454559752124c248867303d209349ef856f03920be405c82bb02d203628edd1d915a6377402f8ba9271e15b412681e9283651a48b2839928b14596279916523b5513624984911e93478c7a454458406021c1ee543d892e125433987a9057a4afca1e82b89ef3513c13a8f2584ee24c2569c05f1bba476404b803b28de035406b8ad3098e132428481e51e4a51741f38f7895a751bc02f805b23b23774249849103d22b4ca2e81e90ada09341c9944d074251caa19c27504ee252aa14c27504ee254a9fac2111df54f3609e85d09ef347ec24b849328f228ea02fcddd23b219a402f9445289215b45d493e328fe51540e99459279a2a2202fcddd23b2025c334803b00be1f84a248f7901aa035ca1984c9289215b424993e315a6515ca0d9462a79b09d413883fd152d3c9601d8497092619dc79b8f391e5a084477d93a300f64f3417882f9005646f479280db1ca6167c8c993f50e55017e01d91c918fe017c3944f79812e47646ee8093290a3de45448ef583be074c77a4f7989264f8c569944d1ef2133c1d394569ef3513433486730c5213447b88f790bee50a2a42c03b0cee3cdc1088efb279a0192a41c68324a5520623a88db059a24b2a3fd2e71e6d51ee23a8b55059a26fa9c7d38f04ea09dc12f8922a8bb512c13a825f163142ae855909b0aee4262a00d40104da0b544ee5401930e0b4c54f445f88be11944f54f71a80209b41388bd69bbb025ca2e8f7106a651eca3093b697532ea46ee547d87ce47c2a3dc09728ba476401d81e7099219dc032804f279a2214a2b9463873251ca7b8d45d23b2518c0f394490ada13cc0a3941b0c4a51a47258f71073645961149164a8c74764a2e81e728921f84a318096a8f34afc9d1546383ce518aa30c493092248dc7a4cf4901b1494e0c29252a8bb4764a3c915128b251741d58e4aa8bb5184a2e849100b64764a3c915128b20e84a34839327ae19dca28818b104151e6a2e80d70cd251de241947598160f5c2685457a8ae3d4aa39cf0104223d72a38c079014d51768ec945d28de45441d083a728d2013c030803f28d751ac7a9546fa32a04a2960c03b0e524b02a36c04b08ad4feea349151073a4feca35c2291ba551a66ea82291eb9515677b82291b915066a2a827704be09c447f47e1a8321f8413a82771205518604b806728c2124c24894670ade0d4c05c80d90076019402783d107e9519e91b803b28bf02dc1a9945ea8c3019c04b91d9289202dca30944928cb02dc9d05463816e518606b803b28bf35fca19545d910a5164a2dc07b025151667b582291bad515e1088efea893512413a825f04e229d2a26d44d1ee95126a248a9f04b629eaa15c0590389015602a942aa2ff17548bf92a49bbb3c241078ddca89b0844783542984223c2aa10c0bb28414c4649c83ff16e92ea611482111b952b4e7b58885045209349c68dd691131a0c0c29310910b3dac1088f028e9f0d3439786028b4315b448f4521822604445d44073a89a01ca1f3c17128520942039c889171e11d444289bf16aa2dd433d81830672044495285d508f602b435c86c10e121d3c34987870f860aa41f380730a42168431a8ad30c055156a2a890704b2249aa2ac25d04de29eaa29c93904ba2c7aa28c05708960e52961c2fb05414afe95f817525854afe33b867302f64afc15f544f96da09cc49c544d88ea11ac4df544b96da096c58f538fa71e254412d8926a89309b412c8b34a83350643f089069dcb15dc8794ed59dca3b52a23c553125a236c23a87c19266175434084f708d60ff430187c10f4e15f429e893c9dcb15ec2bc8ee49dab3b542bb8ed2a88b31fc033544386be2bbaa20d2d9040550fe30e84d0a2eb45d40bd523f809a012c15f51d995a247641af8093247e50eaa1ec117054148fe28493f1247d50ee52e827b158d4fee7ba93fb1eb947668ec809303ce051ca1cc62523ad50de52e8265155d1bc637881b0a867019433b801b23e250cca055435848a296aa15c2b3038d476604981e70992501c0a3856d0c4a3dc42bc941b23b23d9c9ffc39b1ead3dc68ed942b1ee1024e9ff80931ee94ffe2bb93fea8670bfc2b35431956209ac488528da51a1d4291fcf370af2) (q (ReplayFast.packedGroup 6 0xfa62c383e8a13709cc4735083881210fa5d6c2d3058a2eb27f7c21f044a3762792cf251fde3f8ca27505b92323da27f7cf2515a13f9608984410d3204c2792cf251fc609d429d4f259fc63c9429d4fe380be124c2488ec394d615bc71dc0b71551308e340940c957b046420f4aa987b64e82535c18b01720f6c06c49e99fc60e747ed4949a23e43d248cd3af1e991106235811308810aa608882a888830dfc2e984408dd71ec43dd45a19ce2082c72f410789ee11ac0834541a71e23b448c940315dd06c65359449280e2bbc1308abc82a3264c4c682691339017e24c81b100be19a40a8909b18fd017e2a0849900be308c1108223092225242b693f91c761684a238e4c8a8316842488499036205444a4856d27f202dc02e805b0a82017c611820b0446072c24b84930cee035c375807b274646f42e8813d25be05ec075915f04462aa44f489f706fe4474888905b1d86445c8c483a7085643842679120955309d44ea89d907fa4e0a2d0c499036205444a4805f1846088411185a0929312640d8854118462aa40c4944d093206c4611854102a22aa43348c7f00be082c111894895532aa412f8275134d2aa64ee825b1359150624c81b102a2150484d8aa89bcf00e41bb4aa98922379c2b6849900be05440d88c23044608842a093f903ce2aa4a348e4c95530784a05805d0932125c24980d700f64e8c2e8813d257e2aa41744de78a82308c24c805f02a206c4111820b092612442b793fd1293079c249938d21063fc41d594751fdd15062a0849900be308c110820b044606c40a884911bce15b49fc89490b4312442b693f9016e090c0e584af099214240f2940b0b42062c02e8499092e124c33b866900f64e8c24185d1027a05ec8af84709bcf19a424c81b100be308c105822302a2124c248856f0172062c06c8483271a51e47e481e928fe1424a3d494983d20934375cff11fca0e847f545a19bce16843754541893206c42a08aa90a8212640d881511292426e0f390aea1074e347f549498a82308c24c805f02a206c40f3909b12920ba4a0580b700ba126424b8493288a035ca1093a322ba420a4a4cc230932017c110820b0446124ca428948a13712640f08150a11b02848ae50838cee19cc15f830302f525264a4938d1fe11506611849900be06c40a88493092219a43398c7f0a82142431781e9210615bc05c818b28f20362841c20b0446087c12683311fa91506611827504be126402f820b044606c40a8908303d215040f4866918fe52140c5848328f24542841c66918fe124426481e5287a521c2b693f923f6420c8468399213552262ea82cd0c05521e3348c7f092612442b78b37164a02e40c582cd01b24e347e4543d80ba126433982bd02de50f4249849128fe15baa42c27504be13dc59b547f8316017424c8497092219dc33486730172120ca268cd70ba245748c782bea8f3035402e805b0932125c24984910cee19cca3c856e9847308c56854798392335c2e8915d0576463e077817a99af02e466b50a1a31e1c7a554c18b0cd2120ca2683d71551308e24c81b102a2308c0c581e70cd24282a3bc465132d4e0e1bf9110a15f19a40c490a1a8ee5132611c49902a2308c28490ab184612640a885090cd207a40d88c7f158e423c0da898f058a2b0a847c269155d308e61190ab093219a40d88c7f27e1335e03c807d104251441fa4c238992131c3348499036231fc0a8805b0396017c257849103164fc461185790906420c85780390732453c84686e5072a110c39993832141308e24c81b10cd231fc84793f104d212640a881e50992072c02f84af0922308c2b693f919ad308e24c81b1031613240a881cb00be124c25784910ade0f7ca26909b20f64e341e88c22a11f19a424c81b118fe2b1a7e1cab505a62632611d08f1f86147403a8c22a2fb13741c44c238072308c8a74915826245f430045a1807200c471941b180be0544a3781b1122a15b4a2985a0922b017ca37891504460884a3c46eb9c7634c437581a2a8f31244a3c84c91c6639149fc83991c7551e6248915127f251a671d944787423912a0ac11f05792536237862e922b017c0a8946f0b432b440d8c91504ee097c2d081b106be2534284891504ee511c0d8494da88a24524a4d4151c9924560d8891503ce0d7a48ac1cb095e24544a48031183e1b7437286ef0dd21a942bb8579232a124c4a6856d04063fa4037821d04d602424a6c493092215bc9fc8243221e08747f4824d1a623e924a4c5770af2390a48ad1950396124c25789491c9a00c48a786e50d4a44dc48a80cb0ada4d5c1018ff0929306c427b835f05c611d2083c681020d06c629d8df9271e09342b6827504ee252412f82210446072c257849127f206c471d86e906fe1b744a6946922a2132471994738072068aa34c4f7074650a42378e4a985b1ba436e819e8363379c0d88e3a870730b436e4381803a01820d8c383070206c27f0cff11fc20e747f253e79c9a4f9c719546188ca1704302544785820b74a234541849a3fac2bd8ff0800b147c2a087970f3a1bbc3738005229d335e83d94610072335aa30cf8f210e34c626e8d30a7c714ec56853df82d2120a48ac40307fa24520a8d3df02a24f8c0c49460a8c71bfc36f914ea8af060419087cca7c7054402f9457039a4f8ca2b815127be518c577826128ca) (ReplayFast.packedGroup 6 0x62c33484832142216c2b5856d08de0e3c9458a1495ef19dc2cb4a15866201a48908a1515920ff41bf8eba942b2bac50a8b0915ee0c841fe8ea28a77428442d853b25170634978485b80be4284945885b03163c2c05b86692742120c04d8809281f503c238485b8ac615ac02f90a1251614340c58f0b016e19a455493a10906026c0508471281e00a4416885b020a03e476a540f8ada19cc900930d0ba14a2e945847528ee11d4235928a822b0454a0e528ba81e14ea220d28b0881503e850885708ea13dc340898f06be0b04487917f15854e5e428884f09590476229844f023a0e4a9b7c37106da113a56fd36f15bd49be0cd83710b6a12b242bc2dd24de1ea60da87a8900f201c40484ac90ab215442b84ac90b3216442d84aca62b0b1c5de50a1a1423faa957c03b00c94286850943a887f176c08a866f0ce61dc4385843ea517174c3b687b90c05473e2d48626a14342843348c7f0312519c1ae50a18ac64282888c3ff015a0fa2850ca5d272e2b427f5c56315a13c2e0cc8197281529be890898e8fdb457c22a443f887e4abc20382890b6d1fae3f687eb0959281614a85b6940350dc59c498b84c22ae24c4c91b04ce2afa442c9891109092698a824891f723ec50048fd922e098c532407380e629ba02fc05f22223fac50288fd0ac626c412c8f0b13153fae50288fd13413c2e2838590957b115455e844e954701fc1014a05940a23f402f856314fe141c888859094ff3c2c53f825b04b22a8a53fcb3904da29fa785cac114de09845794a058cd2017c8e788fd140a4c1422c8c7f255244442c8850705820c3c785825915193c2e5828df9943a4a2c5864a17a26643bc1ce910c940b017c2b188fd164526261118fea91fb473c02f8563092619a450b930508b228146fc825911fa13cc26385890a0a141c9f48989255231fc18782c1153a17044c243e9822a0fa26fcca0500be158c4d14a9da81e1812502c05f239e4c1450b856309263c2c47e84f3098e162428285071bf2428412c825b153219ec2e08a0527da2a740be938381f2499631a81390c96052e932814aa14337e422c93830cf61704a1e90a1281f088ca07543d94ea0b540aa80f9144550de59b85c11661428633d831f030a4284a115383966209b453c533fa84a11d2785c05f267e017c8e793050cd231fc9548a170ac6124c47e84f30b12141c23a8c0b08b24e0c12c943704460844a188f0aa86f0b0418794310c094e0e605845927053fae7f5820b1ed54e0e187938304460844a128f0b9e16377a9c1c2c1284a181633d93830c0950c62e08a86a84b170458d48fd91fa017aa11c31f05a61f32a07cddf04223c2e9c68f0aa7d34fa41368259134d4fa64bd825b13010fa61bf85db07d137e66fc826d04b22cda6fcca7d04b62a8250bc05f1bf2285a8c5c67f24a62c2e1908a0c942f017c50b856327d22c2c99f918aa7d3017c99f899e9617017c585933f8a0a23f2585c669239e31fc160805f260a4aa41878459142e286c5818b0b251705f407c9244a31729b45788261157d447e84c9087073a41ea871c0df2315285e50b8df900bd29a688f91070742438a50bd1cf00be158c888859109e6285c982845914d219ec99f899315d22844a11928aa67f19eca078261059e282c55c928b81f217040aa4a6992f2508c9f48a68942f017c888859109e6473c33492a918fe0624187848308b20b0433d94210c0a1eec3d8864b0c6a266c57f8a1701f20552534c67b12f228045328a6902fa03e4a30813925161f0a7d2d33f1f4950862e08acaa81f25e4130898c9f4b3da40e68fa4a67f076c99f51cf80be473c6fcc50711f92ea66fc8ba8a81b236412d88dea80f26341338992a7071bac3285369a6ca1802486c2f9040123f62a4859084df09bc47e890d04da0964491490d9226098448648fd84de23f447f825b120509be9b4826f04f2098c55a5369a6d209cc12e8a748b4303e42e085a0a3b7047c15f51cf80be473c2b18feca39f017c2b18ec2a223152402f4fed9fda09bc12c891e9fdb240412e8a709e4b3fb41228fa69d87243c52e8263155d23ee4778263141501ce48e82631581017e03989bf00be124c2488ec3280e09dc12f805f09961314792938311f619a403985390aa623a446c856d222223848ed88dd07fa473aa03c073131d473e4998459239d500e08a843ea70701cc02f849309224e0c13882771d8623529d7c3fd12654e0e039805f092612447619424a57f50842b35189947203e45be5121941a03e4565511d9216445e12f8277123d444616e8fe3836a07a2611ca2f01f22d4a1d9d43704e2097c538407387663f8c568945300be3c947f1856d0996131461188fb06be0ecc16e82c1095e154c5ba893907fe01ca870ce430bee391a6f5d0e11b9e082c6f550e18442083c77d50af841e374a611cfe300cd24ce27b940e87673f8c0338f2500be131426583b308ea23ee334867305c618a21d9cf2500be14e47f1835f05ba0b042a988fb0ada0ecc3d2c40307fa24ca2bec3991ea10ece23584f70d0215f461187a50baa1af439f87bd02660ecc302843315b609dc4a048fb88d613dc79291e7061e0d7c160868100be14e42a990af022217545de8c230f861eec20186c10f6204c40be88f9259223ea857d43104be09dc49047898c6a1e2284dc6c10f862ef22c3d09b13b9))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c12f853d284a44ec2bd8604823701cc02f856304e2046c3e089dd04e609b447389870ac6208c47e47c1823609c42b1856d00e6017c13a89df274e27541fe84f728861fac4f0415b863a03e40ad411b84e2158c039805f10be1f0408d88fd1ee11f0602f856300e609c43e0885f119e09b4169846b1292158c47e883f117e1b0c468494985a62ab455386c3140d233e2b18bd90ac62f5c33d88a9178a170446788fd83163c2c05b86692742026ca078482919f2f142359401153e13ec0aa80f91499217e2b187c104e2513c039485da6ca180a3e0c7c1016e017c2b1944300e609d4138885d149e217c5e3485d80be01cc13882750f8202dc2b1944310ba29445e4885f81f24e9ca228ed490bb017c1388563288601cc13a805f275201a42e5941d10ab17045b347c180e609dc13a893104e3158c3e089bf08ea01cc3e0885d00be19a463f85632886172c13882c10ada154c4be8857274e270c4dd846510a921763e08563137e1f04039827711b521669fd822127cd1f0623a87c10ac6017c9d388590ac60d7c16091e7231201a442e885710b521762b18073151213ec72d822128be00ec6e1485986be158c3e088590582216e5aa8a39171e2df4416c67b1059216642b91d8900f088c1108dc48f83201c33487c118fe0b0402f8563274e15b40398553288613dc23586810b9621545ac8a3d170204445de817d01f24d9242ac4f70a7a450c2e08b53275e2dca416c17d08d203e42e08436900f19a43e08feb00be158c9d3807304e215b4a218a85151a13dc1fe87eb8a7a44da3e0c7eb06be0b0403982770ada154c3e0892c8fd701cc2b1885702291d4607c8a868e7f084477e453ba5ce386a21fc819059a224a08dc8ad04ea233a08ad16504e24762039c05f00e651a408d850b0cd219cc29d81151a7218bc314843f095216ac2d48591155201a40b88175016603d42e8443f8abe15842ae8859100e4f4442a84ad08de0dc41b6802910ba0dfc416810510be03e408ec4091d7904564c7873f05c20b04945850b0ac2047408a84670ac2142c94582c105c21cfc08e811525c24c1430e843f030a04c48c586b90eda2b84584941f15f510fe56b8aeb087e1dec5088af3247a2bb208ad2e115ea2ba457e8adb030a118408a411d8abe158408e473f8abe15749cb453b8a7601cc08d928b26d90476334867308de473c08e46998ce64ec434a811f025f4ed493784568237263c39f94690abe15842ae80730a7619a4339812f18fe1fac2339305031611bc3e9851510b60e3c08d87510d3250bc1678ad68d331a641308ae715ae0dfc0d48f8c8ea3298452d8a5f14c60b147c682451f81046e15e817502364abc9d0412f825e1d4234cc113156a2adc5588185022b176c098869902291d4629d8a5d155e0984563412f8e7e51a40398acb08ce4aa418782df05824c142378add1bf244840978acd141a2b3c35c877724791cfe29d8ec2875b0dfc089846716ee1d4435e873f0ee204ac1d68429087923ee26f851091df007c1c9485b95d6299c1308aba8f9b29a44a4472f83020c843e6872f132901ce039898e888304e4349407380e611d21d9c49d094615ba183c6830881056e0be815b069901ce03983b30abe157429d805f0cde0c1a421c1e7155216423f5c98b14c91dae5748ab904ce245a183d3e5066201a489085cb28423aa474d8ac5060e0ba21d9c3b315de286442d8b0108d22c44361c0f9030a0c843e6815b8e421c9435e86cd02b501ce0c6946908d6157c2ae91e706be0d141d9853b00d244842e59421065e01cc17880c70a2a39c436181cb050e1bf437791f31d9a0f446e381ed03c2091473446c38fa6511ca1a8e6880e750842e5912100d251a41af82c10a7601cc16e876b11de287450781830d851dae6348c6d0ac205f43b5891d15822b840558111025a1ae4349813916191dae0be867b086e244456c83ff1dad1b0e33d8437822217549b44073a3ce0cbca1085cb224251a4187835f058214ec337867305d623ec47e807302fa19ec971944d0fd60a542db8407086e1dac36786c302b51fae2af855d0a76017c3f58843219d51a61d98ad0a8cf05a4229544d86e20db4650885c860f0c1c9cb53e185760ae408d81c4860f0a5418393e10611262e4c58ae8a88f397c0e68e68a80f05d406c53f78cde19cc14a93f7057d2626a0388d6909b262457848439086213247ec8fd15710ece4c7853b0766423aa22c18b15ee01049d04a1588de4aea2e4c4a50add0ece2e48a150a764bd41d953f782de0c322e4ca150ae214ec02f86770cd2172424e84a3095212ac2b780b9288a06c40c5848301b2143466b8a6b0ba245c476a93f701f24282a22c475142a06243348c7f0906302ca2245c988ea017c2e4944580be15c4a21912100d25074a10d42115a950762b88ee90aee5072a21c5250aa150f60cb819b057150ee297938c82b7056c096543788f248f431a87790fb1507677393a789be1432885c2691415428655c826915d1423e8478ac69fd70b7463f4fe58162491a75bc569274d285629d911c88c7118c4ccc1831fc9265633d85c10c01216e16082d3288514ee29d8fea90133b742108eb68a77216c85086690a76062c50a84830ad615b42378995132e0e3c4cc83fd0ada26541bf880903163c2c05b86772742026c4cd85d108124b7c8854a158a76) (ReplayFast.packedGroup 6 0x277e421846b113926be8d1918c935b09fc340917f1649265604c8949923e24e4499c269126119462c4865091b3277c13389ae9087210c46c8bd704ce2d1a46cd1492429210e4218962913b22749c288df04d2236244ec9dd11ce099c4d64843a292254a40ac5d50e9d1f062cf93748b931c7c15f409981322d5c05a4515887e0b1c40a44a7a11246dc85242af915a0b1444e426da12e41fc1cc908881332524292805d00b602d4334818b0a2a3fac53583b304da129c2b784e901321724499818b055e210c11d87c125f60a4c195493389d2289497c45158a2a26fc05a894901464ff449985150a7219a42a98475285a11644d993af137124ce3348855858231fc8fd4515929214542e4c52514d6172228ac5151292017402d86690ce6078453593b504da129c554817525f650b423882bf01e632823e0c6770ce60afc0bd8a1d2585026602e809901aa45744ca451588ea1454a3d885a8a2b11d405a89490ca2016c08d8a2727fa129c13683b3031614e402e81cb0cd2154c28a91df18fe0c9411a91ed0582288c55492fb285a01a406d84590f8228d450f83fd10a91f0649983fd16a22de44168b728a2b11d44a4865105d247ec0348a29275209a428a87c1143d28a674c857b1d25289e11c91e705d207a2512c1751551288e14e829b076602e450e49958cee19cc15f80ef02f524ce27b8f69126626547694a1d8cee27e6075918e929302d4334894913f2477c0c48325047e1c7c33b88cf13aa489a4fcc94927fa02d402e824113f20caa503c13f279927e613688030ce608fc29781f705f227e42e44a01817203624fcc1e105d2457415f49f18d0a0d324f0c2bb03c20afa4eac083119d17262e4856f09d207a24d3c039006a3aca4cac035227230f483040ef833603bc2e844a78942129c2b7498b8d060d324a4c0a301690e5e27383969257432c2bb90c8908749ec42188ce925316ac14f492581720fd247ec27116d91456134851490ab3c9442a8a3c8e9f1a0c3a748f18302259a470cbad23dd117e22f846108d6119c5f3445f88be27c422d89f8919f14bc103485f85423672421c023054120ae9d882968fdb4dbc3f6480b90ee11d416988109007066411f4651898a4e9a2e4c6770cde19a49e293a7092615ba28aca1f06422c8a138ca3906262d7a136c49f0b91046e33b866f0cd2046a03bc07900ee05ea12ec0530725056e2978202825f020c0bd411ba432072205ac11b025e02d44d1807304be26fa05ac12f04ba046c039805f0cd2157c2ae80b527d2062463f87d30a2a0bac0ad826d219e4fdc19792a884db202c12c880282b7203412c8804816b01cc08d812f016a26dc12d89a2816b017c08d825d031215749828515016a11c2097c12f00e6056c12c826d151204bc039826d0236512c23a866904ba31fc1608feb025e09b442d412f84e211d205ac66918fe4aa419788430aba157c2b0866f0ce605c40ba80b5025e0c322d0c11f24de0afa154d3d51e820834781427184e201cc0ad825904ba046c2d08a3d0cf64c1422c866918fe4aa460581890aba145418782c100e6017c337832f10aa217c29c86510fa21c2c1548aa902e20c32154c19b05120aa451792d7052a20ac867485f8b2213cc54e48558b8228da2d0c27100e6056c12d8a3284e309740c5811b0aba14542b0807302b609643348271255201a418785a1151a3fac5c0817d067603e45bc8b8b16b211ec0588139022246aa2d0d3050cd231fc605856100e609642d08b7b0cd2154c42a8a871fd62d4a42ac635027211dc33d817d067604442ea878b194e2dca138c07302b6096c5b8807302b6096c13883310b964ea403488551d511fae166882c8c9750f4448427186462dc20adc15b023609b4514815b04da046c5a4815b04da046c59e8073064609b408d815b168e19ec0be80f90b8249945a1415b84e209740ad811b14564aa4187866918fe0b0459f817d01f24c1422c9245168909c612e815b260a1164954830f0cd231fc16081890236017c3f58a2d144a289c33d85c10c6a192c3e887bd132a175451092d704e11fae12e815b2552046c18787c182fa2c8c99f8b1b163a19ec9c1415b82b611d238fc169280d056e0ad811b00e628b45118a25144e19ec0c2831f2846170431a8d9882b7097408d8073260a116438f8b3916821a0c169815a8e3f05f433d83230fd62cc459d942302721c9438f86cd0f621f040a647eb8cf605f407c85c10f124994599478985a6217a12ec8cf0fd601cc12e825f11ce1584470847b04b22354474833b023620fc2a988eb0cf60d7c96b82c111ba175447191d708b226543c488e4919f046c3f589a2907f503412e8273134d110622086b88fd7046c41f87eb08e920fe039882f107e097412d89550cf623dc191817d129603e42e09265129d20fe039882f107e248c49582d311e2249442fc4690d8520fe0398273163120be417892904e62cda417c25d04b6254a3f5c35f0582046c039882f04ba1fac418c93d125a24d441688f2905f046c1af80730fd60b04411cb23162a287c4168b1a8fd70b747f647c184524b22302c2cd162909c62af855d106220bc19784ad0a2a1f4c9fb426d88ea09b4039825f023609d459c8b311402288c599817d064603e48fb8139029509b623591e7061e19a408d911d18fe0b0402f8571288601cc12f91d71816)) (q (ReplayFast.packedGroup 6 0x13bca154b2b885633323b2c0df0ec91b2e20186ca9653401c7fd839d1ff92c9e027946c963b3e1c0e78f1e961b00ec38f49a98b1226a2584c1d11efd2bf627384ac95f7208c2fc85fb20a12bde00a801d00c9299e8a98a6722aa085470548cb943e10b42178e82918f231c4658409117d16862d0918c95eb2bd486c83a321e12bd61d4839b221d29a67d28a6895db005c00f806495d743441d390b495bb013c9da4acf87360ea41d2910e958b1f8c733842f08423b7a55dcf451c5208547e94ab7807a2bda556c399074e4302553c4e707d64fe2513c04d144d2a7610a8fce94ef10ac7184a6594ee299253cd14108523b9a53bc213045637ba4efc0370072395a436c9df10da411a536c2150ec529ae130827b167929a678c903f03a23e0a0e1c4e903851bd629186f50f8d29864c3898104d225ea4bcca6112f20b4c5364a67a2a6085c8aa45838b0649423d6c1851aa9160e3d6858280eb01d49a74a659dfe08646e94a6394f22a641348aa694bf12fc7bb4a5b9d1e3a6c2138e94949f13048294a2f897612d47ba4a2b896e12f42619104944f13a40e24a25a36a130426190269447288c21984292145288e842842b20f9288682684331cf9287e8139021086239da50ec04122c1277e823842b0866407a4ebc40901f23b3a4eac25b14ed26b682082171f6926a626f8999898a14424cacfb9202a084c78f498ba0461d8c78f497f849a056a325c19b0c95259e1178580902b16d440a4955897a068a4a3d45904463914110945891ef3c641178e0491eb23dc47a493f9e3e3ee410b904e92672ea403949239f62085c78949219e2a085c7d94869924221a481183992059248680e9029073a40fa47bd1451f76084c79048f59f5e405c10b8f1091d32b7c4c948e195be45bc4cf48dda23e0e9c1d09078886f0b3421b48d9858e0b4c4e5443f89ee1612144c43f0511233e8159049073a4082438c4b70a9514563428350887f1454169843e90df04e409b8b968b071a142c1486da35e39ea434c3a1074e406a42dc1850255208e80290490bee4132409c2d3058e204a405c09b2119152e10a943e860f028c1ee42f58c6e04dc0a5c14b0c990abe05193a085130abc41340a58cee14bc10389d500fe05ea04ec28905e9026618380b50a9a0c1c40591e7016a0c9404c809d0a9602d404e880301320c1c2b092d723ce0c940c680a50cee475c2e5823f13aa233c03f801b004600940bd93bf088e04822a5c54b1045202e405885b1346099c4db485b8132236c405c307016a202c3c2854d03ce1642052c29b00460292411c23f232a233a405c80b013223cc5198267143d202e183885b101611d4411856116ca0ffc03485cb27522d9c2e08ed690b711d4411880b04ce1e2458d482390162dc41338b22901711d404c880b104624c2418c54d1005208e3c489349017026449e41b3808e06ca0aac4f702a91ff616e835e8f7b00f40728104814b0a6c00e80a4813b0c1c04e87b701691ab60c2817d11ed0c1e35683070f7a11d435687f506be0b74411885a8feb0b041af47bd945a1ab604c8475132a0d7c16e88db06be0b04418464b943a00aa2aec03b273502760f3835f0139118e35680cc860f268c13589be814b031450e409d860e19cc05a81e70c964ec4283943d0132137c052855d08c6202c04e44638f7a118c23587fd04ce26a2231c561016a118c3fa88191146266444f47f58ce650f404e44638ac219cca1e846301391ef6339943d016a1fd404e4307945a02960f386730c964ec42798099132a141c2ae87e90ac219cca1e80b50f7a0c1c04ed0cf287a02740528296902b03cc20f47e988ea24c416988da8c97137c04c88690c961ef43f487fd8ffa11ac4eb47fd88b2158433988d910de11848ca803b27f21fb45e747e984ce1fa423589a88fd3237446c47bd8f7a11ac51247bd91d2119c4ad464b8f7a079c8fd88690a0e1fa423a84f3013202d4470808b014a192c4db47bd8fd211d427987bd11e91fa604c8931013211d427987fd11a61fa440a4869a3f613cc04c889d13be210c438886912a224cc4914869928a2482231c267101a21a443682d308c523d62798267030e26a44b389a5136220b6190874f8baa0b1c3a7464b83061584339882d0cf625fc8bf864b173628fc5cf90cf07fe4c345ce810501f23a4a416c183174a2ce44168bbe8f7b11ac13388f505a6251451083210f7923d61698945165923761338a2b16562d2c16281110cfe0c845139252902b237c4a0881511b91fa649f846b128a251c47a83210fd125160c2868302224c543e186c102612386010869890e321c423588e1135a09ac51148e188d609fc133868322fe2ca2438c2d3059a21c44704943808e45f234cc03b00c1157626f85070aba158434c49219242250a4a0c941269624fe16982cd127d25064a988e9058a2512438c26b164920b695280ab07fe49223fec93d064223ca3dec1870d06099c4c5874f0e4217543de8b2d28c22c9a3f4c7e90d0606144c5874f0e4217543de894128c2251a3fac8ad04ce21c23f4c93f12aa252c41688f6860f1fe43fa87f30ffa0c1c3f4486f9156099c437492184d22482411c26b1046268a516ccbb04fe09ac58c4a2397b2288c5d049ad935a2cd24ebc46513ad26a623289a8945309148ee4a2788ce2cfa512c46511c5288e952867b2135) (ReplayFast.packedGroup 6 0x16741b4847708f214741dd874d0e921d2c373869b07821054215800d0006036c36c84f512aa04146214c338922325c67a8d0107761e3c3cb91c307ae308499e8c329a0335dc99e8d5a8a7f14741dd91690a7d33d66b983bb0f1e1e5c8e183d7185d325e6438c97267a324a660c5e10c4d3156693916118c9300e9bd8ce480ef01dc3ac43bd88f611dc1de43c188ee11e42ce840c80ef126424b84af092211dc23c83c118aa0e9c1d28399180636846b393f928a2013c99d84431b2e109c2ce840d0d361cc467a80b906ee464c016803318ca30dc03b8cc099eb0184016837698ab0f04248847708f2353c1d083ab1a7a352c027933b088635242ce8c5500ce01840e5802d007a314c641842b081a4d243bf4c558782353c1d08d3d0756352c248933b088635242ce847b018e33942bd8c550ebe1d5c2024c5588ee11e420a80db01be4b6c6294bff81ae20821e0c4c50782354c62a86dd0dca1e3c3ad83bb1a822ffc1e88c1c97ff11ec66d8bff0809336e0658ce498ab13146a98c8318aa1e0c0348c5299470f446a04c3f807a167423b8479187e1b743ae8c6d882a036c0824c3f807a30fc59b407780ee035c34c4c5584463392606c07b00552ffe2bc8ce48f93124499e43c1892a0e941cc8ca30782358c64b941b00721cb46ca87c92326467c63147c9809e126424b872b0e6a1e3c37383bb1aee0fb43e48c63007a03a41e2802a8f93300424c84971a4e1e0c6198209007601f439492ec8e5b11dc23c87c8878311dc23c83c1190e00e43968d610f93109c2ce8c6d0f911cb601c84950e5a308411787630866467c62a472d8e5a1f24395878f07760f446ad472d8866287462a43c18932125c248941b26765144027844307822ffc649872d0866317c01e8061017211fc9fe807723751cb601c84912676110c02787c90e6a1cb43738757181a30bc59b8d270396483462f4c0d8076018423d80c7080a15e467a43c1809e126424b84af08ee11e4213859d081a1a6c1e0873106ee464c8fa802d0072310c6068543191601f41f68061198300ac06b917099471314257849108ee11e46b58c9f1b4a4cec01c84431b36109c2ce837718db484c20643bb88f611dc28e83ba987f072c032486583ba4f3a1dec07107791d664328c6d0eb2355c01b83a7074a0e646d88da91ada138c99d84431b3e10a462e869b0e620ddc2618ca28eb31d641eb8c3e8eb32194636803f25ca36d423d847708f200bc98e91631b6212442578ca307420eac2ba822f1ada36a4027933b0886367c06f80630d36105424692e907921e5c9af8d8080c711ec3718759229e10140e580c700c5317623b847901be103a432c8651aae317498b8db098bb317443293291aad317662e8d8110ca355c23d8477099a328c6da851d07761e3c3cb8b451a01317643283c91aad3016074802a90cb34044328c3f0196328c1108039098611ec1cc8d6d2672072c8a786e50d4a1d6c048840500e215e46c083cf1b692196680803d180a0e9c6d883a5073236a46b6933906da013ca0d84e328a24cec0f281e700c202e45998cc122d634a406b8cd7237a45c40bd8cdb0ba203bc1228865054e3452147c5a3051d07b611282f3048a07b237ac4c318b9064e0c986f49fdb0d042f186789fd711ac8bf4fc18ac62d2a7ddc46b29113e4e02c8f929f73141427f84ac9f6717843144faf84b2096c541405180a207227c9c4ef07253e1e2f484549ee30c049654e318ac6043471882529e4b126c24985129dd74a6414e4edf89824caa76ac88f1cfa21f2761d17502193aa61298255017e071a74dc01b0176071c0864e7d8b8211d273dc5b10b5a19e272dc5e50cf216c422b4e1b8ac61a3c70d8594850708849bd81db0dc21c041414e318176081270dc35f238a4eda6fcd20b09c6097402c810c9b8b518c1414dc38b4e169433c4dab82fe0c8c046814c9b3b1a1c3184d239a4605ea6ccc4c50a190d462ef85dd095904c61a881610e421af40984ca7830e329a6aac30f23cd333684f90a9084e41fa65dc17507f132de681918719b1329e92780d098d31584627c68d0b292c763458c7e8263060c0984b0981160a2a53dc5e108a9241e021923491ff23fc53d890704ce2a7a0ebcb09163a07740eb8eea94eb14a41e34a2d89d619e24a4d3c50a19240e516894891ff240c13f826911fd240e53a826b12052a86987802b1db2013412b49099542242413f8aaa987b07340ec8f928f4b1e949884c1f910e222c900443f8d0210fa5a0cb411da52f9e263850d093a48ca53cc5a90831245e48b8a7904fe09cc5804917922e252a4acc96304e62c3a48bc95904ea245a53ccae928662f12510ca79220d287e578942917ad232e4658a21143d23be25088ee979f497c0694bbf893a09725dec491093615425d6c0630092013c1fc4b09a00e2c247874b978aaa4442029c39500a60fda5bccce31b5633e25bbc2c5189d2d5e29385508df7452c8084247848e4a743aa86fa96a31a242414b4b8a162d2634385948203130c21480df242103ee080800301f52d1e2718510968b14741118cb69687137c9bb4b419d5e0e7475d4afd86da2bf259fcf1f1e322cf61d08f149677382410a8fb891bb447c46e90810732422a53eca7d04d22a82533cba914cd28be2618a2e8d5b060c3564b398ab62dda59bc4bd183d2cce2f69414965b))) (q (q (ReplayFast.packedGroup 6 0x17840068453083e005494185610102142c5d64481899610d6263858c87db17c400683ed086a133c1e49323078110d61f6836902d6120c22c85f1018202e40bc8175001a16e43308657090213cc2fe87c30ed210d41cc93c70d324edc5998c211a3633a48e480cb128110d626385b9086a101c03084570782005c33685a50bd201dc8bd8948890312041f6c3690be2030405c8179001a0fc41f68dc323da171c267869907b912be5c6925889031d2c1d386d886d30da41c6c46f0717172c0064369801a0e2c33983690b524f7c22943698ce64dbc2b2800d157a0e341b484cf22c6005c57e4369801a12bc1b48eb6871700341fb83f9075e0e2c1c68481095e0da41b784de895f005ca16806089030dbc2679163002e137a03bc36f099601da1d7cdc30b5216940bb845286d3131c040c0811a960eac6a74081874e0e946d04063859a3faa006c08108ee057c0ac816308f2475c0068bcb17ea27d452a8be508ce03e419087a324b10036240808100c600343ac853f0d7e0db436383690716295c257850d260615840b483f708a60f0c1e283c90cda14a41d780170e891b1e5a885e128cd14fe3de80810902114c0b484830d1a19a45a88175089e00343ac86c707160fdc28683c90a7d1ef6040847b08ee199c339848302d61ef41fb8bda8f7b02042408667090605a4228836d0bd217842f2800d0eb211dc36388bb09bd1afe8eb847b08ee1afc0b4816b08aa29ec33983f917b62eec5f089e714a603e423487bc8d7f2d4424186670cd2115465d86c68a7f0204031853e8903295c0408063001a1d64240942d260a062c334866b0d124b7c363841f23d212741e4850d0a7f36841d28d4e8903295c040800d08f611dc240848302da1afc29f89e714a62f6c23380f92662318a29fc5610a7d1afe35f8081090211dc23c8b2b11ca2fc42f092fd276e189a472c08123ae11dc23c840312c225744a788f911ca178423392fd05821b0a35fc0810902120c0b68a57001a1d6423b86c70d7e100c29f856113f914fe1b88e7b07f20fdc20c841f07160f0c01384ac8903295c0408063001a1d6423b86690cd61a24240868d0d8e1afc96f83f907ee100c20d838b17d2143429f4a5781021d6423b816b16a2120c34686c701721afc20189fd97d22fdc2e08bf88d8f11ec23b836917b51afe4ab895f0b82258229fcda1079210b46a744df878612b21d7c3af1a9210cc62f43af884e0eba257cd97084e10ac25743c187e60fd4339817508ad0ebe2158c528103020423b84791705020626f875908b202042378b7f06d247a41f9837d088614fc031875908ee057c0ac816317f627f452b895f01f2100c5fb812b0d761afc363874124b205241d7864523fa0dcc2a683c089bf1d640068063010211bc5bf847709be11fc1b485610a7e2fdc4fe8a57080603e44af8c6501722ada29fc75908ee17045c5436988f611dc1b444df88f611dc9d3865109be15c42b085630a2602646768cfd097214fc2e08be096ff11dc5bd4b2b92ae100c5f4485d8ac20fda3dec2d30cc205640b1865710b91d2e6b383991a9d1cee05c83f8895f353c9948c64888f39ec20c408188f611dc23c808107a20f3c5ef847d088e2fc420193fd12b9111e23b847908f645ec5ef43ef86b62f2a1e0cd53084e366a040c3c901020f3c6a983d1183a0f040318d4f001a11ec23c846f0a1a051c26984e309ca072c69e8cad008e0e2439d8c830dce2cda1e0c08100c60f246a784af001a11bc1e0851307de158c04c8ce487df11f45bf43c189c6140496c806723a60f1a040c4af00c6003423f808102e202141e3846f07320f041fc8b2b1acd0f0623b875908de12bc23f8081010a0f3c1e3845900c60034221838b07de01a44f68beb0e960f0428682d325aa2f0a1f7c433084e1ef462f43c18cc205640b1865723010206257875908f611dc1e0844707de0f1c5ed8013010210cc8b08bfd02f50fbe1e0844307de05e433b83f887df0f04223817b10420fbc060847d1cf6107c00a8060878301a41e04b2b8ac24e9a1e0c759097e0f44595842707821a6c398919306ee00cc6044b2b879e0f443ac8c5f185e366c8c987350dce349c649475788f611dc5ed474b80c61d646cb8c65084e0f0434d8b928e8b1d14294915f020a115c07384e30b6e12b23a2c017004e0412294c4e10bca12b2257c75908f611dc1e1846f17b60da65f085c117c5018e1b4874b0a520e9c0318c1d194615d423d83bb0e8a1d5c202804f007646e2031c3690e9612bc3ac8529074e320c1d3804f1656314c61f806296572cac027857508f6349c372875b23721012595c3a70aea11ec01e8c531a4e1b943ad8cdb0809255601f92908e970e9c00683a106f634f2294c3690a520e9c6a9452987b614a2031c0631a9114a61b483cf074e30746a083bd0a521d3236cc3a11a7914a63738c03190513d601e9290895f0da41d583a71a950de6021916286d300341bd40778a5212b2031d33d0886127420c400d8eb201dc00684cd193e13246d683d7079230ec6be83bd0e9a1b9c9bd8cfc801b13240068c9b06f20f246bd83bb0e9a1d24373869b00c6365c1eb8c55186d018e23b84790b3a0f0420a842b01b60414632400d895e11dc23c83a1075615d41e48c330b3a0de40068c8b1ab635dc02783d7184a08bc0188b2b00c6315c34d8c6c801b) (ReplayFast.packedGroup 6 0x1b2466982f3042630e49978d9282ef369c64a81731a1a06b46d18109067e0d0c0ce817718621b246698b4d1a660bcc1164177867e0cf40bb821b084e364c07481731a1a00e40d68da3067e0d0c32886dd0dde07b4669852b0356081a0f6c10903da33da10dc21b035a368c32b8a6d19a5067664a81731a1a130c1b9833f067a3184145843301ba342c0bbc32b1a6505ce1518d931a86369c2ce842706e617cc01c84c302ee0cfc0bc816d02e60d041a1833d257a0a7414d8c610946036c0118b5316ce081c3d78cd31a4608540ce421b9a6608ac3b141ad867e0d040d68da7043632d4686422d98822c5a10dcc95045a334c25d80390436022c1b9828b035a369c10b93811a660bcc199421b845a334c6188c9504360a369c08d328437086c37786dd0e8508b61168039192908b69c08d3306860cfc9a98d75035a369c25d822d051a30c464a809580e208c428e87430cb61b94352809506360cce98d8c391b250a361a1833f26a635d428e81091f3232541048cf7039a14dc2bc8d84845b4e046998343067e4d4c6ba837318c22c2425d8c31046201c40a280950d4a1b940d28c94835b12ec1b181090322300419f833306861e642138d93054634342cf8c95007208b469981ad19a64d4c5ae8d751862147403886f10e8608bc32d86dd0dca1904321878f091e1a9466c84dd09b6136404880ad24c506b664a80390f3210cc63084271b2603a41518d0d0b3e12ec1b181090322147c10b81a50dba1bbc381848f035a4e740058c4103dd06b608481ad043a294a116cc9500721e642138d93054634342cf84bb06c604240c8833f06861914116869d0dba1b8438191b122e635d49aa8cd30a3e0bcc146848f035a2cba529d14718611e663cc8cd314a630c48fa8a550e6906be38181910b3e0374247800f035e4e7252ac6e70e863252529cf9904121d8c64a47998f323252511c5e70cf127f624e84950a2527d6346854d0b25258605b93a10d1a0f6c2c9495f84fe10042c1495d816e0aba4abc11f0bda1a5415f81b505dd253e2ce80df18dd19462608d0e80fb062c03e91e90cd219dc2b48cd72859055e0f2865104ad034e01e8c04819f033c0ab80d292930ce408886d4869f19fc09c834e92830bbc15e49158d1e0d6247ccbbd23c123a60c486f691cb1a3c63f48e1864a479a0e1c1c3240e165245dc491093a173a404c1ff0f8701fc097428d8b3e0bcc14647bd8bc618ba378c4bd0de11e8e5118a5a8f3750c4546428f81c20a3a3b7c673144e0af23b4d0b721660e8485843e987fa15541f447598a061424256475789421264286453f8a7e23a23a5c4c3096e42023a2c4b514bd1cbe83f909f08523a5a378c031045e349236cc49b0926143a35fc49b092614322c6c341022e463c133c5e305750676215932d1dbd023e0ce8ce304ce16340478d510cee19ac1a18d4d0b1e15dc58f419d8d7e06740f386d8833b099c0ce85f31a0a338c2c6810906820d0c68b82a716291b661338ce30b1a0d0c538419d84ce06740478b208d7f338c08481cd1901198625e8365166d197659b80310f361b92133cce30212067464081cd0412023c6a88343067e4d4c69f851d26f214da0cec08f067e06749028f9907b906760478d5119c633242c682110cb9023e67183430cc2023c65f8cc90b1a0834557408f8cc2338c19f83430d7e16342958237040e306c6408031004604240e68209033a1b7437286a50de23414388808e8357004c081408f86860cfc2c693531a7e01c41b38209021206441a0833d18a2051406e808f001e099c0d58a3e8d7f32041048661067e0d0c35f8cc926a614ac11b8d3f040e306c03886d88de30cfc1a0829a8db3306c671833f06862c5c08481cd0062067436c80c723291b6637087010dca1a941408313011d1afe187833f068607ac11d808b0be634141798b168cc34e04695465d86862aba32bc235197d17f633b817907ed163608482451991159634385928a7f0d1447044af8c32492a242c4851dc24404214913c890b2024217842521f512062408e8b084e3a1a240c4330852419a220c06f0882121c24286f103dd11068a783830dba122c37781ee87070e0c8a743ef8d1e163a1c6c7790edd057e220812c8103433c2ca400d88f2195c0b1815902be11dc23d865d0cc200342dc808107de11645ef875708de279c5f08a53071a0b4c5dd84af17c510d6271838e87df0034040865d08f611dc0af81590cae2f6c8eb8bbb0b722f8c52983ef13cd0e3607c846926d10e2e0f2814686d306241ab408181021a241c5408181020da423b847917c902061b4800d08ee0e34063808108de2cac29f833d086902061c6848302d2031c1b4800d08ee2cac2b083af090202042e3438d86d211dc1c6942d12ad14fe23b846f17d627b422c800d0b7219840ac81630cae2f0c169891489bf0b1c3974369801a0da42f885ca895f03e42579369061e0b041ad43ef864212ba1f6c4e326750da61b4847708f22fcc4fa846707de50b452a895d01f2100c1f68c6317e2142c90e43ef88ee0da423c89f5001a16e432e815f02b2195c30e8a5517ea12bc187832107dd0fb61b4800d0b72197423b815f02b2195c23c840317e215842c68a5517ea15342578323160d0da6006847706d205ac0bc80b907da120c237895f08062fdc21ac5611b8647b421a85c68103)) (q (ReplayFast.packedGroup 6 0x301c3ea848510fe0e142058818801f0dac1b0836d21ba0dbc873837121ee3d3c3f99103001e0dac01486d51d65003e2ce84c1031e00d43c180df0dba1b9c3ae841108260e141c386db0772003a40cc18f097a147497981a48fe712a424b85ce8ecb130c6d7475396622c22379c0290dab006408246cf86de0dc489584291d95110601884408d9b0c3c1a3811d0cc71a2c1ac464f8986453a0d9c4dd0365154e1b583711cce440c239cee3085244fa0b9c27302e5075e3b281d6823b0474457443b88b22b1208ec839023a05f440c411d9726229409c811d115a19ec366887710ce0cec2a984770cc610ec36a864f08e6228a327c36d06e2328444981111031154e43b886706da0dbc2a9855b07e6227a239c113103110ee43b886706da0dbc05580b10fe6249444f411d90ee219c1b6836f023a22a45d688a31142229421d923d0fe61df43a989251fca227a21dc13908ee05fc43b88670156155c33e833b06da0dbc1b8923d081250dc3be87790d9e1b4c37c8753063610ec8f293a522120c8c379411d90ee219c19d836b06da0dbc1b88b8d113e206423d80b102fa04743f98473114a0f744508139011603e40a486c50eee1a4c91e81110c9d047640c8b8d113e00a400c836d06e24c1423788a1020a229445180f906fe04725c6c36d06de2e3243bc781179e21da4b0c56312c12f3e92a835f17ae02dc5e781e104ad2f5e05b8bcf04ae00646bf4bcf8312158c24b8bc325e202d49d3836b06da21a25e1c01910a7008403247818042006403046cf8f021b3c5e147d58bc24dba366c36d06e217542e9864f912632844514473915e229431a883902722284014836b003214e42a683db10a60c8c0468dab0d8a1b343bb87d508e6193c082842b084e36f25e1d25910312eb62f0846f26dd0fee2b683fa972718d445243fb86da0dbc06183fa971b15841f94b8b912e328445c4b8385be178c15d8169239916c62d8841896ff013c9574b31864232c2584ccab196129864e092b71ab90206040804f14c22c240334b17802a004c0a04b09962e3e4a575caeb218d2b4e95b93b504ad2a7e1e783f694fb08d41984a61a56e4ed412b80b700cd0206040806693eb164c2ca84e32449254e27585ed2675020602792af27fa27d4027839309d612742488d5d161202d45768af716622cb41b6808112a60cf434891e706be19e417581ed05fa0a824fac04f15da4abc5988b0906fa0db45c18b8b16fe4ff41c993b5092212740408a6114fa11ac4fa8a97171a2a7a040c68d010127d64fa8ad297172c245968b8a971b13dc1fe928d16712e0e5848b2d17062e2e19e8af7009e4abc34891e706be4ff41928d5d276a0bac9d581ec970729c45bfcb3116122cb41778764969b43bc89a84331da12cd676b842922612aae05c82ae94fb29f45554b319612051c2718afd0a261a348ad4b2f89d6178499d47998a660c0410347658eca3bd43cc4b2b809e4b723d7cb2b039a1eba595cde503b63722590c4e3043a4cea584cb09162f013c95793fc96132124583c46f1ab92bf62b08adc90972b4c541484983162d42422c84b108a09a44244ad3951209a45384ab78a4a149c33c495383622b4c05a82f28b4317b42d048d5956e254a13dc8d504fa09ec46f495396da254c49c4abd950e09f449a4ab7956e24c413e8a82956f09ec13f8900955f153c2a384ac951b092c953935a930f46244df427984f2261a536c5250a564932535cf430442389a52dcf7106aa19e2079c1ed01e646324c0cb55137e0b145b6427991ce09e44ee48d591aa260413f8986945f046452d462f8ce619a43174a2b945628bc7a984b11ea1287e50f857b1dc9287e87885792209258e7b785f71ee5254e13c8a88921324244b1827d04f6254a4b1c96304f22f5a4acca1f12b250a463d492ba29624aa211d07d08464212004c211001107be0cc804f06da00ec6064009848a147c9d6800903dd297e52f81d503b63bda52fcf75039a3eaa52dc5e108a5295e5358b3104ca2f1252ac6870101249e107892694a7095c086895180be510a493c03310b914de295853690bb032c9ab47df846a145a3e7c7cf1de207547a847cf83b607347ce47af83aa376a131c7cf0f5e098c13089508f5f249c13c8b348f331d9477681d51e691d960ed8c3c8de33cd42fa8f388d3b158c04c465b848201ec11e46518ce616522f9c4250ec914de9ad820100fe095a26dc52b046e154226cd1a91fe90cce821903d085a4072179c0b704ad0a6e05c885c851b04445a7422d8a5608dc9d1421d8d1211bca16421b861e086c10f93ee84371f7c790822b1c1507b62f691da835b127424a850c835701340f28064833b16a420f4177836a095a0b9c187063a02345e740db802600ec91c4095a266079c84b4005842e12f40e682450af20012035c06b051901be122821c80d701bc630806b011e0cfc19e83d7197a30c2037cc95067e0d0495e8d0d00d6023c03783d507ae0f246d18c311aea12f4018809480df369c19f806b011e0cf41ea8da30c8a2d8c5b88313147901ae9c08177192a05cc6868039098606b46d1833f068634cc0ce822b034a1b94352806f19a614ac103806b19ee02440658d8480df08ac0d286dd0e061bbc03782f303e230e42468d93032a16a406d841e833b32540b98d0d1a6606b46d18177099600e426183431862) (q (ReplayFast.packedGroup 6 0x1943c08091163a047416281e9030a2eb4366857110e621fc43c863910fa06d41fe83ad10c500a600c802100ca1e041608091163a047416280af03ca0244254802905420a24439424980e621a20b0c463081502c604884a9005206d4058410f8b3a0e0a058c2a1051102be19d82c510e602bc19d82cf058205843f888470d9a0db41b88ca110fe02442f1846310f202c40da926d111607a4279837f248e0ff494640b190f2218c2ad836d06e2328443f81130fca220c3678091030a0cd4178888f021e19fc379883506c20c840588139034e0922087c10f106905362ad83fd0759043e08786cf030a0cd41b781390d261b443628771076e0c840a692590fed0ede23188c9118610241bf843c829b061419a810f02721a4c36281750642053404593a086df00a400c810506e20244231836b06da231445e80f906fe3afc7558ebd103e3aec30c83a71d81092634986d30dae148c12d87cb0ef21be42eb85d922f209248e84161818e1e02058c335027230a2057c0af06760b1443940af8122178c1b6837119420cec16780b107f6058416084630952125c1b5887f108e21e451d81b5151649b405781f3183e21440f4827509e60dfc1fe873d1f023c5480d85d90072130c5bb40b1816202ac43140b18fe2218c05886cd10f10d862f182bc86770b04242415f831a47220a7c47701f2057a048c14f10820cec04887f90952125c2e3802906d60064414810501f2209c40c414f812211d42e0814e86770db41b7837106c20f0419d436181221fe425484970b8e11d41b888b70b8244c445a84090aa50cee04887f908ea00a400c8371029e17044648829119a04144eb8840829f02443fc84a9092e171c014836b00320dc487a91310852041441340918ff211d42e988c30cf622f423b86350122053c45883fb0d9a2e3443587f7117e09ac2ab84f70f41053e3fc836f0952125c2e3814f1daa44a20a7c7fb0ff211d4461867b117a18d404884770ba61f9c25484970b8e0d841db87ff0b7e16ec1f1883d0c0615542ac855b07ca22fc247833b10d6258439588770fee4d34190814e8c07024445e863508ee11d433d85d30f161e1c3aa871d167221ac43b86a310390f8e0488371117a11dc2e9847508c60db41f1839d06fe1e1c45c87b91942180c44b82cd10391ffe231836d22260f8c1ce92768ff70dbc25484970b8e0dac1b68ed524110cee2df85bb2405024619a833b01211fe63fc88c306da0dbc1b887fb19420f0444b88b1103a044441e88bd0c6a11d433d85d3001a04e40be852307fa0ffc43588bf12c21fda3fdc7f906da0dbc3fd88b1171a249445f84030fed1fee1fe83ff117e1fdc23893048a470cec29147f98952125c2e387f90ff61ffc1cc8429005200641b681051d891ffe3fc836d0ff612a424b85c706e20e6488c47fb8ff200a400c836d06e2109c2198399020a3af23fcc8670952125c2e3847506d60db41b887f921fa436c2e083e1116e1b345c687ff080623423fcc36b0952125c2e3883906de0db4904847511261fe420488b50d9a2e3444a87fa8ff30dac1b7836d241222cc3668b8d0ff2225620188c691270db41b7837108720f042a9c553116e20ec3f5881a9073219c25484970b8e11d4014801906da0dbc1b885c10856233420488c9078222dc082883890cf12a424b85c706d60dbc4338ed521d5219e1b6836f06e2219c21383992211219e25484970b8e00a400c836f06e244b421481051d9918062ea82c70c0118e6445855510f10e36433838d0c71018e34084f700c5174e23a836d06e2174a406ce2f101a38fa433c4092805174e2e985d5171520e61f0881e904f3b5c2138eae903f0dac1b68ec5084e3aaa40cc36d06de0dc47648ecf07c23af2406c4271c8d1fce2ab8555101a0fec40d47d59bd61b6a379c63511051b6e7d68f0f042a37f20bbc0b702ed1b2e13e86ca8dab1aa406646cf88f211dc46246cd86da0dbc49246a385a6515a2e6c68d0b25154e1b68371112a328445945238ab6303a26ec55512bd108e211842d0842428a252c3ab21bd1196120823f064a081a231c46308c2116c40e4463894a118c232881c88c711643ea846308cb119c22c87d508ca209a252c8b90952125c252849f08ce207a0f8c071042a148c0f8448586be0472231c46b1181104e2098df504423eda209c20b042a381a205c36b06da233a1c3c4c328e50e0ea398427263d0a262f182b8812b18b423a409190ee21aa012d0bf073a4342007c00f004a2f0c048836d07320e9c84481e7223502461b6910d073a0252012c00f004200641b6806100ca031c0e58387004a3d6426180390c9e1b9435287330122340c71c409186e20db488a802906ee10a48a38ebe804b00640108065081607940e580610582003c01284a50732024481e8e411f463d9c02384dd098600e432783830dba090c12286e91fce06cc10182a504660da486386cd051102460078399070e006401080650816079403080c7006601c481e8fa31ece024435186f4870f0dbc1c390348817003c1b5836d08160e6450b440b801e0db41b5911b074e285a1dcca1707320e9c88d4387801e0dbc7b084c3007207648a786e50e660ddc37986ce870b11e423b8414829f053c0bf8462801f00a400c810506d60db486e836f21ce0dc487b8f4f001e269c2a984a9092e0d841b583710b9a) (ReplayFast.packedGroup 6 0x222e44580668acb080c2b28f2491170f5c44545658a2e080c0ad849b0aca1442445c88b25b922567989001039a3e3a442c1d303b23bca242c88509091d5693a808b0eaa3c6410a8fb491274a6414f488f8a620f1a087c33f021e19e2445c0492741222611f81b091070cf434793c4910303649eb80f50fa904fe09f887f827a00aa43ec0a30e3d21e657a8a1690ef2b74434487387a60a6a435c2e11475219e19c8111242d2196910852b07b9113e2ce844e90c72cb49a282e10d2921862b083f722da2a8a3d0c4e506d6162c3d08a2309591ed68e6868b25b227347b8835c8567158c347833d0312239405b82b31d861652159d21f11ca4aa42b1868f067a0bfc0418a5b26b60814915860f1e4904be19e82b5056604bc52d46cb815a155436542cb898200d499282cb0f6a1b9c9e7485381ae03542cb44698ce613ac8f48392886f03e4234843690a31a242378cc08b5b12742d682bf13c21f4a427c03b1afd211e02681e524c121168cb91be908347fc93c47b3893a125428841958b460652287c4950a1d170e3d985c2907b132c41b483ba3261cac38180dd0b3e4fac25f919310561cc41669318851f0a9c147483989ca144241bc52b046a154241ac4b5006e0dda415d193006e3342414cc4d070d209e25f922d1bcd209631282ee8b0709a42c1437183060dc224fc111093d176e2ed9402903f15142a484ac88a30b0447287da889f037c21484108233113c08c8450903b1784315481b8d120fdc1f9816b090611bc1ca4819898e173a409c4c50aa1015e02b93b29023021c29a82029017030401546d5965a12868b68f92889f113c95d85e5053d126625084990a251ac633986690c510dc6056811306e21b52058c50b016110fe0c186b1087d01160229160900b13940cb84c70c2646146e18533095902be27280ae9003139c516400f801e29523ffc00f155d1fee00792b881a7003c0694759801e1d62294c00f0a511fe60078aa086a3003c1a847f7801e460a3f9c00f1f71192e007864a8fe3003c40547ef801e49ea3f3c00f140d03be00780ee8fcb003c75b47e3801e4ee23eac00f25f51f2e00792008f43003c969478b801e495a04fc00f013d1e1e0078a948f03003c8ae4779801e457a2e8c00f0ba100ae007802a895b003c25647558eaa082c94047559e06083c6eb473f8e7e377a3a9c24d047e24ca3a2c221044638ca39fc2210446393a39ec0350b3e3b7a391c2ed0fb61f5238ec66f0b291be61a2875284cb0994422434f86420d3a37ac68f11d11bce25b93928daf00e437a46d3898e2d0a28ac4ab0a290a5e255829686db04f41b6464f8072193a368c4c30e891b3e25b88648d8f11bc36342a180f60a82006c00d18b51b360068cf08d8b00346a246a3801a362a32fc00d196518e60068d088c07003469045d9801a323a2ebc00d1855174e0068d8e8b8f00346b845bf801a360a2ddc00d1b2116160068d5e8ab700346c34559801e090c1fd8ed885eb0c6c17a455385822bea291c17d24b114562f3882a822b082408a44dda7a62462254c67b28c1127e1699482852f179c14b449796ba3ac2247c2c5111112164d68f1888e737a41098dcc887b204c239889a84cb0fec1308265114d0eb62ab840317110e0e0cc84850706065c1d683db087a12141c18199091e3bf47ea822311e9123e1fd83830332091447a43ad890a0eb41c14485911a0e0c8f3831f064620da239c2c5058e20921c1c84f08e6223433f8485106606041c18880890b0c844194473a3ce21d2231c18124fd10f67bd8eef042e3e5221dc2e30cc5102e0c384dc87f721841c6cf0b002d007e2ed838c802f007c00b806087cb2a7471143e38e7e3d1a1d6c199075a0edc1e0cdd1041e3bf21dbc20b044237b21d6c19925990e0e0cc823d047614e4045926680f3003c05c8341023e17b44f0882101de01e406c437186fe197a1b7c2e300cd0db6149830c86d713940f2921a8677110c4e0427b86120c1413cc5332719098e30486150cf1096e2b1876e82c319cc3348626825b177c278411d9cce1f8c21d8472821f003c31d863d1f7102c62b08b4881230c6c5b8402984c623fa010cb81064228da00cc27b04f1003e3c080290162003c134801910a22574431400f823a00a423180b10042003c1fe881b116222dc361883a801f00a405880210122003c28a81811001003e2318019001e024405887f30f0200a434287230f4e161427c810f100902462318091175a0474058802900420dac1b681850a2a1c8435e877110f221fc43e811306fe10f40968429203504763668780805300a40e58bc280530474048928b108d006600c88530f0200a40b0810f81224bd408e802106d60db412d8b2906d600847fd83712006072c04885f10c32402c512810f1e1d096e05880210122118c170881110e6061408892410a2900a6058802901210586058809117860584014c2750052096a0b0c463004240140f3816084b702c412f827704ea21dc3f740b181222f0c445850b016200841b5836d11ba0b8c08e8fc1169621a4039825b10c502c644580b117850a861198f708163024428587b6815f0794288402180422042014d2f5023900861508029058200640108065015e1e040488b1d023a0b140f484a9092e127c34480b10392178c2e78628816302c44b08898854300a416080190042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1949f786210242082463e8f4704223bf4490d43b271a126c249853323aa1432310c0650c424fbc1048921041a089c7848f75102250ec9c6807b0936269c8f48f6b27f20e847ae492180ca18849f782091e8a3d1c1088efd102250ec9c6807b093624844d3c209025124868f48f4127f2288a48cc20d044e3c22466c1e10fa5188631086c9055201941ec87e3119a08341d38f06919b188436482a900ca0f643f183a71e89230e5118f448c43188403282090782145c03f93a087830f0410682251b95188603286210d920f6415487e3074e3d141068f068fc73cec1068efe8c4301943108f45044a376a310c06504121884106822511a2372a310c06506bb3d041d383a11e76255479e40658242082410f820b044608843f188cd11861f8c0908209098a01940c492a906ba2ef4310850c80cb1f8c09081e7043e04843f188c300ca1b2410583d91f96512450b82a880cb087c10483b70a2e004c00d81e700c923367ea8d371c562326a1d938d0936124c29991d503ce144a461d1e70fc6048410481e704dd23062c485170a5614dc04188ce917f112c6ae47e3a3ce1f8c111821f041222fc46088110d9250ec9c690cb21aa47a424d83a127f2430a460c7e30446082c10f89a71fa922fe3f1820b043e08242a085910d92269a3f1c21f044238a471182231c560e9c70e827b899a0dea0fec18901b1048610489191022230c0908f3f11920da446088bf070609ec364943b271a01ec06b80d51e8e47a424d8f4127f215e479e83e1124207f42e8930b119909ee104891902424fbc28b852b0026006c041820104f613140328a95252916361d987e284f704849f788c31e8a09ec0f48209123214ac10088c302423d041c183a707423cec79e84cd09de27049a284ad052a1a5213dc919041204849f781ffa5b2145a090c22311920da410489191022230c46088bf070628b47cc86c928764e3403d80d701aa23a486291e9093614cc0ff90cb27f2430c1f0892100b607a40fe85d10fce45dc2c692df04f605ec5178120945b088411189191186082471585170a56004c00d8083040228b40328a6b152b16244674a6b8446230c1108e2b041224645168a55898a4a52516c2231186088471588c30412246428b8013003638a403281e90a5608047118383074e0e8470e8e1f099a13bc4e09345095a453434a4a07922a0d64345850c93ab13941c185170a56131400d8083040212b48a6863b06112326104891928b60824464891911a24fba464c8c90412246446189d50d9223a40f48223219623dc861931d073242e2474c03b009a23a24eac20911862464111822111a238aa4e6ce211c3e0f84711492193aa2a5a474d38d00f6126c47481fe9233273448c88c31dfa083c6e882111e8e0f6479d8f411242281c1cc89ad1e79281e46189191dfa24841078dd1139a3d041088f4707b23cec1cc8f3d09c60fb410e8d98924324644618efd041e37444e68f4101ae24847a281e91446281c4e04a2387423cf2503cf9300f24d124e6c91911863bf41078dd104223d1c1ec8f3b1e8223dc1cc8f3c92332734461820b076e088c7ea83d91f9624641548a07142f0e644d68fcc940f0f647e584c5198e08241cc83a51f9a3f4427183ed1b32178430f89d7956e15424e6c2231186082c7ea83b707b23f2c15488f707323f324d3cfd307b23f2c1d382a89243230c4908efd0422083c7a38dd11e820f6479d895f8732020479e49219186082c11183b71faa0aa41ec8fcb073202047e649198446230c1058fd5076e3f4c1ec8fcb074e3f3a461c21f041a089c11288c31e12372c48c895f12420f6477f8f0307322c84780495f9232083410f88c3044a372c1138f0912be269c1ec8eff1e060e6478089ad90e6506a4d3c4c507b2143477f84e31e020e64781495f841a087c46182251b96089c78489219e0e3c0c1ec83a71dfd2466112820d043e230c6e582271e123c0c1ec8eff07323c0447bc04f0d31230e10488f7118623fe28b807f0d924e8247bc209118623468ca8516919f0e0c28084c50b164a6c25648c39186082410d807b271a14cca1d88bf119e23441b481fc91d30e0c01581c9027a0a4c13d41fd80f607fc9c683830076016c3f3827b03fa47ea468c20928b6086a467d30b119e198c9c748cfa616089c10f8c9d043622fc467917701ae2d42467c3690706035c06a85d1012623362c68980918722fc10f8227119a230c46448cd83a64bbc4238ef6919308241378915283122fe45f821f041a089c1128efb1e6e1b246e748c79fde29aa462c0e70055230e53883691f5d230645f81d903a6077c77788471e8922fe795820b044608847df90750d92384a45ec93511b603e44794117a3220a7408b88a49173423c56848b7a7ba4654394460588ea18144d141fd852607f401548ab9e4638348294891928e23dc820481782da05e406c443d887a22ac40b82cd112122d6280881e91672c74472814690fb012c43e80609163005c3c082bd115222be33386730b2522b60a0817a824303ac09048a9914a012c03048a78b561d6495a48a586c20af4270850c9147248481748a19e5e3e340e68ffc913314ec44c489fa5ba01249d08066913713049e74899a5ce4022243c221090d1a861108898890f226424386a09133032c0a9c03102a6225a350c0cb00e21a8444bc0311a05) (ReplayFast.packedGroup 6 0x4e4202ac209177a2544754401d837e1da402a806504120acc09780b5003a02dc0418256803b082405a83ef0229006e00d801c8567082403281bf0ed2020402a834314a6019c0c482b3151a1ed41f391f125ba2164114c7af0452297a42cd151151215dc42c4a8d8ed206fc10480670566294c02a915105d614eca3d84f708e9294e0df834300ca082403d872900764abc6bf947c825f2e0c17c832e80af015c1c84083831a04bc1af4055853201540df811480ab1da410480b714a6093493e8209016e294c032808306861da40c4817b037e2ef402a835e94d7158c12183fb06861a1c1a88678838f48640e34119a3520462517d0af1dfd28b66ea820f1e01149e2938a238c7612b200ec011003906fe0df8a179c361da22f4d29f0bd212b2504c93111b60b1449649ef9e9a0eac7a849e98cce1a1c4f082e893bb2e942ed8bd093ab0c0419449cda49a19a463f495fa4e60c34490c63d0959246621484331c91233e96f920e919336f46e384271b81230e73d80f48ff32f144f782c5174d17ae40083928bcf17ac2f384ac837f23241af88c90ff2230c10482e3016a06fc34c8061007e233c8a842778b9609dc39f49058a6219e2467c745074e251a464c7f91ef11d163a2946a918f08241984807900e36dc1148e5c8c17182c30b867891871da41af87f90ed208240f082e3256e02d40df806104a600fc5de929527f2132c13b87cc8ff31da442b820925ea02d417981b927220d7a3f1c7550fc6082c1108df7074e37ba3f1c4dd08251e3671b8e2f073a390a3b4c2090c970cc4032462185e64a4c12b45878a6e094a250c52b0959104e783820f1bb50f8e2098dd9041e3c1217fceeb01e909de17f893504ee2df21e0c24307f60d0c102877923650bfe73e8b8f04ee24f2041c2ff01064d6a1dbc6110c4619e21b5c16f0fce202210fc21f06d6435c2fc90d086d717dc2fd90d286bb0d7485b83a321610d761cd83a921810aa63b48aad21920e7485e427593d23fa2125c3510c51089e8708e14843f41dc83985f520e107ee5e98bb51742007c5e641ab8bc618a2090c12104ea161a090c8df04ee2772028c1a7021205ec3c0805080cb087c125835d00f608240328128803b00743fc406580ca06ac95b836b043e092c1ae807b0242082405b9229257e095c02f856b15ba128428888c30242092c10481ab00ca02dc12b805f245215ac10f835d00f64afc250851101264adc8cd8add06d6089c5ba8f5d07c23d8a0d5c21f007606ac1258065043e0dac09081fb044e3d141d383a1055107ee7ba83a707423d4c0fd8f5c86d7092c090937085533cec0fd8f3c8497087c032820906d6092c15440af898a02ba1b5c04d043e019471d869886bb048448c83e2849702dc529422d8ac64f0c01d87f906860e0c1168a8d027a1e04075836b061219942ca421f843e51940324225a7da0c7418f8a08843f092c10f822502420d7498e8dd286bb048410f82251bae092c9f783c100ca0d0c1c1820914aa158c2ae92b728360e646ea424b8242087c1128ddb1bae0e9c1d08dd312aa375210fc1210496019410f92b71e82506c98e8f3d07323cea125c12106ba3d1210fc12107824fbc032834307060824126821f0aba295210fc1211e8a04847a083a7009a4f0479d420d8396019a090c0650412087c1058223044204847158fd500f6083412580b7076e48a412b93cb00be23ec250c66f070600ec06b805b0fce192c18443b7841a088c10f81210942079486580810732430a125c20d0446087c09082211c56019412583b709434c7485c43b7a56e506c86183992195092e01d81e517450836111821f02420194121820921aa076c25b820d256e3e5426b824b016e095c05a85f1076e1ba43c684fd0af6432a1dbcd3115ba430a125c21f0242088c1108e2b21aa432c1d088f72185083610f8121044643541058fd5044238ac032824b049a083485c90cb0742430c7c983cd07ed08361d390ca83f70f34250412187b601941068563024214ac110821f0706082431092291c62043495b8de103f605c40b581cd252e0edc262858b119e4a6c25684e314ea27344828273152d1886032820d02420edc2b18343070608242aec4c50a5607943d092d904090ede032820d0533158c627420d80ca38ec1064211853212b2106c0650412083410882a994a602fc34c42118aba0836110821f041a0844154931d1c390aa610f82211bc2073403292b70486506c70f8d310dd21b741c34211824214ac110821f0412084470e84cd0aa1084610f82211c52019410692b7024214ac104839d1c3e46642a8420d824214ac110821f041208344098e28841b088410f8065041a38741e58e2322da3e4c1d08e1e841b019410681b906e612dc0ed8221043e0e741d48e1f118e4e2499e8e251ab10836110821f073a020470f4121843e082c1db83d91f96019438d82a9074e4f641cc941b1f9901963108065024208243f193ef042208341138f09193a2322108c0650fc64fbc3108121041231f47a3821111923bf23f1c62100ca048449086c907b20aa43f1895f041a079c04083991e01257e03289210d920f643f18621055204840f3895e92432484310806504120f0428b89d511824b62490c6210242082449089a7898a079c5de851092431884032812104124fbc4d3820d044e3c2464e8920934f)) (q (ReplayFast.packedGroup 6 0x3942102c3ab204502ee4728a7d00a9019615d82770cce19cc8ad405580aa48a40f2859080bf12f452740558b220824408822304120146a1d85cc803b082400e805f017601443d794190fc223e4032870705be0152032c0510412007452a80ba80a30f9c1f1806504420d4c00e8273040a02ec2c4858b093218944fa80508933007424c80ba87cf088419e80bb003a16242c584c500be005c03282090a1614042b383e7082711c4209832e8acf00741f180bb00ca08841a984998b16120a1f1c35f044109de2f382ba84e7285c05d82090a2e017c8ca405187aa0142110c01d00be02ec11082730b12006c9624273803a4c74110820501760074032820904e609dc29589d50686162c2628a6b05434f1491242738442081400e827304ef1c6c6fc805084e700742808221068602ec262805f002e0194104852b095a0a8400e805f002e02ec1108501098a14ac256858b0686162473d8dc3023a09ca110c0bb04ee0f541028221017509de02f820904de007441f850b105e11ac1f180bb002e019413b82a18a1616242c582a1093109de02f820904de007413b80ba89334a7c23843e3840a02ec02f820911a20f8a1f3c0bb003a017c13bc017116908a694c88c2840b0f6c05d4121840a38c42728e9a817702ec02f8066817709dc114805f01760b8c7bc40bb86be00740f2805f041208a413b8121003a126448b846f0c321cfc3068ba90a120f9c00b806501764c748ca866f0f96093c3a2856708660be44038d6f0b6d04861af84991c9608a402f82090242119c48b462b900a18aa05dc34304ae094c8bb80bb1ee1183e8ce83dc84ef1264114805f04ed1266104805f09320f9a29dc5e7057d0f9e114805f07cd13c6219882a89330d0c27842a18a0e14043368497065908a600e850b041202d42e6405f803a08243d7849900be131447c82a104525122150c4c5067a2c74345860f13ad08a6536855080bf14ec3d7801d045202dc104849900be095c272921b05422ea403292d91ee21a247f64229854208a229dc4990f5e202224cc9610542007424c87af01024c7410484c525b21594028449984121ebc15084990d0e164c96c815b1265126610480b505421ebc00e871f0f7e164c42386670f820af4228853a856b12b493987d485430824032801d0f5e1ed444184990ed20ad402f8343249a0a848ea42b5816a4f0c05b8343016a0bac12b924d056a296a441c7af093251243da801d2872220a449c4c513ad220e00e84990f5e051a404c1470039126640484990412019400e87af0f6a183c2c4858b065e2bb40874499803a20243da87af00ca082444980a185d6028404d832f098a489424c922311061e0408a48938f821ed2443d1f1255d2026104801d0f6a20243df87e3016920263da87af05de1ed400e87e38c4a4c123e0c7af05dd1ed600e87690f5e22ca02fc05f11f51ebe00e81e70e0d1ca6186863b12411c1e1af87688c972ef46cc463da71a1212114c01d041208a2077c09b0ba2035406b83410fe20adc077817a8bdf19cc334862a8afb034c14592de8ad718ec31e875889a3138c7c34497867e19e48d68a228827149c94f425d8e061d74209859d04ba104406f8e8888273b749f9906484bb1f043838ca884b318ec186422997522044111d31d07b9080e7a783991eb101462be856b07321d5200ec065003a01441018591255e1ed424b825884070f6c00e412fa366202200ec22300a2007410492d91752080c24d87d3045204bc2c8822380a2020400e806525b21f7c12e40518412088c209806500a2134405a85950cd613c601d9471232a4b02276d07b0bee43d2268c33106de22da209c22300a20074104841317521ebc8ca815a8827088c00e820911a21d54209825d074e013c9e0856a84bf111407a4221841232fc110422380a21a340288209044602d42ca42218442082c1078542844331c41108c1084bb104c2be83a10ea9088e10492f50c9506fe55193a080a300741f3825d00a206fa075c4ed0c52178c0e44051803a014407592f528b9014600e83e70fc601440dfcba922a20074104894727420e9c551874509260dea028c05101d700ec00e82090a8251c48ca8699067a1ca48f8405180b600ec3f1801d00ca08240758d3903d201440df822312a2097ca3d436b81361de2028c1a70212035406b803b06d64e3403d805081d708240328769065e03ac60591d681d71f8c1048065003a02d43b4833d06aa0b742f781bf03c2035406b91d707a247a41eb84d1110e1f9c278817b01d6224a2f7c0d501ae00ec0cc82a106d64e3403d867902f6126c25187790bdd13c619f87e702f60c34336863d0c7612b445f84f08fc7007412e83e68afb28b410582211be109761ed8209177a0f5400e806527424ff4059825d0fbe1f8a26ec4dd20b615f47ad4951803a5172111c2231f92082c79b422384464fd2139cb6704e624d242cc4cb268615423dac01d0412329412cc01d037e2a2412c8b1e84bf062419e80d50fe2026c12f817a8f5f1a342c7471d8d2a27022b5ca2f041608846f744138826082c1108df689bf0f141fb43ef8cca1c721f3d11728a50ace0468a3884bf21fc19741bf890a024c2bc857b04163fc2097ca7104be2a22028c49b00a1045633682fd057d020e2ea84de803b06fc00e82090ed2019c926940b0312273405a856b239a) (ReplayFast.packedGroup 6 0x2d40e580bb15da3c9426285e725b206a40e1c03b07c506a605a81cb15da02ec79285e702431c7c4a0410f85fa4eaa05dc1cb016a075c05d86870b2618c42f192d915da289c9828625057a2c343fb40bb8d0e178c1a08ab70b1213fc28292d915da1fcc087929926b648fc90f81c5255e172205ac1cb001e070c090845104c202ec05a89610d1a17344fa83d5240e0ee40e58ad705da2ad40d488950622228205dc1210396129413081cb02421144176818b20020c6c05d42618242098405a8c4e84c3072c09084510386003c25281cb05da2bc427d900682431a1c0eb81210fc631fa090c1cb03ae048491481ff0386003c4c98ab515ae0b240d48261260a189444a808111424c74188c3991f1509867bf86251f09075e34385950ac20c7a0e1c1cb068a0eac176800f260a258434684590386075c279831104c229fc55f8a0b1562060441643118396062c007831107560d1417689610d1a070c18d81d7200202ee98e941b01763fea1d5c687001e0c441a281cb024248a4982818b08b211bc18d831f0a0a13fc312838f112a22841cc83ab04c229fc505898d0d862ae21d5c37b1ff50c7e00785910b2a01cc1ea887682431a1c0cb81c3243e158c6ce8a6d2462456c0878120863728045bf91d286230b3c161899085bf0c6c57142d186262b9214dcb0315e2267c50d86c3162508b63918470844b431c85e839b216507fe22c930481df03bc57882cf133d03be168941280ab042490c400f862203bc2c4858b098a07fc14d92a90706003c112921f108e08b42a28055021e489427092af009625043ed82ed0acd08b60ff831107b20a6c00e900d2022126418889ad03fd03be0ff829b25520e0c188801d00760fbc11283d901de026c02a88690616013c43f422583fe035c14d831104121b24116922883ff0c4414d83c10a5609cc1c1800f041207fc26282de83ff0c7c188829b078214ac954800f003a08249eb81ff07de1a1c1128055061251049148d7f075600fc8ac886887570ab41a883aa83ff0c440078209246207fa18fc31105360f0429582730706003c104854901de0b7e2c585890aba48a429b810f05bd03be14d801d20224054077801d05364054808800f074e2cac80641c183820a4c01542a194660c7c51e429b801e2bb446383110312003c57b829b07b200fc3ea80d885370a84463927d0dea0a6a3a2c71f11011a3e54c82c51525129634783b985d631fa1cfc879073e0ee486e83a121fd0e7e567839f09490d461a884748e47107c6504707874a469a1a8c2d505a226da150c2a1062216242c584c5001e08242a2832f15da043e1a8810e8ca340a480e839b2079157e78c8f83039e4002150c311118e0a842c58c7f0412003c05042a185420c442af9237108e162c63f871f001e0824197811505d5157e38f800f0abe487c42382a10cda250439142a18622003c2c58817054118a600e8e011e2608547d84565874a0e7c80d455f862213142958199001e205c2c48209065a1e8491482de86230c442c844858082165a21ed3270c510c66248922e86230c64188868722f6506a188c3190d0e0824188801d263a164c6ce943b114612141cc80b087c71e044a043198632003c1888485263a02c400e839916fe228a058c01d01610c660078f2504120c449c6884f2451080e101839f074a3d2a18bd3ff1e9901560288055148e0c645284311801e082453383110a0a367496c85648623082410d8a67001e0b7c91b833085bf3c94a2041bf803a304c67d822f18e902c616f902480ab0c4418f8a4880a30c741918317176d003e00e80510a16003c2c880b116960f6443b400f80aa082410d83c10a5606fc007429b803a21da077c3a1201d003e02a821b00a2142c02d838303d22d2c7e0871f0d62046c13384cb0b56003a028c055003a0f8c028859107b20a6c0f092290d922654077843d0abd03be0779010887b0e9c7d882131e250a6e1f180510b220f6400e81e907a60a6c7c98868845b08b447440ef874e4032028c3e300aa0e0c0f381e501de01441f181e524521b240f38055087a19442b346db803a330c1098c748ca34aa48fd4567803a3c3c1098fac8abf007478c82131f6910f61ec801d2022403421e941b09330e64807443d935a474a028c1e524520f8c02a801d0412014447a43e380aa082410d83c10a560f8c0dfc1e1245206fa1f1c0550412086c1e0843d07c614ac38f838300ca07a40da81bd250a0a5440f4473803a4ac221ec1e5245223021f1c055087a0f8a1e0c01d078211cc11582191df111ce00e8472887b4aa417443e7a0920e9c81043e380aa4aa48fd83aa84e7082465f82728783007496643ab803a3fe46fe822b1e1d086e00e821b1e2237fc117901680ab015497a88c685bf0074491405580aa007416f859107b20f4c14d88c710ee49f216fc1e711ca231a15ad03d04ef40841cc902a83733fec80080bb87323ff202ac05d0176015410481b927ae0fbc34693a10b2a157c292832f061a066c2a482b484e7007466192cf182506e602e80bb00aa487c00e82090a0e14040f3884711ca1b6c98293a10a8a0cbc23882b5166610f205dca6700ab015405d86c924521b240dc80b700f614ac104801d00ba079406b83d907824cec43440bb8412015405d852b03ce07849148aa3121a1c7c0fe82e913d2194415f4221806e))) (q (q (ReplayFast.packedGroup 6 0x143c04084dd03b2019c38f881704460b0434382650d124e8405b81b10aa2153c2a3876f0496370c60341df83be07647b4450f913e143a00dc073003606c2287c2bb0102237434380ef057602040338af70e3e1ed439e82ef05ca187423793a1016e1da43e68b41085610cc28790ec8e7b1cf446e47b595ee4b6a39ec2ef0c3a11bc9d080b70ed21f3420d873d074e15ec1d089871d551cf687c8eb507c30e6476042bb8576222c1ee42bb81de0aec1f08687028e1864033871f15ee17342628511263a127427288a525b611bc907886d04b50f8607782bb00ce031c2e690011e1e37f47ff80310e7a22648048cb707be0f84a0d8ffc8e7b03bc15d85cd0d0e13145a3931d03710aee44f82ba8b5b4d0495582be8577019c07782bb0ad321a423783508a1f16b490743519aba4cec2b491e885770bbc3df822386a225f454181c185a611d2077c067102e4f5c0c591f101de0704111808125ba0e7a0e0c067285a199c38f80ef010211549d080b723ae212434381c1263a143c8f684190ed201a408e41c181de02041ea839e81df1fdc11187f700ce21248eb82ef285a199c9d080b701664f5c40b818b23e21c7c34387f1165600fc07781c1057a1f6c3da41c1832e4c4c0e082ba81df0bbc19580ef0e791fde03388490d0e051c1ea820580ce2124a1691d705de199c38f87f7057a1f6c10290048fef019c9d080b7165a02ea0e3cfed038d1fce0f9832a8fe302ec1f3868707ea2d1a1f3c3e7040b1fc4102901c8fe30e941d4903e86470c8c18e8b7086170c2c79847ef8102051c1cf43f5898a0f721f9c081073d0f9e1f3903c814b0fd41f992d102d605d405247e58682178c55b43e3944a0f8a3f1c7e321020e6c84545518d124ff458e88dd274250b4544829701521164237855115360fa454747e387460ea483c473f80721cfa077c21b048203ba3f0c43310751f3e1ee873b078d1f2e3ea93a087df126c24983ee8f834e848ce80b711111efe7fd9001074e401a39ed0092002401c39e8ff88f6b400480383a11ff91ebe24d84930a211e869d080b324d51e1e33c82f30f311da652b8a628e7f00c401a8dbc8e7b15d447e43e387c61d8c1bb8f2326c63c32391c7d503f91bde80c8e750866403237ac81114cd143e24e850e8aa309a453982c512f50a5e4c18a91058a2a5a12dc29704b62e7416489ba84cb0e34132412d825a1ffa24ac4950aa1154e2a98823200e17d480546d78fca0fe2347c47d23d60152176c5e705d901c603888408d0f003c033455d896e076c2ae46618e7e22aa21bc17d086d1946169894486e30ffc1b84441842a1102300c01d127d17a600e8d688b9b079c41245b5837622d22c6c5890b1916b62da85ac8b931a0c30045b3a61e1fea2b3c01d11e9159600e88ec850f0e343c34281803a0a02142c01d050d073e00e8284838b073c0e241218b6604822b1c01d0dad06ee0dd801680ab069c02a414f82fa053a2afc42b129d157600e8dc48a93003c7a4420f841e2172105c20b14511416117866083270d9c0c944ff83361fba039c01d00e513ee7ed90e51d5e43d45148f96894b4e6453c80f489333c4c812822f1c01114600e8e511d0208bc6dc40ef81de25e20fcc13d03f110962288e8f084a41f222bc23307b91146210842f1d290fbe251886487c7409c7f98f130e7a39da1dcd0cd216610cc75143ab83a6398a18bc3171ecd08b62d5822c801f003c3db800f0a9a0eaa087caf7021e479c4a043ab801e4c74051800f0d1a45ec2e693a101664eec183431f857650f43c0431b847e081c188c23f05f20902185c1db21310bb6a1e87f6853739ec22941f9870607e418542978d1e2612130cd03254246fa0e7c109039e074c63a425b859e0b0c4e441c5838a04220e1c0b503860e6445041c383863fea108d007074e3fea0ffc4dd14d2076c0e687cf07323e820fcc1f904220c22048c09116b5075e02e85d10ef24b7c22b41bb801e028c41840a1814a08fa007c96104b6239400780a1037607fc982818b0d1a11c437b941b03ae14fc14d826113262bcc5088ae90fd62b5a130c00f0d1a02840ff825b11ca06ec982847103161bdca0d81d70a7e0a6c2798261128a2b84507878915b509864d0899112ca020c4cb41d78d2a205465041bb84c2065c12d859103ae0bb40de81bb103e017414b80b315510bb6176826083af0984989805b0236313a050c0a103ae142c17640a18142003c130850b14b9098612d81e904c10bf62f4867885db062c4b0868d06361f4c272831e84b7096c0f3826084ef2b545858ac684c302840078a5c84b7062c12d868d063d096e50088730b2109261a0858b0a8a207c2f39299057d08b62d480f4838b337c0e68c7883873cb40e68f8a82430bf414e40bb8ca2159413b40b5912a22142af40a1814202ec05a81cb15fa2bdc982812113fa08b2090c1cb15da2bdc05a80a10ce604849548189038a4e843ea803f038507161a092af110e48fc17d832e83872bf40078248824302ec050856303964b6457680b50ce6289c0e180a1039602d405d871f05de096a050cc4f0142258442340a1817602d40e58aed014222bc3df81210fe22502090c0bb01421efc45781cb024202d20d4cf110ec64032050c1cb189e02ec7928aed15ee02d41a084c50b1648942f393c503524aa463f80a10e3e0afc08a93aa8353) (ReplayFast.packedGroup 6 0x2d9c51b8b8116f606040108d3a876710641d98446853b0a741d98eea826b04d44f745ad8066375a2a8c66d0ce619d417e453388ea26e41698b648a63288487c8edb084e3ad2296c79b08e914a6464891914ee38d228fd07b084e4252163c47516ce0b1c5a9450f956a0b1c558412f954604ba27dc5e1129913ae00e93f0894f38fc2148dbe892b061c3a744738c1e08fa234c01d0a7d10d690787a2834b147c0d2442385120b0a1b2c42319990a6e26884ad0a520a6a0d2c4bd06ca0692161c2c31501014e029843487573e4c1d543f38a220f721d5cb33071e4ef427582bc872f2eac52082f517290b2629785332309052e09c814a85870b244db82c313650b2616782c9169d0cce3098dc310310a5e05b8aa284b700845b341ff911e0f720e1c4a3092904d61d48f688097012c7a8410f9eca109c7b6404ba20e43a47ef91dd1d69006e2b683968003019c007804b00360cf419980008097006c00092af009e33bc67383a1073233e498e808e80370004033803b10a600041eb810f0002019c06b80d5001e212423781350f660a5c3128619119e000401d8d7f255e012c1b08067009e003c00d886d0756096c0e141358002019c957810f009e003c09a8b1d003621a209ac00100ce035c95791f1021e212422c8135009e00ec6bf808b058221a40ff897d1406490c5434333a55e006e051801a821f00041eb84690002019c957804b01aa2bdc96c835f23ce043c000803b00ce4abc1f9800f028e013c6bf81ff06650fce00092af009e019c00783f288d3019c00080a300020f5c0338001255e013c007801b07e7051c43441b1801e06c403982f2827b04f44af43ab90da2a1a1a9c55308e90ade1a089f9056d0cce00e8a5c860747ac33c42e58d121ef2132d373060608ea102c7e3094d071e26589d6821f0cf41a98325115903be53382f90435000644f80670002043c45986870002019c07781fd0166043c287833d05ca0f1a087c0ef0002019c91b820503fa02cc13281c7003a29740008067246e071c07781fd0166143c0878fa50fa6126c1e342ef9cfa2b52172c52d0a62475436c420580ce000407781fd0166143c53a41c780ce0004287810f203a1a1c0e38297283640f41cd9028838f1bd4033800103fa02cc91b80c7021e4074077903f208212ec70280331e32224413281c710221a9c7da879d270e13e42a541c79c0a2244132935710223ed2000c2e50dea081411182c100020204087868705de019c30f92d90f5e205c38f87cf0cde071c05a836115010bbe102846904450b960008205021e077c37a801d0d0e297442582ad847e1fcc1204205800200740878687040a0ab42e6814720f63cc430c87b50aa10ab60008081021e13ec843907b0736425a102c0010102237417782e5040a187426e82a50102007408787cd0f6a2d043c186dd0dca1ba4381873327d6464c82b90f121b20ab40ed81b31f2d08161f98001821e0eac44880011e320814111901d066618643da90431bba39e2199c10f075622440008f190d0e0ccc26384728667407419987628757000408782050582019c38f8687098a0eaa000c20500ce031c0878f19207e077480e84c31c0a1bd48208891166e0004372873315ee312496d8e7901f225f2102c10f203a3c64261900105de0b942f180670e3e38140198687040a173430d904306660ddc39a86e708e6131482085ad1a4e39e2239cb4701750816087900105de4074102810f1e3217c4077861d20861ed473c8433104e1d8c2cf820908e61d5468e8ff4821f227c08780670d0e1ebc96c80ef27fa0f1a087c10f06be019c9fe868f00ce03bc34387c10deb0f3c077468f80ce4ff434786f504462c1c43446f5821e08420e3c04d108e1d4c0e3468fa3ae019c34788490d0e1fba347c0670d1e2124111468f821e40141d28ffa85d740147fd842f1ce5099611f853508c9043e0778265067a019c57692d915ee1c8c01f868f021e0cf438f93d70312208417584710d2217b428883cf0f4115a62b485ce8dab39dc1d38e7e8d1f475c13245eb90220c949a945698766370a288c52d1209143e05c81fc89f70bbc234c84900cd0fd610486f486a318741cf426585de0b941a080ef00ce4b64087c84927fa0f1c2968531076d03be132835f07ea2bb4132806715ee1c8c01f833d25b206249eb878b0d0e03bc14b810f010248dc1ee83511f4a479c26e8b41003a1f7c60584fb0f9a496c327435195da09940338af70e4600fc1ee923701de1a1c1a843f584ca0d7c576826500ce2bdc391803f005a1a1c0778297021e020449280c7003a0d141fa8c0b09ba1f34260914f0dc21c0414283fd15090fd6576826500ce2bdc391803f246e1a1c0778297021e02041ee81ff06a31f4c1a888e117790d4634787d285772af45be429780ce051c31288b2821f09941af8aed04ca019c57b8723007e03bc2b4826500ce03bc23e8aed15ee1c8c01f93d7067a06248f8871f10420bac434871f0daa0d442348add0bd6043c0f6426581de1a1c15d808104ca019c2e6931d0e3e24943da850f052e0fd41d5c51109ca229405a8a80852f1c7c40b83dd028e186426289a90a2245dc27288a513020ff423782970b620eac12d473d9e6241ec2a8d09d1bba3a4a287c1470c32205c1ee84c5135214448bb84e505e611bc2d887a30ed1099644f83dd0576)) (q (ReplayFast.packedGroup 6 0x234c4b7430b885e39e204fce171e66424404f90a883bf0f8c0ef830a87c740fc78c81dd20010f862a68020839301540e441f9804607e410343ad8cf6191a1c8c01d093100260ea8008827b009c09e437188c20dc21bac68909f506fe13981be849f14bc127436d83362312124c199094106ee0dd824886bb009c2be41178b56045a1acc19b114d0d5e0208852862f100c21f420384060c5a1a8c515037a1ffa181cfcb042a3872140c9e5003e2742132c35906ae19a4980425b88ea2b544c78a0d15962b0c73e843684b300744858ad083ef1814a3d826b290107c60f881f707c9094600e93e2849f093c551420f836a2cca0fbc22b042637ca0f8cdd71e0608647a0416f8a3e427208ac11508e904b63338550824313b4878411596320b4c4d1410f94660b4c4b44103a80a2db2079c4b70d4103961ea8020813f1304350402f813e00bc01a8dd6813f395c0188dbe80e3395c7b2842b1ed90086010802d83ce0002010c021000100961ae802521690086010802d05c6172a010c02d004201c4255835123d901c601684cb03c200841cf861d05d24d0c9cc853b23da0c642f3816f0b4e0394184837480af0a1c128817104b1012e04881f3120500b60f081cb00420824157802d021e031c025834505c621a426e87cd01321cec03491e7047208d439f914f0dca1b8423a87330e020a0414284f727b60ff41818a3516e626e407c8eb48097015c08780710472205c11a805d005a07840e5802104120b0419582f1073e027c2f882e10c46184455b8103235204841db82af09ba1cfc8a786df0d2e1b9439986a50dba1bbc3e68869018e4ff42b783cf09a60c0c13281f101e64ea487c804b04d22df2081d3d7061a0e7c22c871f031611bc2d88881106621ec43a880f0d86223204fc71f27ae0ba408a836d061a066c3e54057821e01c411c93d7046a01740f080210656040c944830d24e6009c02b866f025a0ba2038c06900420aa41c1810f00b602443f38071046e027c1824071821e0e0c01082a901221f9c034805b00ba07840e58209047607dc2e8807109fe0c2433686f480e3137415487cd0e3e21a417485f1041e46a4157819f0dbe1a5c37286a5018e096c2988e6327fa467426b80f300e20992107c2a901220e7c07a830908de16c2087c02d0042043c1b782dd10d21f343a784750e461d4c5c78e7d16f9043e01680210093240c434402d83c20e4411a940b04a20124962823904860abc0e580210412018401683cf10d213743e6914f0dba1b9435287330606043c71690e5041e3f621c8c1e1072200ec11b855928160bea1c8c021047607cc1c0d1e706eb02441544303a3262d0417ec3a707c10bee00a8380855f1a3c3688f5509663d42132d0e5112e38ba04fc08b01ae035404f828b13f1064e4d8826913fd050619281f8821f1bbc37487c71fae34c47be40e5846a0bec19540e397aa10245e84079817a0fe202bd2db0656039407181150619008602b8add00420fc415740218042302c027802100c200f400a8699232a005c02b8add07e215b42739451267a1e0c33b866f0ce600040f085390ffe16dc237847f0f0205ec436826502820c942e6405780ae0084027807915560e42079c57b09f901e6010800103c2015c179805d01e61124225807927f223bc0518817021e23843488302821f0abc3ea80b301460ba415f829306564dca03cc18b00024ff411c807923ce0ba2038c10f06ea109c89180711c7d03ce5558d5c80af0084000820900ae18741b782e108de17c40278061007a00b400a8a612676127414f920f120621b41f140578b96013c0108061007a00040e5820908e2110c079886d00ae24d42018b7c81e700840278061002a00f42388449089603cc22185470a9e1a6400b800103c20824481833d23ce1a4416e8235064a0f3c17e863f0b32064c23a87230196100c2948b7c8327064c45e898708ea1d4c3a740f38002078404b92b7046a07cc9fc91e7093a217a02bd01d0eca3c62010c02100ae1e0c339800100ba21f42298c770042149402b84e715ba15b4466854f0f0616849cf816105d1015e01084e715ba15b44668783002e1494334854f0ffe015c2d493df0759015e0b0878107cd00860108849004200040f0805d014621f49eb881723ae062c9d093fd05d2015c05988ef01e617421d7c02b017a137a010c04f0042169430b88bb180e0ebc1ca45a5965e1a243134021809e00848f683190b4a16a41c9839508a605d454f4021a3ae013c030803d05d21e6c29c8903119600823cdca61012e07cc4d789568f17023c03583a919f11e0e273933a8f03020456e92b70131015e41080568edf09a458d4769812e4d123aac06316a51d4e135806316291d3e4df88db04d6268a38dce510ec639da04bc71b012d1be683583a720b1025e37c8f930922025a268c4d114f6366217dc52705f60a5418640a5a6a60292391c8db125a23cc49e87eb126915662ac825083273b4c7578e6f1cca39e476384d7096a09140c946f98e363e4c1438bbf04a11bd664886a68a774ad49a1853b05d11b660d3810885f705bc17d82be81231be40488cb0817b02f4405445b88b6119c4de43ad8aa2114a0f8cead1b7a07c47364021926a28dc5b38b1b16fa00841d646a78f020afa347c6d1098212dc883439188de0e42312c9c5139e276c00f89d88b9b) (q (ReplayFast.packedGroup 6 0x740e683cd0eca41621e6c3cd003e25521e6d06320ba0e641b0d31d20b10d7625e801d108a158a003c3e920d63ca47fb81db000e416400e864f073a417427786e50e660f64063938906c1001e003906d07b23fdc83180cb06b9001e1f4906b000e41741d09062800f102483183cd20be3ca47fb83e920d6076c00e91c10f2e001c3ce43cd87b23fdc83180cb079a3842204c40920b10f6600083e920d6418c1ec8423874241721ecc1e107d241ac7fb83d920da15dc0268f2903b612dc00e84ef072a1a549a28243039e1bfc36f819e800f1e3c3738f9326ba0f7c00343d99e523fdc1f4906b03b612dc204905907b2418c70883cb0d42417a204c3e907e741ac1d3906287d3079400043ad803e019a1cbc50f08c10d867458835085e12041ce9069267a4172079c0f3276e0d3e1a7906a86bb0f6470840f3a0c60d741ec8e110796417c00f906b1fee00040e580f31e510d76831801f0df10d4e0f08000869f418c1d083a720ba255482c426f966e141436f848b26cd06c60d8826e869b1864919434b937611d41698b6685ff111c17f434983d2000218bc031266a184217acf71049e19e2176c1cb00010a0637885fb0bf23dda13cc62d06a504c613f84030261082e09c923a83f701cc985854083af1c941a641b9801e134c07c81508327079495b415b8156155c1358316829f0eac50a4131830611ac34182d30262329a0a6c01f27fa21446ae413d8846088a09dc70f05b104ce219882881ef134c0a880f909bd03d67fd87651e1d038e83f87651e6502a631e8890803f00040f381e500ba056c0eb93fd2742205c98e941b0166082c42486890c1a007c1f9926a803f003c3448817109211bc9fe940b06be4e8428185090c1a0ecc30c84590e3e0d8405493d7031614e455b88130a9208ec8bb830f0c6603d407b9289020a04f4071813302761a140a6814f0372064c4b8897312ea007c4b641b993c60a044f3419387fa0fa493889aa829f271c4d2896b07fa49c20a6c2c5030a0e5c0c2833508f2044c42d86b90d761a4c3d8886f069e291209dc14d027618920a6cbb917820fa45ce413b827628fc5cd8b9f164a05f40a6413b829e04ec5d983e91761053e5dd83e9179504ee23b813b003e219c0be8a4a8267003c3fc819303f6003c099814e8327003c4e989f713f6007c4e5414f858a061493f8bae8267003c1a5834902660b145cc8a4305ea2eba099c00f13a627fc17a897681c7502c00781b904f2038c3e887d70d7a1dc439381330c4a053c24c89f7081227ea0a7c9f104d223c2071c00f01c61af40998625069e064a071c7210ef6053c176862502661ae43b680e30cfa1932071c0e313b90bb64f88269069e06144d8414f801e0bb419a834f13fe29645fc8521029d0d3e33f864c85db3ea45268bd916de2f4a13cc00f17da09e43e8864d0cfa19fc5e242798d7a1dc409989eb13c62d844e440f586c2502c00780f50faa12ac13c81b9086a139a13cc3fb001e260443a8833111a09a423140f5804e03d494c87588417075c9d080b327fa506c98e815b0002079c0f2805b00ba072c0078757005601a40078757035a1afc9d080b3102e1c7c9fe940b06be13cc9358539098a204c6cc82ed0412082c268847d23f60eb49e2420ba74202cc9fe926b0e3e4f5c20c83cf094a11c422f811d0176080c2ed87650415075e04d800103ce0d7c0eb85d10706028c19841d782b600040f3835f07b6028c0eb83310acd075e051815b04f2212430c800101aa016c0c5808b07ae0d740f2940b03ce0d7c00781d700d214a443642798002035402d818b01160f5c1ae80a303ce079415b815b28160d7c007853f17ce075c03487a283af134c1a7415b831600040f281990c7e128406a802300b6003c0ad834305e62b4c4fc92df0ce619a4337852f03ae50b436985b70eb211c20adc4a10002066431f80230146003c9c6815b1f3209e435f91771091128600081990c7e079402e81e727fa4c74a0d86650316478c9fe8023033214e426285170fbe14ac2c682ed26e612a41e784a0895314ac01187df0a2e066429381f88943205c0c591e306be072c279800f09c2140c18c91fb0cda11f433c83ad8c6606e423a84e7094239f425486eb075919b63f6845f013d19969fe8647a63a183a31fc05d0faa1744313c07b2741188e81387651e450ac633c82b11dd5185e285845e8c2300c48a745e780e621da105d1031fba439c1058f9a8bb739644148eb2893f244c488891b093e235a2d2cbc7173a2f144a580631375096e23a825b0cf62b522d0c07b172115f65608af304d22c422b7c577039d137e00e84df142114ee007853a8aa30b7c5794151803a003c0a844d3803a134a29dc01d00e62ba458082f304d22ae2298c61917cd14a600e88b8884b10943974525897a259c59b451f92561bea27fd00f201a0e6c80944fb90020e52276c3991a31139e5b3876f16f9137e8858a1889a74284580434f960a2ba457f834f142509de15082768967008411f41c78cda19940e344a196462e3c1348b7080bf017c79084b11e3d12664e585db13ed0c2e80e830b207911fe59d8f1e82334aec08c4461803a2132229c6db19c110fe8eb833087f306d495b432387f2246a150c323054110de0398541068619e21fcc01d154a2c3a1f8c01d0ed50f965328f3a813f425c04f900487c7) (ReplayFast.packedGroup 6 0xd22009d381002601940d88cd500de30d41a1833f26a635e41768c9926d61a846c441b1836201bc1a1833f26a60aac6968c19011e0bb463e84c30d4234ba0d8c363047601be045833880cb004c9c0808f067e0d0c6708cc326a633ac03292851f32080467d8c130a3212ec118833f067a0bb463a83170a4a0c8416f406580d201bc1f08065051501be104806f07820a2a037c343067e4d4c675808f051631d40e284c3062d004e034806f03d64e0408481a7067e0d0c19e828b072a022c11d8a0d078209140d88ab3156a0c4c69a8d37003e004c2a0406f80d214e40f59381011e08f41458567141a01bc1e0c3c1189501be084833f06860cf4122806f156a2acc37783130dba158c63e43a3a37e32221b1c01f06860cf42a086770cd604240d3821903610ce6034828a85570cfc19e8090842736cc6ee8c66835f110c9bf4143874640ba07fc3390baa5042036c433006e0d8c2cf80dd042647d427880ff0c861904395873102fa050c381879f27d64fcc9928111250e175438b87190e2a1c2c0b287d9055601b428d81ae87e310e422743bf88660efa1f2c9490f8a52220a2ce2f028a42ca1e9c08f085e01aa1dfc4bf01ba167c1df43c1828a338207bc00f01ed084e25c85c51f3e47d20f8c21303e10ee64a982be86d71f241bd42f58dc61e7c37280350b3a17cc04f417982f20bd21b4c4bb237d0d3e346917a80ab003c02a432d803e22c208bc4c7022d08de00f88a88457003c1208055047508662ca80bd0b25028619280a0830305f40bf818111bd0156196823727fa007c02a854f06f608647c9822a865b14ac14b8aa88237046c9a2873a80ab38ec02a430388922982124cf19021f20a480e405591fe007c02a86c9046a0f54010800106d207a402d810f08fa4ff40758f9308ea237408183fd0a65043e02a83d5004208d4364800100d2016c0f4836908fa4ff407582491f2611d45a088dd044e051408742498772139c808412f8a5608d432b812e80ab132c12480550b4e173a124c4cb252a007c99382188457007c1cf4055899608ac12480550d1247b2115c4cb252a257424e883d0002132c26d852b252a01740cc81f90f95086601083488427084c1f283a70431084e1818a65042608ac1d38df686072aec1d383028433376c7838219157502c605883a70c010ca61fa83dc85370dac38f42739f2607a212dc49d092231aa114ce9d074e3a920abc1571ed212d47a64157896e130c87840c59dae03140ab8eb8818b0314114407580ea461c14d422984520f5c6e342299cbe00fc7738229039607446bf8e6884533b5c1e48ecd1dce397c25b86a11d05055e1d38ee7018b397c000931d1d723b5c062941b07323b12062d31d1d723a0c0f28e690ac61b74377801d256e031477481571b8e1b2473882450f8e0f4c7664157818a3ba41ef8e8303963b5c24383cf1d9903160f283df263a3ae47418e690ac61b943ad8ed70af20d7476683d11b8e032c20240bd87b601a40094083989610a4679401380a60f54285800f079e15340418011276e07942388b3300260cf404785fd04e6482c29f84ed1a3d004e041800f002e162c26285010b1216d4029850b08e2179424b8b1701060044114858b0b6a162400793b725320794009854d0a1614042628017018a055c28b8729065e02f2062c54d001e05ac06291c904a60d3c2c342298b1616d42c4800f276e4a642628545002e15341e7850110c20fdc0b8816b0e52472419480bd8782096a041c5b5079e16242c5800f002e020c1fb85fd02e205d411480bc810716d42a6805307aa11642858501098a16242c58539001e005c0418e7b1b86096c00e886d0826479c2e6425b8b1216d42c5854d07aa142c196833125ae096a196cdc31cf6479c23a8277284242ec5654083867a0d0c1a0833f011e0a2c139832d141a108c1cc808327f2339a041c3f108c2032c48e89110106244a211cc59028a34ba1cac01d08a50166265805909de0e542248393268e065c30a8ab7095a169c2d5929f0ada218a082c4270ec90106020810505f6007c06b80d5090a102636c834881ff00dc07f43f38d3201341a443d985f6451a1abc4c5177a0d5c28643cd9592243c5618ad1172e2b3217ac07f05e90d5e30f860d11250ad683790c90bee433214dc031042a4d5a0f1c17d0302264a0ddc751140505b693487dc813f16749ca406581160902029c68703ce153403286870a16072c0b6858b0b12475c24183db02d2014c1e785b507aa370c72d8617013e11a415a40538b16120c0b486870a0205b42c484c5001e005c2a283cf0536014a032c68702da162c2c4800f002e06ec2da854525324f7c03241bb8b121a1c280858b03c613149ef81ba869f29f494d416d8b1605b424141cd898e4dda079c4cb16ae510c3058858800f001c0e6834e800f07348359063084603cc82c803f000d03ce0e683f2800f3ca40038f89039a41ac0e884b71a262cac7fb81e9003a03cc83683cd28aa2cdc74583571c210f3683181cd20d62cac794800703d203cc8368ff70af600740638f8909ae074425b86dd0dc21b7c37786e90e0246c434b8009050a470427e8fbd068a417c2f88199010e0ba44a986a686c3254c15c41cd86c2073400f803d20c60e64948905c839b418c74581cd263a4164217848120d2333c1cc905c839b3fdc0038f891e52))))) (q (q (q (ReplayFast.packedGroup 6 0xcc98d800c869b00cc9ac863906c611dc23c80e10b46108420a855b0ece1b9c2e5819d8066186430e86a30c064f242ec402786c6009c351819d0752156a0cec0270d4604b42c2803306d216fc2d48c14825b0e741b1402780660da42df8363098e009c21793330ab5009e01984c706d216fc2eb8363070a174c25d85a908f611dc1ca85c7033a106401380ed17b60f0c09684ad069a138c22a438580660da42df85a906c6175c23c83850d460f3c8f685c70be2186430d83bd0ab6180c3a4842f07450e161b485bf06c600cc265932307520e742ad85850c2a0c4e02784430b620c4a1b4c5d706c610a462e87610d361d1c39891f506d2174a1b1c033264e1b120b1c26323d90566622803281d3168c0708384806700cc2dd85d701d205642df81630d8a10cc50e800c82c700cc1eb85d682b3109c0ac40e98066175c074815987ae1b12074c5bb06c6174c25c80330bae176401c83770e561e3c1dd804587a2171a019c5bb06c6174c0b185bf0066156c2ec80450d8a056400680e90836110c2c287430dba0e7439b86a3072e007c962804d0cbd01161e480450b8d05660b185bf0066156c25c847708f2464c219872b0e62205439b87030f3e2f9431c844327d64c942c2815913d900ce2ec83b30d8a10b401984b906ee344439a43b38792171c2ec804588f633643a686e702c616fc69380450019058e0b186c507660f242e343b388f60ecc2ec416380661cb20acc2cd08d605640b18397258e4baa1d9ccd91a221d321cbc47b08f2250a1b1c27b0d8a0e5c0068363076616ec25f8395084e4cc42df43b387b6175a1cbc27b079e0f6c1cb85ba8747049c3ba846c872f175c2e386c5097e10cc1cac3bd23424d321b4c3bd06c70f3c2e3435788de1a2440e4343877645a41b4412b81a21aac09543418042090219fc69d04310cf697a800085630be41584339897a16048a74333862e3dc218fcb6516da2d3c5cb8b688027004c1ab431780261f0a17fc01305fd03ce00980f28563004c1584313802613ea182c01309090b9e00983b2853b004c14e42df80260cca164c01305910b4600989f8856f004c4eb41c78026071a155c0130a210a8e00987868527004c305428b80260eda131c01304c50a060098ab684b7004c94f424580262ffa11dc0131b8508c600992de8453004c2cb4217802645c20bdc01302f5084e4cf84f71339080600987c3040d03460c180d083f74bdc38686c124b907e6168855083ef341c27e41f580261a241ba846f0c550576389815c83df109407141d58f7213dc7dd41d3816e0e3451d81b5056e07d42e841d18d3208ea00ac01505260c7a0dfc0130ad1053e170814e82db02440b68276836310b421780c482e305c475281b1263a3a720b8cea303623a740b883a112aa3a7a0d8c1bf07d206c40dfcea5074e3a8a004c6ef0dd200220d8c02d03623a7c1cc8ea28363398473a8e8d03a639542b186dd0dd206fc0b881b11d4e0fb404084e3166607541228e6b03de281c0e8856510220d7475041ef8a0e14240fb41d59cea020474681d50a1218120eac4e31d1a281c73a8081003a05c40d881d103f60e5a0e8ce751caa06c4753823d0482196c0f781d10a6a3a841ae85791d4507461c184ad040e18ec0fc41bf9cc2090c95b8d3128363a7a0c0c217270d05c67518e7502e206c4753801f1d4a12c400081cb07ae36ec1e481811d4106c675183db1b760f5474e8e75079e3a841d38ea507323a7ca0d808103960f7c2438e5483031a8472a4171803e08a20b6c1f3060a05c40b641098502258c799408f836e1562041d03f09aa40a2037c6e30f3e027a032c1810d5a0f8a009c06f00ca0d0c19e85290026028c40b401380260dec249803f25ca0cf41a1806500de0cfc2a09195040e472a037c0830cee19ac2ca406b83ce222a032c06b00ca33fa035c08f00d6004c0848cf300de33e41b58d8c8213042463a806f19f207440348c4b006a1dfc371879f0dba1d74047806b098205362ce80df0856027c665841080df023c035806f1a8e337a047cc7500d2312c260806f19be0d0419e8431011e33e40a6889b0dc60bd43cf8cf30546337499285f105cd053600981cb1115023e63a80691896130401a810903a21dfc37182f50f3e33cc99b82a319b901be0378cf901074c74009406f89e60b04009866b0cea10f4032936119fd019699380138026042403784f300c901be0d8801309e60d0419e806f01060ba45bc878b0c3a0532041c01309e606c45bc84f5002613cc0d8806f037e31d4047810903a22de43b28c4b1bba020c1e98cff038b096c99e41b180de06c41a1833f038a4d4c009801d011e0d0419e820100aa0ba42f883a900d618740ea8c9d00d2084a0eac0130212075400e84d7011e12d42bb84fd0f2a1e4437391b10ac60e8a100c1c50212069c19f867704020f8429b4201802613cc1a186770cd60cf42c78902838b023c100854318e207143c986a5124e32320e2c1090402071400981d509ae023c25a86710cd60d0433a833d05d217c41d4839d09fa01ac64285710c3a12cc0a68436840307141a0833d05d2042400984d7011e158c36f8697038a075425a8343067a17c427e8571096614a20e2c201002604240ea84f3034e07a46628c1718f2020412281c484030b040d841c58882011c68c41b1802613cc2044065834e) (ReplayFast.packedGroup 6 0x226c371879f0dba1d74016903f096e053481d4083821e4c74087932720863c6426080691cf200d40c79001207e077c36785f70dc61e7c04f903b06f60dac266808320820f5c1e488912066091416588151fe9043e0348e79203a07d41b9806903be043c73c425f8efe1b8c3cf9325013e07da12dd01d086609220fbc4d9207507d60fa812d825a14c20fac2ed1e3240740999042821f07d478c901d207e0ea481e810f085240ec99e886883eb21a4277834883df0f6c31441d780d2097c17f41d3898a0da20d0c069003e0cc4007827702e2147c4c340e38ba20354168409d8b9639f40624019921211ac00c4005800a027483f40af81ea20e2002d097000a1c1a04ec03f0342458a002c005263a41fa002d005003e00148538053015e3e4400081cb1e66158c36e86e903a6027400290a700a6425c00081cb1e6600741b9801f002e0e6484484e307da506c0278d990ffe038c0eb90a90bde0d946ee8417039a00f41d741d78b520e140f741d39f22090c95b8d3128364222002c1a1000a211c0f282f71071001684b857906e6007c00b81a11f223ccc136800506ba138c1f6941b01023f14848836907d64adc05e9353244215ac12d868b1205040e2f081f4813b0d7c2a04043917a4ea413f89868037215c5b68335041e2e140da89bf030a044c51c801b1272040c56892b7013a28ec5ba81eb03e602b45af8271026e07dc021865303ad040e4df820f170a215c5b6801d02061eb423a41039472006c49c808d137e083c5c285e3151615b41b88b74803728e41078b8510ae2db40da81771476074c1fc867300e62b445ba93b105720c7400d832706fe403a04ec93907f22dd4056885716da061c51d81f316be083c5c281eb036a28e4138813716da0cd44df8103022611d402182890e3202720e9c7a903a50e5e063801d04b20004568898f10ae018c56143959f862afa1bcca3d01f2270a1b4c513017a1432052d2d101490d9e9fe860e86c700ec12042f78d1a014c31841f7826e010c38c82f683b7076c25b81f6869f00744c441cd9ce60d3c00e800103963a4c74783a5074e0e6474b8e991d22138c66781cd1ca61e8c3b2434fa63a0d3c74c8e9307422554748434f9d323a4c1eb83a11d22000402d837b09224ff41c941cd839a02f4257434d80d203121a1c01d15a10cde2a68336867f10cc81143398226420a19bc0bd0b210cb62b591f881830fdc060881a8653107459991a885d7015492642458a3a0d9c8a783390b7a1b72110c57b0af239320e4c1d9261106ee2b68adc81ff06ec4be40f5875a02f605e800f021502f628581c90a1602f407a850101fe22bc22f834f0d1a120c0b493f908a903fe07f80f5017a412c283857103963c741bc8e070a0a14741e4903481ff03d405e90211e3a03fc1108e4a81ff03d40e5876501fe232a110c00f041251ba094c32b06220cc2086d01f10523c6a07ac00f0252141c05e919503ce079401d832d021a082428581cb06be1a3419f931d044247ec07a4221801e0f62094c0bd021a08fc05e834f0c8d04360f281e70a1604345998470821b003c8ca812903ce043448a84590a1602f4279821b08ea2b1c5618651131d0436007946f061e079c22c850b017a13cc0e48245021a1e140078221093d0436007946f017a22bc0f28a67021a1a340bc410d821a4c741944245817a22440f390010a161e1429f42218442091424a83ff069e2b9a122c3ff069e2be2110c3ff069e2b6210cc86d058d03ee8fa87350d6e03ea07ace731e1e3fec6ee80f5201604b417540a9841202a20e4c69d038b1a3410c4165964e1a62096c61901fe0c6425740ff8a16172a078c90303e60942076c1e9009a0722001c00301fd03a600183e480db000c03640c980060cda022c0030191010e00181648083000c3494033806608847894033807200d473b40279c8615dc722400d898e08ec2564003804e000c00689070d890036021855b000603a401984c709c6186428684af017a15c401386cd0ba600741a1804480070d8c02080430066000c074855b038a16fa001c0030b0a009c02785d9255e01a40f0800d0d9a197c09693490ac5010630180430ab6009c01d86a306c6000c01985850bb2013c020800d0d9e1b743ae812d0b7e110c0d78d5d01da03c4122806080830104013419d8e3a1da2021c04306c60ea43514043804e00ec00f929100860d8c217800319d2321c0acc01d0ec5010e006804302b21b12074c0030b09010e1ca800c8007000c02186c50736156a001c04300661b1400184c7073a1a8a001c033000616fc02186c5073a4ccc35140438066133c1bc80268007009c0018043250600ca001c6c50736156c0018429033a03a43af8739074506761b4800c8007000c39587370eba0e5c1ce8c5d0339000e23b8479069a103c206800309120dda0cec19d07470e741cb802700661a8c9e3801f07b2311a1a6c75f0e720e5c1ce819d073a1d7c39c83970066197c9e386a2833b32e41f48da0825b10a462e4027804e00341b4834d033a174c0198027001a0d8c2eb931b0b7e03a43b3869b0dce1cc48fa84210ab61864351812d0b0a4ce40e58b370bb10da69558638869b172c019419d8066172c23c83690b7e11dc1a68033004e00349ac863901c2103c3b386e706c606742ad839587520e6c3518585070b007c27a4369804e)) (q (ReplayFast.packedGroup 6 0x26607e802b0a8221a2008c01110d203f401589028023000407e802b073e116400881e1036a21a446e91fb1302282413f8375063d004600080fd005621a40f48251014a004407e81f306560d02008c00101fa00ac43482fb00224b14021809881fb03f43fa88dc81fb00ac03382e300f1029e19b8072814b000407e80a710d20294015833712064b443d240fd90d200ac0a283f2814b00ac1f980fd0132029c104839f00f221a426e861d0f9a377405240fd8056042a03cc07910d1026604c8b40814f00aca37409985fa0262052d0f10056042c5a080a5005600ec8ca80a701fa00ec0159195014e164450f8a39171e054448188d516da0c8417d8061055208cc008415186be05160dc8078814b0074015839f08b202940008073141a0514198927d15a2096427b8a1f25a2215c23a8163079a1a2c1718fb2814b029407ec001066e00ac0858099005600841af8042814b000419b8a1f130d02665a08eab07423ad2015c8690002003c01580d70146028404c92f10a510266434802b0146007403c88dd06be4fc2015c39f01fa00ac0c591e308fa068402a800100b6003c04c88dd03d2054407580a510a9054626581be813321a400e800f073e116416083530966283429d818f02a21b0c0c4402b81fa1c7c9eb800100b60174434800f25a21cec05c8925078a026403980210a9e34e435886d7005601a411640fd86ce28ac26e8001039621a400e800f018e03f411f8ad1044215e42a58fe081fb13740ab82750a961e32052c00106be017446e886927424ff40f48d39016606f428a80a50ffe13aa052c01d0c1e08fc9f8407980f2029407bc95d01410296052807925a203dc0398021042e03dc039807906a60bec01d855903e608cc1c040f7a32a0bec03c92d1071a00041a981b704a600ec30780a5004211d40d38250814b0a6403cc0010132071407b8903073e000407b80fd02aa0bec00b809923ce0c9460587cd02f61e940528079007612ca0bdc2fb25b613745a08987003a377450f4155804203f62a081a702f503de03d80f7004214a207bc01d073e000426e80990e76087c5688a1f00f6070c17682c108b21d940c780fd041603dc33d8154843f028c10bc60f0965082e0c785c101f9081e2518295040d07f62bb834283ef00745788395068e07da0fdc231083d07e627181d283ef155c2c141f587f247ea0c0c20b0cb206020f7d051067e39fa0efc61b17cd075e4818036839f124c8b141b7805606dc2d941c980d222f40b88931121e0c7447941c78bee3db205bc151016d070e0a8834e8303117419c408f897a0602028c05103f10046008808e815302a40004023803a072200ac023002905460508150837301ec1b7413d858204f20d5c0a10371058e0e181c702c5069e00e8397121d069694783212566148a0d0c07b18fd066e34481aa8323135c0ed418f803a15f20c4c01d158d05ee00e832282f32dac5b88b6f146505de05e8066806305dc01c80311c5d05de2d68f4c827f09dc198803e821f182430a82b6810b4bfc042817a820f29bc1a640fd803a2c3c4ac8af10142509a05bc01d282e2672050c14d00e6493405b8627071a00042e8824300e60bac05b82f3034e03f4083813f003a05dc56f8353003e003c06381cb0316043c168823121562bbc5888b0f039e061424780a108d61bf418a85c10c8a07ec12e414d80f60d7a09fc01d131d041e000807305d6041a087c2170ba1041e97a81a081fb0074039800102ee2b0a06ec7e70ef205ea05ac319008d028697587090f7211ac08385c915dd01ee007807b00020b7402e80a3273e21f432a822b27ae48dc1a9832506aa475c14e80a107aa0f82050c22b064a02cc0c48803047e02843ea81d7054501ee19e807b0d2250b40348a6f18160314058c2ef159501ee00080b100aa0664104818905c601ec10d81fd0e3e0d541998179049e01748eb806908e20ac4222874480f70b8c05881990412062406a807b06a6016c02e93cb027e05ec8eb829b08e102c601680b514ce007401b83d7016102a60cd80a8816b007401b83db07aa07bc1d3847e8153035c04d80e2812b12f41374083803a00da037c21f012900fe01f92e5263a0f5c28f859104360904568406b80de226a023c4c706d100de0359043264e01a473c8047207a020c01b81270002079c80040379e3201ac8218083098e01a473c901d006e011c185903d016a400405486b301fa359406e903b1fea46a405d895307da113415e80af83ca02ba05ac02d010502a63718387039602bc05a406b85da01ac034825b1cf101ae023903d015201ac81f85f5000201a473c8f1908ea1304023903d0862072c170889b0dc60bd43cf903b264a1362054c03f1e3213040348e79006a011c81e84310b72400413c85f9024e222c26482cb0abe02f40f2823703ed020e1f3804785da011c1248047203a020c0348e790866410c30e8471010601a473c802d008e4074214903b088621a2023c083005a40fc78c84b700d239e401a83531f06135c0c882ed264e410c023827b07ae0f248208891048a40ca023c08305da01a473c8f19264e410c44d86e123621b743748737005a40fc25b803506a63e0c26b810f06f60dac24984cd2052410402381b31a620a9412180a904be17c42388439071213dc0d291bf048d043e04182ed00d239e478c93272086) (ReplayFast.packedGroup 6 0x2417680c70412008c7228f6b226e12dc0a980788047007c06c800905da031c10483c90046390c7b4865d2249008e06c8009079201a4017801f018e082425880e71bae3d7c011826081cf036400483c900d200bc176820926ba1b848d880e7008e38f2073c20901b20bb4034800909620f2400780c702a63b1c01b8577130d0366176800100ba21f4051801f06e6003c104822b01b2039c010807b03c212cc18380fd010e2a9c310831b0f320ee4174828b0526040c3b280690049040e09a8f6681cf007c1a480a301b203869fe8f9281b30dcc0084091865602440b840d3858619cc9f084e9027902fe0108350816f117c002407f81c2065203cc3c9224d01de01b8591048207f2023cb45006d00f695180468047024c01b4009806e01e4040802300f20024014c1932835008e0118037007a002403c8081017a240a011c7f5005241ec0f3800980461edc8788079006e002403b8a1f0042025c5308081037607a401084f7020611d203bc077001201fc0108079012e00a4050c1e1256e183a03fc023001201e487880771c5e025c53080290396090c01b907b041e3d341418347216608d487988d9012901de03c803d11ed00a603c8081006d00260508029001207841af400980520d1401b8077143e43cc0e590f100463e5c0048fdb00fe17ac22b407f80f2013c01e802306c60182004c5e900121bf203bc02120f6008c01481cb21e201e401b8f4d03d24d144e082a50d2a02841a28077047201fc717937b02761b8a03fc0210be24ad40904077804201e40f493450046270434a8f93037a013c01e8017087607441329195040e01dc0694029807a00dc01482ed151205ac50f40798002008c19b807f00f2028601e81d680ff1fd483d81e7002101e600081cb00fe3d3412190d9007a00dc00e80a107e601e40f28f97185a34c2050c02d002101fe968802300fe0084239407f9e9a00dc83d81d90062090c86c801d0022000403c914f0dba1ba469881e51f2d01e625e84c100fd00f600f802b003e000403c81e9004600f406b822b02d2053405b93450142099c05f862f0d62016409440bf807a05a403c80b70142007c00081e9268a099c7c980d7004647a405f823f01fa0c449a840bf803e000401e80d71e9a072c8788023045638bc063823510e23f6a05bc03d01ae00c401b801d1e9a00040e5801f21e24d743708701018e090c0dd856f05d643ca050c01f000201e40f4907b007a035c0188037003a3d340e590f126ba1b8c387814d001e4d141529409022a13dc13482d880f300f406b8031006e00747a680010396007c878935d0dc21c040b4814d001e031c011802109660d4c87983dd01fa287c0438f970ade135c121801103b60c6c2f883b905d100f6000803d003e03649fe805b016600441c98f9309360594935403d8146008e01b801d141a02fc0c490f3004241ec8788023007a2b4403c80a102ea078c27b81f680f3042c05b403d806e000403981c4804702dc05f8037004601e401e804d032e01cc27789c127f20ebc073886301424b1205bc037003a283405f818900e63abc0ba81a1169202dc07c81ab122d068600e90f300424fc483d4175817e0624879816b80420d7a0aac15704a1034e0908474817f00040f2802280ff43d405390f2804700dc000807303420694129825702d605d405f807f03ce4adc121801f002e3d347cb81cb006e41eca0d90d91a621bb437487050dba008c757803d02aa034c82b828f21d9069601b8001034202f400f8258834300040c490f3031f00840f441898a7200dc878859103f905ee95b919c82cf008411f403f865600fa0b2c0210691058624e81fa82af003c050852882ab039c1b683170ab105160ee876481ff01a407f41318c3602d208fc029006d03f61f7823e81e706e41af40e580d2261c0e64053817a31a2010c0210a9a0f540008021017a31a42f381c4807f024401f402583622d32010c02507aa0f6c0108bbd003e4ff49fc802a804b0394079827b0042009402991d700260004171847101fa01a408384430289014e0348001004a26ec01091d700260b741718107003a014c36a803680a7261c45e8c2300c611d2012c021177a047c174813100a621440b0833104ee05541c7802482ab0f3c0604131823e0ba40108bbd08de004c99d8078823f0084000853905c2047c0aa827700d207240838171003a261c9d486f70816278c0988bdc82ab0084198411f80420cc40aa811f004200040098011088617b413b81e1021646540b292b702e2145c0f88a6e823f055408f85ed0002463440a89e082ab0004170802108e210fc00082e108be11c4010802d020e0a8457540ff8a5a03fc062415180d222f40e640478802471a006c00d0c26011a083c0b1020d014e02989a6828b007443640a7817a2f9c30986070502007c00b87590b4e186405384c7028a20dc1ac835f09060cac0b3830c828b007c05e8be70c26181c14083830eb216a42818619098e0adc21d835900d20f543638209017a05140b68903267602ea0a2c171008606a422d9012814f02f40ef40a5823a0d2a04cc6871511012609c81a4802300ac008809925a203f40244099814e01e600892d10132158400080fd00f207844348b4909d6237203cc01125a202642b08b4900f20d22008c869014a0042053c3370001029600080a70389))) (q (q (ReplayFast.packedGroup 6 0x8441f38869067600e402a8041074e3c7c822810520a101068118f13204e380481285f70aea025201cc209033a4aac436862313161c6c08685f7074e01ac78940338146003a015c00f014600ac00f93270692038400f80108057000402e9283003e01d460583e6801f00cc015807b00020784010801f001e02e495b93fd0b420cc42b38ad104ee147a019c03300020174941801f006601044248038808300ac019861d003e00e618c93f9002100ce015803300f604fa019c03300ea00ac01b800100b6017403d8021003e003c01c93d7008e299c56893a1016602e41b681ff06620c245068051229500e6000805d01ae035411440338056008403a801f00be00dc00081cb03c200cc01c804f01ae0354054809b0346010436e819927961c0c2e882f1046221b4086882900fe3fca027c01f00ea00ac0108001039600dc01c8041008f0fbc14b93a0808300cc02f81a3008218040f7898a808301041d3902480831b848d88575074e023c7d840399e3e0e9c789402b8002007c015834900b6007c1ba86890316270400883d7264e478c075402b80ea00dc020801f001e0184015804f1aba4fe41d5849b177a0c6403383dd24d60214388844b089a011c1af803880cf0c6400f818b00ea0354182835f0422058410c40618172062c020801f0056011c9fe8001007601f469c835f01c601842d0819d06c247ea030c0b9255a037453040478082007c03a821080830d7c09f4039823a0b1a018cb35084e10cc7674027801e05dc05f400d801a009c07a8e42804f003427980be801b009c0238373001a00c470a80211c8a00e4721803700ee07f41ee8023047e17ac44e4039806200b470a40318062007c0204031808e00c41608e43075200e472040418fea0034013889d006d00e670a8dd71c86089c01c4031808208240238dd709860dcc01880610396453c3b286e50e6601a46eb804706e636fc2178e41025a022400840618082008c033404180c2020c568800d008200dc039856502c6475a030c027001a020c568804706e60f741da8041131a235c13580cf0d521ddc506899b23a22682020c08315a2011c6eb8027003e390c1d4821309f2390430e81210ec900360208e41008e00341cd8e36801b0104720804701b20104720824307f6375c02384e32836007c8b6856d07860034723842d041a20a2020c0010486010471b81cb008e375c2618373006200dc00e8080808301040238373004e298422189bb101a18740904041806e090c0238dd709860dcc018801d008238dc03081cb0103453c36e86e91a62378c023837303ca0042030c04706e6051c0084041810200740238dd709860dcc01880270396453c36e875d00ea0c0c04b8a610872112c2218e3f0082166c03081e9009a4b140808dbe80c338fc0238373025a06b4723880d089e32a46df91571c1d0106023837300420282013c047017a009c6eb84c306e600c40308e1505aa068c372873308d6390402083ad044e004499c8088817b011c0138dd700c2385416a8828808302f40238dd709860dcc018802700c2385416a81a30dc21c0436e875d05a6309c0968e4301b600dc026807505f64b1427b8011035e36fc142855d0216270471f8123024a02ac066843901be438c354840f0272010206dc0bd025a01841a440bd808e375c26183730062009c0308e1505aa068c36e86e9059a17c472382270bf202f4720838b1bc606cc4148e37199e2032030c00100423914023837303ce078472180370b220f740fe839d0966008c07e8e37010e013c0bd806101b6119407840278236390401381290c3a11d2094c0830236390401381211c2a375c023812d028a390a090c047025a390c1ce810b1c6d02260968e43008e36fc04484290c2a0c4c71f410b809e011c01b834900ea0cec96284a6804f011c7238027003e00dc6eb801d1bba042c6df40278242000402383730062375c0108e4303c200dc4488de3004e0642090ce430236390470a8dd70073011c72384bf00721bcc1ce86e50dc638dc399879f02424cf424e8caf232636fa090ce47008e0dcc71f880d2715046e023811b1c8e048470a813101b104860238dd7006e00740ec84670ec9046e6eb8047085a03de0ac803681b30ea472140479c5e4c9c6eb8e4701b2011c72140d9a63a38ba023c0691b7e38bc1ea8e4505da226c1e48e3d0dc246c402340bf8b22014e0298001017a040a029c001017a014c010827280a7014c000408998920ea41d38e411b7e11c421484431c7d01e649c82b315a101ae260806a80eb03dc06c8079045601d403c814d01b2022440193fd0127000402e800f03160874344806905ce04a43a2408980f20364000805b00ba4f5c00f802100aa05940908d39011202fc08d40858726062c24d8085078d01d60498075029a003ca0480e48243007c08ac1651f26040e1ea8010812703640008079029a017438f802106a608fc01080e726a60c1c0c581cf040101d606c82ed00f20534011871f003e15ec2bc83fd00ea00841a98221047e024c243912f26a6039e17c82e9057e07b433380e680eb01e401183fd0af6036400f82ed018e040c8558e1900aa3f1c79a854b00ea1d2c1e59092820701e401183fd01b2053408a826927fa2d92073c471285903660518079829a055a017cb33083a0a22011c0a301b200241ea801f01b2) (ReplayFast.packedGroup 6 0x2db45b8867d00261d043d3930716324b441be8b6708ce0ec2009c7730efa2dac0bc8a3316ce101c0c086c716d100465b2802716da11d403089b702b6018c58c8b4f07f20002006c0d1136d002e5b493a9022600260c1812a800f12e4036400582d6001c2e58009000e00540078053000a00dc0fa807e800b0054029800d0016005400780050042030c2b692b7127645b4968825507960cec11a816f146241ba004c2ed000e005401082230b9614b484e40078012002c00a80210d12151c2a78069000e023a006c07f006d002600a800f000a014c09680090ada05ac066800d00b2040a006c005025a063a005c00500a6002c265810f10b1002e029800500262ef4007802100160f3c00b400b80a600140098bbd002a003c010847500160d6c0c683d507b60f3c008800d22da514403c812f09ee3fa489c80b1042a00ca00ac02106be005200bc6b10181005600b8005002a04b41ea801108de22ec99d401580a6008c010853900ca007c00b80690032073404882c5059e00542018b8f14722604544832100362e1c03f8d3a802b001423786890042017c02d87e50bc6066c00a80810152106c502401780a6007c0118021038203942018016804701842018b6c803f26fc201805c8033261c2018088801f003c02980c6802f01f405f400f80d2001c08a400b84ee0cc415a400582d6014c0028155001e0084005801706ae0fb4002816b07aa0cc413b84fe802f001400780530c950016007801703f24c7405d8005001e131400b805303f202bc98e93a702d601fc95b8253018e08d40b68224802f002c01092fd0bba177c043400f801e002c010862d00a611d40b5807f0aa5003e00583d5055e05ac010862d000a014c23a8109001e154c00e8155010a02e47f18235039607a4037819f009a23f436e86e50dc613dc38186b50f3e47ec0119081215a41541df81cc801f00841ea800f012e0812007c00b004218b423a816b00a6003c01081e900160084316816b0afd003e04285528017172c029800b014e22ec4cc400b804218bc004c6890476301a002c00901360a7c2d7849d1252014c010835f25fa074c00281e90fb6002a002c00901360a7c24e80210b5e24a497e81d3235200841af91fb000a014c02680b30046109413c8b7d001e09fc051400b800a006413c40098042002c17292b523ae008400582e507aa01a440a811d231a0022005c021098a002c2f192fd0b56173a005c1d300421394029814703f2046405391d707aa0ca422f8069014a0012004c34b016d001e000800b000e00240f28027025a00dc5f384c705be01cc00b91d700fd005e00b91d70655005e0f980568017009c98e8007025a04c401b8be7014e198c0aa807f047a00a402582248013001c01b8027016a16ac05381e5098e04c498e86070102184c15583dd007608dc2d584c701020b241438503026204b408b807f014224a400b8140800f00b498e800900f6002c1d681cb03ca00dc00f8829070e00c436e86e3199e1ba43878025005e020c0038d308107444c2198eba805f2ccc0178470800f090c0188027235201fc1a28007054e0b5c16c8b5502b6017a012cfa708663992003c00708663a1200fc00b075a07940e5807b263a00244ef8f6d1cae3bcc25f91930fc21cac39a87311e4e1ba435b879f004a3d5c0d982a523523d9400f82cd013d009698e800923261cac3ae8ccf07da0fc47b2400ba63a002401280f7263a002403d8f6d00163d9a03dd31d01061cf2005c42d097e17e41b9845913be033c1bb87350d3e1b9c03d80d5024e002a06ac0f71cad002e25f89df06ee1cac3c7837309e2002c07b8599091a080ca0d83df05223d7c1e18081000101ee22c8027028e0e2c0e580370346395c101812728360b6c95b834500f5033e25f85c280673da40e38f30801f003c01940cd801e047a063c00f0f4901e60078078817f003c0a84017802e0cb2021c00f008500660078018817b003ca3740b9801e03c2032c00f00c9012e007804a8167003c9e040a9802e15aa051c00f0b49028600782588137003c17d4095801e0aea049c00f1411023e00b824a8113003c45e4087802e1ffa042c00f11a9020600b875880ff003c481407d801e1fa203dc00f108501de007919480eb003c4734071801e24d2035c00f125d019e007893c80c3003c498405f801e24b202ec00f11b5016e007890080ab003c4874051801e247a027c00f11d5011e00789388083003c479403f801e24da00bc00f002d00e609c91d1234a0522019c95b08d6238a015c00f12a9008e00792c4803f01c49be8f64801f003c019801f0042059c011830707de021c9fe803324d5008e0078033003e0084401800102ce0784115814d0e3e4ff44ae803f0126039a00fc001039600cc015800f041201d400f80c700720f5402f80231bfa3c3c0a983c91ffd008e01c83d50072007c1a48033001e008c104807500823c7c6e68f21009e1e5c3c78b3f1f260f7c66c8046809f4704023c3c91e2d01060158075003e0d2400780330046010402383a101c240c2023c041005601d400f805f007200040e58033001e008c10480c70bee067c37086df23621a5c0238e0b02a60f2481c40478aea4c82020c02b00ea007c02f80390002072c019800f0412031c7048153079240da01cc01f0692003c0198001039600ac011820900ea)) (q (ReplayFast.packedGroup 5 0x3423a805d01e6019c004804100e200fc00585790091003620180670be201c400c80690139001e079800701120274033400781e6009c1af91e7003a041c192830f08ea0b0413e80ff05ba001c73e89c3147a2d8c5ac811101f20112003c0270d020c3c16080c5000e00342ea85ff0f721eec3d889b506f218dc06485730c91003661189b2800f13dc0134005800a001c10480bc800f00ac1c88a6703d6007400680010396011c330801f0582010c034803d08a204cc6e68c73000d007e016801f003a003444c803b006614f45f782d306be2f22016c0470cc200ac034802c808f007c2e5404384360824077832e803f299c00f80430c3a011c3318615025a08240008349065e0be41808b8304c6093407640478086007c096861d0412086c533889913aa0c9c131804703d201dc4bf4047827a093406940438056010c00e800d041206e410d866107222264034832f08a203bc3f0803c8087231c10d403d803a00f2016c45108660e4200fc0050056007400683911c9600b444c80431b9a011c0348451024e03ec046804f0a7a007a023c02b008e0e42021ce4b00560e440218047885e01a422840438002072c4148390805b00ac1c88e4b005a0ea48a8403d9e1a08bc6fd402b803a003498e802b22a200dc01e822f167900f61d08e02807727cc29e8032804f00bc04e80128033009c00c4035804e031a019c02716f900c60138ad0805f009c4c34029804e02e2012c0270129008e01389808043009c03f401f804e01d200dc0271471005e0138046802b009c4df4013804e2e3a008c027170d003e0138042801b01a47408001001a412c007904f002200ac0a140119d020004006904b001e413c1d49024801f072c98e8f2100224092006c00f263a0032007c00103963a048278f21006a003c39a86e70efd003e8278037001e00ac1d0902e802310bc414400d801e1cd43738e81204a3c84006812d20a60bb444d400fa04a3a048c99053025a003682783a7006d002e0c286350cfe0c8407c814a80130184519801107be003c0138013011602345638009055a01fa004cb7100c2009c5b680110aaa1004056800922ce1eac357800c8013009c5b68b710cfa0184519817f002202b401e802716da13dc23a801100c228cc0bf8b710cfa1b2c5418401015a0f7c4db93a9001600240a7828c80272dc45b38061004e2db40088401136e4ea4034846706e23b4404e846f16d10046013802316ca00440308005004e2db44db801309e613e45418b6708ce4ea400a8b1900fe02ac004800b02220dd41708b4e802b2dc40138b6d275201a4048893b158e0cc413b853d2195004e03089b7004e) (q (ReplayFast.packedGroup 3 0x1400d80130002061c01a916d076a0044001802f019600e2002c3450042000e00980150036004402480328003000400180f3001201740338041000a01c4024803e800b000c0798021000a003c03480bf0122024c014886a800b0b0400180f300120174033807108ce1b0c02040038002007c00e80190d2211d400b80670cfa479c3fe805f004e01440af80050582017402a8325008201ac31b813709ee11ac7dd800301d205743dc402788ea00643fe805f0baa479c00b80670cfa155c002805d00aa0c9403580c903a9007e6aa8018803b01040be805c80330024020847500ba019c3c48070801b01a4013400b8806) (ReplayFast.packedGroup 2 0xc0048005006e0d7c03480f30b9611d400080071376009401982dd0ea90016001800901e6002c006803280070004001827f001600da001c00308ea006c00a80130f1200ca001c0130cfe0bb404c8001002a006c002800302e600c41a28069005e00cc048846703e61b0c43580228007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31834 : (runProg 6 (evenMask 217) (s31834,get4 s31834 0) p31834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h110 h112
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31834 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4052 u76 76) u78 78),(R (R Z7505 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z1071,(R Z5057 u78 78),Z1071,Z1071⟩,⟨Z2040,Z5935,Z2040,Z2040⟩,⟨Z3094,(R Z6949 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4402 u26 26) u90 90) u109 109),Z7649,(R u65 Z233 65)⟩,⟨Z1203,(R (R Z5222 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z6194 u82 82),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨(R u63 Z3269 63),(R Z7093 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4770 u26 26) u90 90),Z7761,(R Z485 u26 26)⟩,⟨Z1482,(R Z5400 u106 106),Z1482,Z1482⟩,⟨Z2680,(R Z6399 u88 88),Z2680,Z2680⟩,⟨Z3547,(R Z7193 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z761 15),(R Z4926 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1771 36),(R (R (R (R Z5571 u26 26) u90 90) u106 106) u126 126),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2882,Z6627,Z2882,Z2882⟩,⟨Z3741,(R Z7311 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4100 u76 76),(R Z7526 u88 88),(R u65 Z27 65)⟩,⟨Z1088,(R Z5089 u78 78),Z1088,Z1088⟩,⟨Z2138,Z6067,Z2138,Z2138⟩,⟨Z3115,Z6984,Z3115,Z3115⟩⟩,⟨⟨(R u102 Z286 102),(R Z4528 u106 106),Z7676,(R u102 Z286 102)⟩,⟨(R Z1286 u90 90),Z5266,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2533 113),(R Z6230 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7120,Z3372,Z3372⟩⟩,⟨⟨(R Z562 u76 76),Z4800,Z7796,(R Z562 u76 76)⟩,⟨Z1516,(R (R Z5429 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2717 49),(R Z6467 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R (R Z7213 u82 82) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z887,(R (R Z4951 u76 76) u126 126),Z887,Z887⟩,⟨(R u36 Z1824 36),Z5605,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2930 49),Z6679,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3826,Z7367,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4188 u78 78) u126 126),(R (R Z7550 u88 88) u104 104),(R u65 Z66 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5121 u78 78),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2214,(R Z6102 u82 82),Z2214,Z2214⟩,⟨Z3182,(R Z7017 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z344 79),(R Z4668 u106 106),Z7702,(R u79 Z344 79)⟩,⟨Z1394,(R Z5326 u126 126),Z1394,Z1394⟩,⟨(R u49 Z2550 49),Z6291,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,Z7142,Z3437,Z3437⟩⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z4831 u106 106),Z7841,(R (R Z669 u78 78) u109 109)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5493 u106 106) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2776 u38 38),Z6539,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3656,(R (R Z7241 u82 82) u104 104),Z3656,Z3656⟩⟩,⟨⟨Z964,(R (R (R Z4977 u26 26) u76 76) u90 90),Z964,Z964⟩,⟨(R Z1896 u38 38),(R Z5732 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2977,Z6895,Z2977,Z2977⟩,⟨Z3862,Z7425,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),(R (R Z4314 u26 26) u90 90),(R Z7615 u104 104),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨Z1187,Z5197,Z1187,Z1187⟩,⟨(R u36 Z2251 36),Z6150,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3242 63),Z7057,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4743 u76 76),Z7739,(R u1 Z426 1)⟩,⟨Z1429,(R Z5351 u126 126),Z1429,Z1429⟩,⟨(R u113 Z2622 113),(R Z6358 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3491,Z7165,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4897 u109 109) u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1659,(R (R Z5530 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u127 Z2840 127),Z6579,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,(R Z7267 u82 82),Z3701,Z3701⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z5011 u76 76) u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1978,(R Z5830 u109 109),Z1978,Z1978⟩,⟨(R u127 Z3050 127),Z6921,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3885,Z7451,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4060 u76 76),(R Z7510 u88 88),(R u1 Z8 1)⟩,⟨Z1076,(R (R Z5072 u78 78) u126 126),Z1076,Z1076⟩,⟨Z2084,Z6031,Z2084,Z2084⟩,⟨Z3100,(R Z6956 u88 88),Z3100,Z3100⟩⟩,⟨⟨Z244,(R (R Z4411 u26 26) u90 90),Z7655,Z244⟩,⟨Z1235,(R (R Z5232 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u49 Z2511 49),(R Z6202 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7105,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4782,Z7770,(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1496,(R Z5407 u126 126),Z1496,Z1496⟩,⟨Z2688,(R Z6423 u104 104),Z2688,Z2688⟩,⟨Z3572,(R Z7200 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z792 79),(R Z4935 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1791,(R (R (R Z5579 u26 26) u90 90) u109 109),Z1791,Z1791⟩,⟨Z2886,(R Z6642 u104 104),Z2886,Z2886⟩,⟨Z3773,Z7331,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4120 u76 76) u126 126),(R (R Z7532 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1092,(R Z5099 u78 78),Z1092,Z1092⟩,⟨Z2145,(R Z6074 u104 104),Z2145,Z2145⟩,⟨Z3119,Z6989,Z3119,Z3119⟩⟩,⟨⟨Z300,Z4544,Z7681,Z300⟩,⟨Z1364,(R Z5304 u109 109),Z1364,Z1364⟩,⟨(R u113 Z2537 113),Z6246,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z7127,Z3392,Z3392⟩⟩,⟨⟨(R Z586 u4 4),Z4811,(R Z7802 u104 104),(R Z586 u4 4)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5440,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2732 113),Z6491,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,(R Z7226 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z922,(R (R Z4959 u76 76) u106 106),Z922,Z922⟩,⟨(R u36 Z1832 36),Z5640,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2946 113),Z6687,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,Z7387,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4210,(R Z7558 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1155,(R (R Z5137 u78 78) u126 126),Z1155,Z1155⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨Z3199,Z7026,Z3199,Z3199⟩⟩,⟨⟨Z356,(R Z4692 u126 126),(R Z7715 u104 104),Z356⟩,⟨Z1402,(R (R Z5332 u26 26) u90 90),Z1402,Z1402⟩,⟨(R u113 Z2570 113),Z6310,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,Z7146,Z3454,Z3454⟩⟩,⟨⟨(R Z693 u46 46),Z4851,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1623,(R Z5507 u126 126),Z1623,Z1623⟩,⟨(R u102 Z2791 102),Z6547,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3666,(R Z7247 u82 82),Z3666,Z3666⟩⟩,⟨⟨Z969,(R (R Z4984 u76 76) u106 106),Z969,Z969⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5737 u106 106) u126 126),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R (R Z3013 u90 90) u126 126),(R Z6901 u82 82),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,⟨Z3868,Z7432,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z4340,Z7626,(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1191,(R Z5203 u109 109),Z1191,Z1191⟩,⟨Z2258,Z6165,Z2258,Z2258⟩,⟨(R u127 Z3250 127),Z7067,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4749 u76 76),Z7745,(R u65 Z441 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5366 u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2633 113),(R Z6367 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7172,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R (R Z4907 u26 26) u76 76) u78 78) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5536 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),Z6594,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3713,(R (R Z7275 u82 82) u104 104),Z3713,Z3713⟩⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R Z5033 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2002,(R (R Z5844 u106 106) u109 109),Z2002,Z2002⟩,⟨(R u127 Z3061 127),(R Z6932 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z3976 u76 76),(R Z7471 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R Z7515 u88 88) u104 104),(R u65 Z19 65)⟩,⟨Z1080,(R Z5077 u78 78),Z1080,Z1080⟩,⟨Z2107,Z6042,Z2107,Z2107⟩,⟨Z3107,Z6970,Z3107,Z3107⟩⟩,⟨⟨(R Z270 u38 38),Z4426,Z7662,(R Z270 u38 38)⟩,⟨(R Z1260 u26 26),Z5239,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2525 113),(R Z6210 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7109,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4786,(R Z7780 u104 104),(R u15 Z518 15)⟩,⟨Z1502,(R Z5416 u126 126),Z1502,Z1502⟩,⟨(R Z2696 u100 100),Z6442,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3587,(R (R Z7204 u82 82) u88 88),Z3587,Z3587⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4939 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R (R (R Z5586 u26 26) u90 90) u126 126),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6651 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3795,Z7338,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4132 u78 78),(R Z7538 u88 88),(R u1 Z41 1)⟩,⟨Z1096,(R (R (R Z5103 u26 26) u78 78) u90 90),Z1096,Z1096⟩,⟨Z2152,Z6082,Z2152,Z2152⟩,⟨Z3123,Z6995,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z320 15),(R Z4624 u106 106),Z7688,(R u15 Z320 15)⟩,⟨Z1371,Z5314,Z1371,Z1371⟩,⟨(R u49 Z2542 49),(R Z6266 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,Z7131,Z3399,Z3399⟩⟩,⟨⟨(R Z590 u4 4),(R (R Z4815 u26 26) u90 90),(R Z7822 u104 104),(R Z590 u4 4)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u126 126),(R Z5457 u106 106),(R (R (R Z1552 u78 78) u90 90) u126 126),(R (R (R Z1552 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2743 113),Z6510,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,(R (R Z7231 u82 82) u104 104),Z3637,Z3637⟩⟩,⟨⟨Z940,(R (R Z4965 u76 76) u126 126),Z940,Z940⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5655,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2955 113),Z6707,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3847,(R Z7401 u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4260 u26 26) u90 90),(R Z7565 u88 88),(R u65 Z126 65)⟩,⟨(R Z1176 u88 88),(R (R Z5147 u78 78) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2237 u111 111),Z6130,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3203 u46 46),(R (R Z7039 u82 82) u88 88),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4728 u126 126),Z7724,(R Z378 u4 4)⟩,⟨Z1412,(R (R Z5337 u26 26) u90 90),Z1412,Z1412⟩,⟨(R Z2593 u82 82),Z6326,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3460,(R Z7153 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z697 u46 46),Z4856,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1631,(R (R Z5513 u26 26) u90 90),Z1631,Z1631⟩,⟨(R Z2801 u126 126),Z6562,(R Z2801 u126 126),(R Z2801 u126 126)⟩,⟨Z3683,(R Z7254 u82 82),Z3683,Z3683⟩⟩,⟨⟨Z974,(R Z4994 u76 76),Z974,Z974⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5742 u126 126),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R Z6906 u82 82),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,⟨Z3876,Z7439,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4364,Z7638,(R u1 Z201 1)⟩,⟨Z1195,(R (R Z5208 u26 26) u90 90),Z1195,Z1195⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6174 u82 82),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3256 127),Z7081,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4753 u78 78),(R Z7751 u104 104),(R u65 Z450 65)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2645,(R (R Z6375 u88 88) u104 104),Z2645,Z2645⟩,⟨Z3519,(R Z7178 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5541 u26 26) u90 90) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,(R Z6603 u104 104),Z2859,Z2859⟩,⟨Z3719,(R Z7285 u82 82),Z3719,Z3719⟩⟩,⟨⟨Z1048,(R (R Z5040 u76 76) u106 106),Z1048,Z1048⟩,⟨Z2022,(R Z5854 u109 109),Z2022,Z2022⟩,⟨Z3071,Z6937,Z3071,Z3071⟩,⟨(R (R Z3996 u26 26) u90 90),Z7486,(R (R Z3996 u26 26) u90 90),(R (R Z3996 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4080 u76 76),(R Z7521 u88 88),(R u65 Z23 65)⟩,⟨Z1084,(R Z5085 u78 78),Z1084,Z1084⟩,⟨(R (R Z2130 u106 106) u109 109),Z6058,(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩,⟨Z3111,Z6979,Z3111,Z3111⟩⟩,⟨⟨Z276,Z4460,(R Z7670 u104 104),Z276⟩,⟨Z1280,(R Z5261 u106 106),Z1280,Z1280⟩,⟨(R u113 Z2529 113),(R Z6222 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,Z7115,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z551 79),Z4796,Z7786,(R u79 Z551 79)⟩,⟨Z1509,(R (R Z5420 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2700,Z6458,Z2700,Z2700⟩,⟨Z3595,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4946 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1819 36),Z5595,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2912,Z6666,Z2912,Z2912⟩,⟨Z3813,Z7356,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4148 u78 78),(R Z7544 u88 88),(R u1 Z45 1)⟩,⟨Z1122,(R (R (R Z5112 u26 26) u78 78) u90 90),Z1122,Z1122⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u63 Z3140 63),Z7004,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4652 u106 106),Z7695,(R u79 Z335 79)⟩,⟨Z1389,(R Z5320 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2546 49),Z6275,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3432,Z7136,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4823 u26 26) u90 90),(R Z7831 u104 104),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5463 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,Z6530,Z2753,Z2753⟩,⟨Z3644,(R Z7237 u82 82),Z3644,Z3644⟩⟩,⟨⟨Z950,(R (R (R Z4971 u26 26) u76 76) u90 90),Z950,Z950⟩,⟨Z1891,(R Z5725 u106 106),Z1891,Z1891⟩,⟨Z2965,(R Z6887 u88 88),Z2965,Z2965⟩,⟨Z3858,(R Z7408 u88 88),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4286 u106 106),Z7596,(R u65 Z130 65)⟩,⟨Z1183,(R (R Z5191 u78 78) u126 126),Z1183,Z1183⟩,⟨Z2242,(R Z6142 u104 104),Z2242,Z2242⟩,⟨(R u63 Z3237 63),(R Z7048 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4736 u76 76),(R Z7734 u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1416 u26 26),Z5344,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2607 49),Z6346,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,Z7158,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z730 15),(R Z4886 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),(R (R (R Z5520 u26 26) u90 90) u126 126),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u63 Z2823 63),Z6570,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3692,(R Z7260 u82 82),Z3692,Z3692⟩⟩,⟨⟨Z981,(R Z5006 u76 76),Z981,Z981⟩,⟨(R u102 Z1969 102),(R Z5751 u126 126),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3035 63),(R Z6912 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3880,Z7445,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4392 u26 26) u90 90),Z7643,(R u65 Z225 65)⟩,⟨Z1199,(R Z5215 u106 106),Z1199,Z1199⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7088 u88 88) u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z472,(R (R Z4763 u78 78) u109 109),Z7756,Z472⟩,⟨Z1478,Z5395,Z1478,Z1478⟩,⟨(R u36 Z2666 36),(R Z6390 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3540,(R (R Z7188 u82 82) u88 88),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z754 79),(R Z4921 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1757 102),(R (R (R Z5565 u26 26) u90 90) u126 126),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2875,Z6618,Z2875,Z2875⟩,⟨Z3735,(R Z7292 u82 82),Z3735,Z3735⟩⟩,⟨⟨Z1058,(R Z5045 u76 76),Z1058,Z1058⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z5867 u109 109) u126 126),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3087,Z6944,Z3087,Z3087⟩,⟨Z4028,(R Z7501 u88 88),Z4028,Z4028⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4054 u76 76),(R Z7506 u88 88),(R u1 Z5 1)⟩,⟨Z1072,(R (R (R Z5059 u26 26) u78 78) u90 90),Z1072,Z1072⟩,⟨(R u36 Z2049 36),Z5943,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3096,(R Z6950 u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4404 u26 26) u90 90) u109 109),Z7650,(R u65 Z237 65)⟩,⟨Z1204,(R (R Z5224 u26 26) u90 90),Z1204,Z1204⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6195 u82 82),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z7094 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4773,Z7762,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1490,(R Z5401 u106 106),Z1490,Z1490⟩,⟨Z2682,Z6402,Z2682,Z2682⟩,⟨Z3553,(R (R Z7195 u82 82) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z763 15),(R Z4929 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1772 36),(R (R (R Z5572 u26 26) u90 90) u109 109),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2883,(R Z6631 u104 104),Z2883,Z2883⟩,⟨Z3756,(R (R Z7313 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4112 u76 76),(R Z7528 u88 88),(R u65 Z28 65)⟩,⟨Z1089,(R Z5091 u78 78),Z1089,Z1089⟩,⟨Z2139,Z6070,Z2139,Z2139⟩,⟨Z3116,(R Z6985 u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u102 Z289 102),Z4532,Z7677,(R u102 Z289 102)⟩,⟨Z1287,(R Z5267 u126 126),Z1287,Z1287⟩,⟨(R u113 Z2534 113),(R Z6231 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7121 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z568,Z4802,(R Z7797 u104 104),Z568⟩,⟨Z1520,(R (R (R Z5430 u26 26) u90 90) u126 126),Z1520,Z1520⟩,⟨(R u49 Z2719 49),Z6474,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,(R (R Z7214 u82 82) u88 88),Z3617,Z3617⟩⟩,⟨⟨(R Z888 u26 26),(R (R (R Z4952 u26 26) u76 76) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u36 Z1826 36),Z5606,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2932 49),Z6682,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3827,(R Z7378 u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4190,(R (R Z7551 u88 88) u104 104),(R u65 Z68 65)⟩,⟨Z1129,(R Z5124 u78 78),Z1129,Z1129⟩,⟨Z2217,(R Z6103 u82 82),Z2217,Z2217⟩,⟨Z3188,(R Z7019 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4672 u106 106) u126 126),Z7703,(R u79 Z346 79)⟩,⟨Z1399,(R (R Z5327 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u49 Z2551 49),(R Z6294 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3439,Z7143,Z3439,Z3439⟩⟩,⟨⟨Z676,Z4835,Z7852,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5500 u109 109),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2778 u38 38),(R Z6542 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3661,(R Z7243 u82 82),Z3661,Z3661⟩⟩,⟨⟨Z965,(R (R (R (R Z4978 u26 26) u76 76) u90 90) u126 126),Z965,Z965⟩,⟨(R u102 Z1900 102),(R (R Z5733 u106 106) u109 109),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2989 u26 26),Z6898,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3863,(R Z7427 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),(R (R Z4316 u26 26) u90 90),(R Z7617 u104 104),(R (R u68 Z190 68) u100 100)⟩,⟨Z1188,Z5200,Z1188,Z1188⟩,⟨Z2252,Z6151,Z2252,Z2252⟩,⟨(R u63 Z3247 63),Z7058,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4744 u76 76) u106 106),Z7740,(R u65 Z434 65)⟩,⟨Z1438,Z5352,Z1438,Z1438⟩,⟨(R u113 Z2623 113),(R Z6362 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z7166,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z737 15),Z4901,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),Z6583,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,(R Z7270 u82 82),Z3703,Z3703⟩⟩,⟨⟨Z1005,(R (R Z5029 u76 76) u106 106),Z1005,Z1005⟩,⟨Z1989,(R (R Z5831 u109 109) u126 126),Z1989,Z1989⟩,⟨(R u127 Z3051 127),(R Z6925 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3886,(R Z7454 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4062 u76 76),(R Z7511 u88 88),(R u1 Z12 1)⟩,⟨Z1077,(R Z5073 u78 78),Z1077,Z1077⟩,⟨Z2086,(R Z6034 u82 82),Z2086,Z2086⟩,⟨Z3101,(R Z6957 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z247,(R (R Z4412 u26 26) u90 90),Z7657,Z247⟩,⟨Z1248,(R (R Z5233 u26 26) u90 90),Z1248,Z1248⟩,⟨(R u49 Z2514 49),(R Z6203 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),Z7106,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4783 u126 126),(R Z7776 u104 104),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1497,(R Z5410 u109 109),Z1497,Z1497⟩,⟨Z2691,Z6426,Z2691,Z2691⟩,⟨Z3575,(R Z7201 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4936 u76 76) u126 126),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1808,(R (R (R (R Z5580 u26 26) u90 90) u109 109) u126 126),Z1808,Z1808⟩,⟨Z2896,(R Z6643 u104 104),Z2896,Z2896⟩,⟨Z3774,Z7333,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4124 u78 78),(R Z7534 u88 88),(R u65 Z34 65)⟩,⟨Z1093,(R Z5100 u78 78),Z1093,Z1093⟩,⟨Z2146,(R Z6075 u104 104),Z2146,Z2146⟩,⟨Z3120,Z6990,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z308 15),Z4546,Z7685,(R u15 Z308 15)⟩,⟨Z1366,Z5310,Z1366,Z1366⟩,⟨(R u113 Z2538 113),Z6254,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3394,Z7128,Z3394,Z3394⟩⟩,⟨⟨(R Z587 u4 4),(R Z4812 u126 126),Z7803,(R Z587 u4 4)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u126 126),Z5441,(R (R (R Z1549 u78 78) u90 90) u126 126),(R (R (R Z1549 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2733 113),Z6494,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7227 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z934,(R Z4960 u76 76),Z934,Z934⟩,⟨(R u36 Z1835 36),(R Z5642 u126 126),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2947 113),Z6702,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3831,Z7395,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4242,(R Z7559 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1167,(R Z5142 u78 78),Z1167,Z1167⟩,⟨Z2224,(R Z6114 u88 88),Z2224,Z2224⟩,⟨(R Z3200 u46 46),Z7029,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z369,(R Z4700 u109 109),(R Z7716 u104 104),Z369⟩,⟨Z1403,(R (R (R Z5333 u26 26) u90 90) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2572 113),Z6314,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3455,Z7147,Z3455,Z3455⟩⟩,⟨⟨(R Z694 u46 46),(R Z4852 u106 106),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1624,(R Z5508 u126 126),Z1624,Z1624⟩,⟨Z2792,Z6551,Z2792,Z2792⟩,⟨Z3668,(R Z7248 u82 82),Z3668,Z3668⟩⟩,⟨⟨Z970,(R Z4988 u76 76),Z970,Z970⟩,⟨(R u102 Z1956 102),(R Z5738 u109 109),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R Z6902 u82 82),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,⟨Z3873,Z7434,Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z194,(R Z4344 u106 106),Z7631,Z194⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨(R u36 Z2262 36),Z6166,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3252 127),Z7071,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4750 u76 76) u126 126),Z7747,(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5367,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2634 113),(R Z6370 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R (R Z7174 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4908 u76 76) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5537 u26 26) u90 90) u109 109),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),Z6595,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3715,(R (R Z7276 u82 82) u104 104),Z3715,Z3715⟩⟩,⟨⟨Z1023,(R (R Z5036 u76 76) u106 106),Z1023,Z1023⟩,⟨Z2015,(R (R Z5845 u106 106) u109 109),Z2015,Z2015⟩,⟨(R u127 Z3062 127),Z6934,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3986,(R Z7472 u104 104),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4070 u76 76),(R Z7517 u88 88),(R u65 Z20 65)⟩,⟨Z1081,(R (R Z5081 u78 78) u106 106),Z1081,Z1081⟩,⟨Z2108,(R Z6046 u88 88),Z2108,Z2108⟩,⟨Z3108,Z6971,Z3108,Z3108⟩⟩,⟨⟨(R Z271 u38 38),Z4428,Z7664,(R Z271 u38 38)⟩,⟨Z1273,(R Z5240 u106 106),Z1273,Z1273⟩,⟨(R u113 Z2526 113),(R Z6211 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7111 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),Z4788,(R Z7781 u104 104),(R u15 Z519 15)⟩,⟨Z1503,(R Z5417 u126 126),Z1503,Z1503⟩,⟨(R Z2697 u100 100),Z6446,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3589,(R (R Z7205 u82 82) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4941 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),Z5587,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6654,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3799,Z7340,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4134 u26 26) u78 78) u90 90),(R (R Z7539 u88 88) u104 104),(R u1 Z42 1)⟩,⟨Z1110,(R (R (R Z5104 u26 26) u78 78) u90 90),Z1110,Z1110⟩,⟨Z2156,Z6083,Z2156,Z2156⟩,⟨Z3124,Z6999,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z328 79),Z4628,(R Z7690 u104 104),(R u79 Z328 79)⟩,⟨Z1375,Z5315,Z1375,Z1375⟩,⟨(R u49 Z2543 49),(R Z6267 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,Z7132,Z3417,Z3417⟩⟩,⟨⟨(R Z591 u4 4),(R (R Z4818 u26 26) u90 90),(R Z7824 u104 104),(R Z591 u4 4)⟩,⟨Z1553,(R Z5459 u109 109),Z1553,Z1553⟩,⟨(R u113 Z2744 113),Z6514,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,(R Z7233 u82 82),Z3639,Z3639⟩⟩,⟨⟨Z941,(R (R (R Z4966 u26 26) u76 76) u90 90),Z941,Z941⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5657,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3848,(R Z7402 u88 88),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4272,(R Z7566 u88 88),(R u65 Z127 65)⟩,⟨(R Z1177 u88 88),(R (R Z5167 u78 78) u109 109),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2238 u111 111),Z6131,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7041 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z379 u4 4),(R (R Z4733 u76 76) u78 78),Z7726,(R Z379 u4 4)⟩,⟨Z1413,(R (R Z5338 u26 26) u90 90),Z1413,Z1413⟩,⟨Z2594,Z6330,Z2594,Z2594⟩,⟨Z3462,(R Z7155 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z726 15),Z4857,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1644,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1644,Z1644⟩,⟨Z2806,Z6563,Z2806,Z2806⟩,⟨Z3684,(R Z7255 u82 82),Z3684,Z3684⟩⟩,⟨⟨Z975,(R Z4999 u76 76),Z975,Z975⟩,⟨(R u102 Z1960 102),(R Z5744 u109 109),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z3024 63),(R Z6907 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3877,Z7441,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4372 u26 26) u90 90),Z7640,(R u1 Z212 1)⟩,⟨Z1196,Z5209,Z1196,Z1196⟩,⟨(R Z2318 u46 46),(R (R Z6177 u82 82) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3257 127),(R Z7083 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4754 u26 26) u78 78) u90 90),(R Z7752 u104 104),(R u65 Z452 65)⟩,⟨Z1452,(R Z5372 u126 126),Z1452,Z1452⟩,⟨Z2647,(R Z6378 u88 88),Z2647,Z2647⟩,⟨Z3524,(R (R Z7181 u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4915 u76 76) u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1712,Z1712⟩,⟨Z2863,Z6607,Z2863,Z2863⟩,⟨Z3721,(R Z7286 u82 82),Z3721,Z3721⟩⟩,⟨⟨Z1051,(R (R (R Z5041 u76 76) u106 106) u126 126),Z1051,Z1051⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5855 u109 109),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3084,(R Z6939 u104 104),Z3084,Z3084⟩,⟨Z4008,(R Z7491 u88 88),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4092 u76 76),(R Z7522 u88 88),(R u65 Z24 65)⟩,⟨Z1085,(R Z5086 u78 78),Z1085,Z1085⟩,⟨(R (R Z2131 u106 106) u109 109),Z6062,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3112,Z6980,Z3112,Z3112⟩⟩,⟨⟨(R u102 Z277 102),Z4462,(R Z7671 u104 104),(R u102 Z277 102)⟩,⟨(R Z1282 u90 90),Z5262,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2530 113),(R Z6223 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7117,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z555 79),Z4797,Z7788,(R u79 Z555 79)⟩,⟨Z1510,(R (R (R Z5424 u26 26) u90 90) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2701 49),Z6459,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R (R Z7209 u82 82) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4947 u76 76) u109 109),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1820 36),Z5600,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2914 49),Z6667,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3816,Z7357,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4160 u78 78),(R (R Z7546 u88 88) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5113 u26 26) u78 78) u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2209,Z6095,Z2209,Z2209⟩,⟨(R u127 Z3163 127),Z7007,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4654 u106 106) u109 109),Z7696,(R u79 Z340 79)⟩,⟨Z1390,Z5321,Z1390,Z1390⟩,⟨(R u49 Z2547 49),Z6282,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3433,(R Z7138 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4824 u26 26) u90 90),(R Z7832 u104 104),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5489 u106 106) u109 109),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2762,Z6534,Z2762,Z2762⟩,⟨Z3651,(R Z7238 u82 82),Z3651,Z3651⟩⟩,⟨⟨Z951,(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),Z951,Z951⟩,⟨(R Z1892 u38 38),(R Z5727 u109 109),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2966,Z6890,Z2966,Z2966⟩,⟨Z3859,(R Z7409 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4288 u106 106),Z7603,(R u68 Z173 68)⟩,⟨Z1184,Z5193,Z1184,Z1184⟩,⟨(R u36 Z2244 36),(R Z6143 u104 104),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3238 63),(R Z7050 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,(R (R (R Z4737 u26 26) u76 76) u90 90),Z7735,Z406⟩,⟨(R Z1420 u26 26),(R Z5345 u106 106),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2609 49),Z6347,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3467,Z7160,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z731 15),(R Z4887 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R (R Z5521 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3694,(R Z7262 u82 82),Z3694,Z3694⟩⟩,⟨⟨Z983,(R (R Z5007 u76 76) u109 109),Z983,Z983⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R Z5818 u106 106) u109 109),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R u63 Z3037 63),(R Z6914 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3881,(R Z7446 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4394 u26 26) u90 90) u106 106),(R Z7645 u104 104),(R u65 Z226 65)⟩,⟨Z1200,Z5219,Z1200,Z1200⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6189 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7089 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4767 u78 78) u126 126),Z7757,(R Z482 u26 26)⟩,⟨Z1479,(R Z5396 u126 126),Z1479,Z1479⟩,⟨(R u36 Z2667 36),(R Z6394 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3542,(R Z7190 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4922 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R (R Z5567 u26 26) u90 90) u106 106) u109 109),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2878,Z6619,Z2878,Z2878⟩,⟨Z3737,Z7296,Z3737,Z3737⟩⟩,⟨⟨Z1063,(R (R Z5048 u76 76) u109 109),Z1063,Z1063⟩,⟨(R Z2029 u111 111),(R (R Z5868 u109 109) u126 126),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3091,(R Z6946 u88 88),Z3091,Z3091⟩,⟨(R Z4032 u109 109),(R Z7502 u88 88),(R Z4032 u109 109),(R Z4032 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4056 u76 76),(R Z7507 u88 88),(R u1 Z6 1)⟩,⟨Z1074,(R Z5062 u78 78),Z1074,Z1074⟩,⟨(R (R Z2054 u38 38) u48 48),Z5951,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3097,(R (R Z6952 u88 88) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4409 u26 26) u90 90),Z7651,(R u65 Z238 65)⟩,⟨Z1205,(R (R Z5227 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u49 Z2509 49),(R Z6198 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R Z7100 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4776,Z7766,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1494,(R (R Z5402 u106 106) u126 126),Z1494,Z1494⟩,⟨Z2684,Z6410,Z2684,Z2684⟩,⟨Z3559,(R Z7197 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4930 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1773 36),(R (R Z5574 u26 26) u90 90),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2884,(R Z6634 u104 104),Z2884,Z2884⟩,⟨Z3763,(R Z7315 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4114 u76 76),(R Z7529 u88 88),(R u65 Z30 65)⟩,⟨Z1090,(R (R Z5095 u78 78) u106 106),Z1090,Z1090⟩,⟨Z2140,Z6071,Z2140,Z2140⟩,⟨Z3117,Z6986,Z3117,Z3117⟩⟩,⟨⟨(R u102 Z292 102),(R Z4536 u109 109),Z7679,(R u102 Z292 102)⟩,⟨Z1341,Z5289,Z1341,Z1341⟩,⟨(R u113 Z2535 113),(R Z6238 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7125,Z3378,Z3378⟩⟩,⟨⟨Z577,(R Z4806 u106 106),(R Z7800 u104 104),Z577⟩,⟨Z1528,Z5432,Z1528,Z1528⟩,⟨(R u113 Z2727 113),Z6486,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,(R Z7215 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R Z889 u26 26),(R Z4953 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u36 Z1829 36),(R Z5607 u126 126),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2940 113),Z6683,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3828,(R Z7380 u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4194,(R Z7554 u88 88),(R u65 Z70 65)⟩,⟨Z1130,(R (R Z5126 u78 78) u126 126),Z1130,Z1130⟩,⟨Z2218,Z6106,Z2218,Z2218⟩,⟨Z3195,(R Z7020 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z349,(R Z4676 u109 109),Z7710,Z349⟩,⟨Z1400,(R (R Z5328 u26 26) u90 90),Z1400,Z1400⟩,⟨(R u113 Z2568 113),Z6302,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7144,Z3451,Z3451⟩⟩,⟨⟨Z688,Z4836,Z688,Z688⟩,⟨Z1606,(R Z5501 u109 109),Z1606,Z1606⟩,⟨(R u102 Z2782 102),(R Z6543 u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3663,(R Z7245 u82 82),Z3663,Z3663⟩⟩,⟨⟨Z966,(R Z4980 u76 76),Z966,Z966⟩,⟨(R u102 Z1901 102),(R Z5735 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2990 u26 26),Z6899,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3864,Z7429,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z4318,Z7621,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1189,(R Z5201 u106 106),Z1189,Z1189⟩,⟨(R u36 Z2256 36),Z6159,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3248 127),(R Z7061 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4746 u76 76) u109 109),(R Z7741 u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5362 u126 126),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u113 Z2624 113),(R Z6363 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z7170,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4905 u76 76) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5534 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),Z6590,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R (R Z7272 u82 82) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5030 u76 76),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1993,(R (R Z5838 u106 106) u109 109),Z1993,Z1993⟩,⟨(R u127 Z3056 127),Z6929,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨(R (R Z3918 u26 26) u90 90),Z7459,(R (R Z3918 u26 26) u90 90),(R (R Z3918 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4064 u76 76),(R Z7512 u88 88),(R u1 Z15 1)⟩,⟨Z1078,(R (R (R Z5074 u26 26) u78 78) u90 90),Z1078,Z1078⟩,⟨Z2104,(R Z6035 u82 82),Z2104,Z2104⟩,⟨Z3105,(R Z6958 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z261,(R (R (R Z4418 u26 26) u90 90) u126 126),Z7658,Z261⟩,⟨(R Z1257 u26 26),(R (R (R Z5234 u26 26) u90 90) u126 126),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2518 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7107,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),Z4784,(R Z7777 u104 104),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1499,(R (R Z5411 u109 109) u126 126),Z1499,Z1499⟩,⟨(R Z2694 u100 100),Z6430,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3578,(R (R Z7202 u82 82) u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4937 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,(R (R Z5584 u26 26) u90 90),Z1809,Z1809⟩,⟨(R Z2906 u104 104),(R Z6646 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3793,Z7334,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z35,(R Z4128 u78 78),(R Z7536 u88 88),Z35⟩,⟨Z1094,(R (R Z5101 u78 78) u126 126),Z1094,Z1094⟩,⟨Z2150,Z6078,Z2150,Z2150⟩,⟨Z3121,Z6993,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z309 15),Z4548,Z7686,(R u15 Z309 15)⟩,⟨Z1369,(R Z5311 u126 126),Z1369,Z1369⟩,⟨(R u113 Z2540 113),Z6255,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,Z7129,Z3395,Z3395⟩⟩,⟨⟨Z588,(R (R Z4813 u26 26) u90 90),Z7807,Z588⟩,⟨(R (R Z1550 u78 78) u126 126),(R Z5442 u126 126),(R (R Z1550 u78 78) u126 126),(R (R Z1550 u78 78) u126 126)⟩,⟨(R u113 Z2738 113),Z6502,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,(R Z7228 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z935,(R Z4963 u76 76),Z935,Z935⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5650,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u113 Z2952 113),Z6703,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3832,(R Z7399 u88 88),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4254,(R Z7560 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1168,(R Z5145 u78 78),Z1168,Z1168⟩,⟨Z2230,Z6118,Z2230,Z2230⟩,⟨(R Z3201 u46 46),Z7034,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z375 u4 4),(R (R Z4708 u109 109) u126 126),(R Z7717 u104 104),(R Z375 u4 4)⟩,⟨Z1404,(R (R Z5334 u26 26) u90 90),Z1404,Z1404⟩,⟨(R u113 Z2573 113),Z6318,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3456,Z7151,Z3456,Z3456⟩⟩,⟨⟨(R Z695 u46 46),Z4853,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1629,(R (R Z5509 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u102 Z2795 102),Z6558,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3670,(R (R Z7250 u82 82) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z971,(R Z4989 u76 76),Z971,Z971⟩,⟨(R u102 Z1957 102),Z5740,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6903 u82 82) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3874,Z7435,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4348,Z7632,(R u1 Z195 1)⟩,⟨Z1193,Z5206,Z1193,Z1193⟩,⟨(R Z2265 u48 48),Z6167,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u127 Z3253 127),Z7072,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4751 u78 78),(R Z7748 u104 104),(R u65 Z447 65)⟩,⟨(R Z1445 u76 76),(R Z5368 u109 109),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R u113 Z2635 113),(R Z6371 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3503,(R Z7176 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4909 u76 76) u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5539 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),Z6599,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,(R (R Z7277 u82 82) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z1044,(R (R (R Z5037 u76 76) u106 106) u109 109),Z1044,Z1044⟩,⟨Z2016,(R (R Z5851 u106 106) u126 126),Z2016,Z2016⟩,⟨(R u127 Z3063 127),Z6935,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3988,(R Z7473 u104 104),Z3988,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4072 u76 76),(R Z7519 u88 88),(R u65 Z21 65)⟩,⟨Z1082,(R Z5082 u78 78),Z1082,Z1082⟩,⟨Z2109,Z6050,Z2109,Z2109⟩,⟨Z3109,(R Z6975 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R Z272 u38 38),Z4440,(R Z7667 u104 104),(R Z272 u38 38)⟩,⟨Z1274,Z5245,Z1274,Z1274⟩,⟨(R u113 Z2527 113),(R Z6214 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z7112,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z531 15),Z4791,Z7782,(R u15 Z531 15)⟩,⟨Z1504,(R (R Z5418 u26 26) u90 90),Z1504,Z1504⟩,⟨(R Z2698 u100 100),Z6447,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3591,(R (R Z7206 u82 82) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4944 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),Z5592,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6655,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,⟨Z3800,Z7351,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4136 u26 26) u78 78) u90 90),(R Z7541 u88 88),(R u1 Z43 1)⟩,⟨Z1111,(R (R (R Z5107 u26 26) u78 78) u90 90),Z1111,Z1111⟩,⟨(R Z2157 u46 46),Z6090,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u63 Z3127 63),Z7000,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4632 u109 109),Z7692,(R u79 Z331 79)⟩,⟨Z1376,Z5316,Z1376,Z1376⟩,⟨(R u49 Z2544 49),Z6270,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z7134,Z3418,Z3418⟩⟩,⟨⟨Z618,(R (R (R Z4819 u26 26) u90 90) u106 106),(R Z7826 u104 104),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5461,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),Z6522,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7235 u82 82),Z3641,Z3641⟩⟩,⟨⟨Z948,(R (R (R Z4967 u26 26) u76 76) u90 90),Z948,Z948⟩,⟨Z1871,Z5660,Z1871,Z1871⟩,⟨(R u113 Z2958 113),Z6711,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3849,(R (R Z7404 u88 88) u104 104),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4282,Z7575,(R u65 Z128 65)⟩,⟨(R Z1179 u88 88),(R (R Z5178 u78 78) u109 109),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2240 u111 111),Z6135,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7042 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4734 u76 76),Z7730,(R u68 Z380 68)⟩,⟨Z1414,(R (R (R Z5339 u26 26) u90 90) u126 126),Z1414,Z1414⟩,⟨(R u49 Z2597 49),Z6338,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3463,(R Z7156 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z727 15),(R Z4858 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1645,(R (R Z5518 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u63 Z2814 63),Z6566,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3686,(R Z7256 u82 82),Z3686,Z3686⟩⟩,⟨⟨Z977,(R Z5004 u76 76),Z977,Z977⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5746 u109 109) u126 126),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u63 Z3025 63),(R Z6908 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3878,Z7442,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4378 u26 26) u90 90),Z7641,(R u1 Z213 1)⟩,⟨Z1197,Z5211,Z1197,Z1197⟩,⟨(R Z2319 u46 46),(R (R Z6178 u82 82) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3259 127),(R Z7084 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z455,(R Z4755 u78 78),(R Z7753 u104 104),Z455⟩,⟨Z1468,(R Z5390 u106 106),Z1468,Z1468⟩,⟨(R u36 Z2657 36),(R Z6379 u88 88),(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3525,(R Z7185 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4916 u76 76) u78 78) u109 109),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1727 36),(R (R Z5563 u26 26) u90 90),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2871,Z6610,Z2871,Z2871⟩,⟨Z3729,(R Z7290 u82 82),Z3729,Z3729⟩⟩,⟨⟨Z1052,(R (R Z5042 u76 76) u109 109),Z1052,Z1052⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5856 u109 109) u126 126),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3085,Z6941,Z3085,Z3085⟩,⟨Z4020,(R (R Z7494 u88 88) u104 104),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4096 u76 76) u106 106),(R (R Z7524 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z1086,(R (R Z5087 u78 78) u126 126),Z1086,Z1086⟩,⟨(R Z2133 u106 106),Z6063,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3113,Z6982,Z3113,Z3113⟩⟩,⟨⟨(R u102 Z283 102),Z4464,(R Z7672 u104 104),(R u102 Z283 102)⟩,⟨(R Z1283 u90 90),(R Z5263 u109 109),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2531 113),(R Z6226 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7118,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z556 79),(R Z4798 u126 126),Z7794,(R u79 Z556 79)⟩,⟨Z1514,(R (R (R Z5426 u26 26) u90 90) u109 109),Z1514,Z1514⟩,⟨(R u49 Z2706 49),Z6462,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R (R Z7210 u82 82) u88 88),Z3614,Z3614⟩⟩,⟨⟨(R Z885 u26 26),(R Z4949 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u36 Z1821 36),(R Z5601 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3817,Z7359,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4164 u78 78) u106 106),(R (R Z7547 u88 88) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2211,Z6098,Z2211,Z2211⟩,⟨(R u127 Z3165 127),(R Z7009 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4656 u106 106) u109 109),(R Z7698 u104 104),(R u79 Z341 79)⟩,⟨Z1392,Z5324,Z1392,Z1392⟩,⟨(R u49 Z2548 49),Z6286,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3434,Z7139,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4825 u26 26) u90 90) u126 126),Z7835,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5491 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2768,Z6535,Z2768,Z2768⟩,⟨Z3652,(R Z7239 u82 82),Z3652,Z3652⟩⟩,⟨⟨Z952,(R (R (R Z4973 u26 26) u76 76) u90 90),Z952,Z952⟩,⟨(R Z1893 u38 38),Z5729,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2971,Z6891,Z2971,Z2971⟩,⟨Z3860,Z7422,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z4292,Z7604,(R u68 Z179 68)⟩,⟨Z1185,(R (R Z5194 u26 26) u90 90),Z1185,Z1185⟩,⟨Z2246,Z6146,Z2246,Z2246⟩,⟨(R u63 Z3239 63),(R Z7051 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4738 u76 76),Z7736,(R u1 Z414 1)⟩,⟨Z1425,Z5346,Z1425,Z1425⟩,⟨(R u49 Z2610 49),(R Z6350 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,Z7161,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z732 15),(R Z4889 u109 109),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u127 Z2834 127),(R Z6574 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,(R Z7263 u82 82),Z3697,Z3697⟩⟩,⟨⟨Z985,(R Z5009 u76 76),Z985,Z985⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5821 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z3045 127),(R Z6915 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3882,Z7448,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4396 u26 26) u90 90) u106 106),Z7646,(R u65 Z227 65)⟩,⟨Z1201,Z5220,Z1201,Z1201⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z6190 u82 82),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u63 Z3266 63),(R Z7090 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4768,Z7758,(R Z483 u26 26)⟩,⟨Z1480,(R Z5397 u106 106),Z1480,Z1480⟩,⟨Z2669,(R Z6395 u88 88),Z2669,Z2669⟩,⟨Z3545,(R Z7191 u82 82),Z3545,Z3545⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4923 u26 26) u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1765,Z1765⟩,⟨Z2880,Z6623,Z2880,Z2880⟩,⟨Z3738,Z7297,Z3738,Z3738⟩⟩,⟨⟨Z1069,(R (R Z5049 u76 76) u109 109),Z1069,Z1069⟩,⟨(R u36 Z2036 36),Z5883,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3092,(R Z6947 u88 88),Z3092,Z3092⟩,⟨Z4044,(R Z7503 u88 88),Z4044,Z4044⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4058 u76 76),(R Z7509 u88 88),(R u1 Z7 1)⟩,⟨Z1075,(R Z5070 u78 78),Z1075,Z1075⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨Z3099,(R Z6954 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4410 u26 26) u90 90),(R Z7653 u104 104),(R u65 Z239 65)⟩,⟨Z1208,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1208,Z1208⟩,⟨(R u49 Z2510 49),(R Z6199 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),Z7101,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),Z4781,Z7767,(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1495,(R Z5403 u109 109),Z1495,Z1495⟩,⟨Z2686,(R Z6422 u104 104),Z2686,Z2686⟩,⟨Z3560,(R Z7199 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z766 15),(R Z4934 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1774 36),(R (R (R Z5578 u26 26) u90 90) u109 109),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2885,(R Z6635 u104 104),Z2885,Z2885⟩,⟨Z3765,(R Z7317 u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u76 76),(R Z7530 u88 88),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z5097 u78 78) u109 109),Z1091,Z1091⟩,⟨Z2144,(R Z6073 u104 104),Z2144,Z2144⟩,⟨Z3118,Z6987,Z3118,Z3118⟩⟩,⟨⟨(R Z294 u78 78),Z4542,Z7680,(R Z294 u78 78)⟩,⟨Z1343,(R Z5295 u106 106),Z1343,Z1343⟩,⟨(R u113 Z2536 113),Z6242,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z7126,Z3380,Z3380⟩⟩,⟨⟨Z581,Z4810,(R Z7801 u104 104),Z581⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5436 u106 106),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u113 Z2731 113),Z6490,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,(R (R Z7220 u82 82) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z917,(R Z4955 u76 76),Z917,Z917⟩,⟨(R u36 Z1830 36),(R Z5635 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2943 113),Z6686,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3829,(R Z7382 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4200 u26 26) u90 90),(R Z7556 u88 88),(R u1 Z104 1)⟩,⟨Z1153,(R Z5127 u78 78),Z1153,Z1153⟩,⟨Z2219,Z6107,Z2219,Z2219⟩,⟨(R Z3198 u46 46),(R Z7021 u104 104),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z353,Z4684,(R Z7713 u104 104),Z353⟩,⟨Z1401,(R (R Z5329 u26 26) u90 90),Z1401,Z1401⟩,⟨(R u113 Z2569 113),Z6306,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7145 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z692,(R Z4837 u126 126),Z692,Z692⟩,⟨Z1617,Z5506,Z1617,Z1617⟩,⟨(R u102 Z2789 102),Z6546,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3665,(R Z7246 u82 82),Z3665,Z3665⟩⟩,⟨⟨Z967,(R Z4983 u76 76),Z967,Z967⟩,⟨(R Z1923 u109 109),(R Z5736 u106 106),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6900,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3866,Z7431,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z4328,Z7622,(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1190,Z5202,Z1190,Z1190⟩,⟨(R u36 Z2257 36),Z6162,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3249 127),Z7062,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4748 u76 76),Z7743,(R u65 Z440 65)⟩,⟨(R Z1442 u90 90),Z5365,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2632 113),(R Z6366 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4906 u76 76) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),Z6591,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R (R Z7273 u82 82) u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5031 u76 76) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2001,(R Z5841 u106 106),Z2001,Z2001⟩,⟨(R u127 Z3057 127),Z6930,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z3946 u106 106),(R Z7469 u104 104),(R Z3946 u106 106),(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4066 u26 26) u76 76) u90 90),(R Z7513 u88 88),(R u1 Z18 1)⟩,⟨Z1079,(R Z5075 u78 78),Z1079,Z1079⟩,⟨Z2105,Z6038,Z2105,Z2105⟩,⟨Z3106,(R Z6964 u104 104),Z3106,Z3106⟩⟩,⟨⟨Z268,(R (R (R Z4420 u26 26) u90 90) u126 126),(R Z7660 u104 104),Z268⟩,⟨(R Z1259 u26 26),Z5236,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),Z7108,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z512,(R (R Z4785 u26 26) u90 90),(R Z7779 u104 104),Z512⟩,⟨Z1500,Z5415,Z1500,Z1500⟩,⟨Z2695,Z6438,Z2695,Z2695⟩,⟨Z3585,(R (R Z7203 u82 82) u88 88),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4938 u26 26) u76 76) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1812 u100 100),(R (R (R Z5585 u26 26) u90 90) u126 126),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2907 u88 88),(R Z6647 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3794,(R Z7336 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4130 u78 78),(R Z7537 u88 88),(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z5102 u26 26) u78 78) u90 90),Z1095,Z1095⟩,⟨Z2151,Z6079,Z2151,Z2151⟩,⟨Z3122,(R Z6994 u104 104),Z3122,Z3122⟩⟩,⟨⟨(R u15 Z318 15),(R Z4552 u126 126),Z7687,(R u15 Z318 15)⟩,⟨Z1370,(R (R Z5313 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2541,Z6258,Z2541,Z2541⟩,⟨Z3397,(R Z7130 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R Z589 u4 4),(R (R Z4814 u26 26) u90 90),Z7815,(R Z589 u4 4)⟩,⟨(R (R (R Z1551 u78 78) u90 90) u126 126),(R Z5453 u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126),(R (R (R Z1551 u78 78) u90 90) u126 126)⟩,⟨(R u113 Z2739 113),(R Z6506 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,(R Z7229 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z937,(R Z4964 u76 76),Z937,Z937⟩,⟨(R u36 (R Z1842 u4 4) 36),(R Z5651 u126 126),(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2953 113),Z6706,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3842,(R Z7400 u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4258 u26 26) u90 90),(R Z7564 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1171,(R Z5146 u78 78),Z1171,Z1171⟩,⟨(R Z2236 u111 111),Z6126,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3202 u46 46),Z7036,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z376 u4 4),Z4724,Z7722,(R Z376 u4 4)⟩,⟨Z1411,(R (R (R Z5335 u26 26) u90 90) u109 109),Z1411,Z1411⟩,⟨(R u113 Z2575 113),(R Z6322 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R Z7152 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z696 u46 46),(R Z4854 u109 109),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1630,(R (R Z5510 u26 26) u90 90),Z1630,Z1630⟩,⟨(R u102 Z2798 102),Z6559,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3680,(R Z7252 u82 82),Z3680,Z3680⟩⟩,⟨⟨Z972,(R Z4991 u76 76),Z972,Z972⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5741,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6905 u82 82),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,⟨Z3875,(R Z7437 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4362,(R Z7636 u104 104),(R u1 Z200 1)⟩,⟨Z1194,(R Z5207 u126 126),Z1194,Z1194⟩,⟨(R u112 Z2274 112),(R Z6170 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3254 127),(R Z7075 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4752 u78 78),(R Z7749 u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u90 90),Z5370,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2636 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z7177 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4910 u76 76) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5540 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,(R Z6602 u104 104),Z2855,Z2855⟩,⟨Z3718,(R Z7284 u82 82),Z3718,Z3718⟩⟩,⟨⟨Z1046,(R (R Z5039 u76 76) u106 106),Z1046,Z1046⟩,⟨Z2019,(R (R Z5852 u106 106) u126 126),Z2019,Z2019⟩,⟨Z3068,Z6936,Z3068,Z3068⟩,⟨Z3992,Z7481,Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4078 u76 76),(R Z7520 u88 88),(R u65 Z22 65)⟩,⟨Z1083,(R (R Z5083 u78 78) u109 109),Z1083,Z1083⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨Z3110,Z6977,Z3110,Z3110⟩⟩,⟨⟨(R Z273 u38 38),(R Z4444 u106 106),(R Z7668 u104 104),(R Z273 u38 38)⟩,⟨Z1277,Z5260,Z1277,Z1277⟩,⟨(R u113 Z2528 113),(R Z6215 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7113,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z550 79),(R Z4792 u106 106),Z7785,(R u79 Z550 79)⟩,⟨Z1508,(R (R Z5419 u26 26) u90 90),Z1508,Z1508⟩,⟨(R Z2699 u100 100),Z6454,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3593,(R (R Z7207 u82 82) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4945 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5593 u109 109),Z1817,Z1817⟩,⟨(R (R Z2911 u88 88) u104 104),Z6663,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,⟨Z3810,(R Z7355 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4146 u78 78),(R Z7543 u88 88),(R u1 Z44 1)⟩,⟨Z1112,(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106),Z1112,Z1112⟩,⟨(R Z2159 u46 46),Z6091,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3128 63),(R Z7002 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4648 u126 126),Z7694,(R u79 Z334 79)⟩,⟨Z1388,Z5319,Z1388,Z1388⟩,⟨(R u49 Z2545 49),Z6274,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,Z7135,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4821 u26 26) u90 90) u109 109),(R Z7830 u104 104),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5462,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,Z6526,Z2750,Z2750⟩,⟨Z3642,(R Z7236 u82 82),Z3642,Z3642⟩⟩,⟨⟨Z949,(R (R (R Z4968 u26 26) u76 76) u90 90),Z949,Z949⟩,⟨Z1885,(R Z5662 u126 126),Z1885,Z1885⟩,⟨Z2961,(R Z6884 u82 82),Z2961,Z2961⟩,⟨Z3854,(R Z7406 u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4284,(R Z7590 u104 104),(R u65 Z129 65)⟩,⟨(R Z1180 u88 88),(R (R Z5185 u78 78) u109 109),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2241 u111 111),Z6139,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3235 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4735 u76 76),Z7731,(R u68 Z390 68)⟩,⟨(R Z1415 u26 26),Z5341,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2598 49),Z6342,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3464,(R Z7157 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4884 u106 106) u109 109),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1653 u88 88),(R (R Z5519 u26 26) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3690,(R (R Z7258 u82 82) u104 104),Z3690,Z3690⟩⟩,⟨⟨Z979,(R (R Z5005 u76 76) u106 106),Z979,Z979⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5750,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R u63 Z3030 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3879,Z7444,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4380 u26 26) u90 90),Z7642,(R u65 Z221 65)⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6182 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7085 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,(R Z4757 u78 78),Z7754,Z459⟩,⟨Z1471,Z5391,Z1471,Z1471⟩,⟨(R u36 Z2664 36),(R Z6382 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3536,(R Z7186 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4918 u76 76) u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),(R (R Z5564 u26 26) u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2872,Z6611,Z2872,Z2872⟩,⟨Z3733,(R Z7291 u82 82),Z3733,Z3733⟩⟩,⟨⟨Z1057,(R Z5044 u76 76),Z1057,Z1057⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5866 u109 109),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3086,Z6943,Z3086,Z3086⟩,⟨(R Z4024 u106 106),(R Z7500 u88 88),(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4098 u76 76),(R Z7525 u88 88),(R u65 Z26 65)⟩,⟨Z1087,(R (R (R Z5088 u26 26) u78 78) u90 90),Z1087,Z1087⟩,⟨(R (R Z2134 u106 106) u109 109),Z6066,(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩,⟨Z3114,Z6983,Z3114,Z3114⟩⟩,⟨⟨Z285,Z4524,Z7673,Z285⟩,⟨(R Z1285 u90 90),Z5265,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2532 113),(R Z6227 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z7119,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4799 u26 26) u90 90),Z7795,(R u79 Z557 79)⟩,⟨Z1515,(R (R Z5428 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u49 Z2707 49),(R Z6466 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R (R Z7212 u82 82) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R Z886 u26 26),(R Z4950 u76 76),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u36 Z1823 36),Z5602,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2921 49),Z6671,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3823,Z7361,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4180 u78 78),(R (R Z7549 u88 88) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5116 u78 78),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2212,Z6099,Z2212,Z2212⟩,⟨(R (R Z3175 u109 109) u126 126),(R Z7016 u104 104),(R (R Z3175 u109 109) u126 126),(R (R Z3175 u109 109) u126 126)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4664 u106 106),Z7700,(R u79 Z343 79)⟩,⟨Z1393,Z5325,Z1393,Z1393⟩,⟨(R u49 Z2549 49),Z6290,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3436,Z7140,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z658 79),Z4827,Z7836,(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5492 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2774 u38 38),Z6538,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3654,(R Z7240 u82 82),Z3654,Z3654⟩⟩,⟨⟨Z960,(R (R (R Z4976 u26 26) u76 76) u90 90),Z960,Z960⟩,⟨(R Z1894 u38 38),(R Z5731 u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2976,(R Z6894 u104 104),Z2976,Z2976⟩,⟨Z3861,Z7423,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),(R Z4296 u109 109),Z7611,(R (R u68 Z188 68) u76 76)⟩,⟨Z1186,Z5195,Z1186,Z1186⟩,⟨(R u36 Z2250 36),Z6147,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3241 63),(R Z7052 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4740 u76 76),Z7738,(R u1 Z415 1)⟩,⟨Z1427,Z5350,Z1427,Z1427⟩,⟨(R u113 Z2621 113),(R Z6354 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3489,Z7162,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z734 15),(R Z4896 u109 109),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1657 u88 88),(R (R Z5529 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u127 Z2837 127),(R Z6575 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,(R (R Z7265 u82 82) u104 104),Z3699,Z3699⟩⟩,⟨⟨Z988,(R Z5010 u76 76),Z988,Z988⟩,⟨Z1977,(R Z5823 u109 109),Z1977,Z1977⟩,⟨(R u127 Z3049 127),(R Z6916 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3883,Z7450,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4400 u26 26) u90 90),Z7647,(R u65 Z232 65)⟩,⟨Z1202,(R Z5221 u126 126),Z1202,Z1202⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6191 u82 82),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u63 Z3268 63),(R Z7092 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4769,Z7760,(R Z484 u26 26)⟩,⟨Z1481,(R (R Z5398 u106 106) u109 109),Z1481,Z1481⟩,⟨Z2678,(R Z6398 u88 88),Z2678,Z2678⟩,⟨Z3546,(R Z7192 u82 82),Z3546,Z3546⟩⟩,⟨⟨(R u15 Z760 15),(R Z4924 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1770 36),(R (R (R Z5570 u26 26) u90 90) u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2881,Z6626,Z2881,Z2881⟩,⟨Z3739,(R Z7308 u88 88),Z3739,Z3739⟩⟩,⟨⟨Z1070,(R (R Z5055 u76 76) u126 126),Z1070,Z1070⟩,⟨(R u36 Z2037 36),Z5931,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3093,(R Z6948 u88 88),Z3093,Z3093⟩,⟨(R Z4048 u126 126),(R Z7504 u88 88),(R Z4048 u126 126),(R Z4048 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31834 ok31834)
