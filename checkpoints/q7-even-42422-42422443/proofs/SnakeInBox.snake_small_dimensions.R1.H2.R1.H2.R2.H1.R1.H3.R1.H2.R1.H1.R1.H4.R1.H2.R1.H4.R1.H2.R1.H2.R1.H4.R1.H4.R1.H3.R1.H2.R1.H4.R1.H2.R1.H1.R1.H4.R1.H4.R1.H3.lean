import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s20816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138549404860456) (lf 155653) (lf 155653)) (node (lf 819750800901554310) (lf 7600923351756606799930) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51133398278219) (lf 747687700647411720) (lf 51133398278219) (lf 51133398278219)) (lf 8658067569)) (node (node (lf 11476885643) (lf 119859854639194) (lf 11476885643) (lf 11476885643)) (node (lf 8929061901273753084066) (lf 666609717040283660) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1990851) (lf 9002776796880513089548) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 10182836929063844724740) (lf 95663954444312) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279119897) (lf 105014367158308) (lf 66524279119897) (lf 66524279119897)) (node (lf 7584211047) (lf 1098959680724336660) (lf 7584211047) (lf 7584211047)) (lf 3473761)) (node (node (lf 221207) (lf 864790088797028392) (lf 221207) (lf 221207)) (node (lf 12027736546106338197510) (lf 122610311200836) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528440295481) (lf 8117396148228301717546) (lf 66528440295481) (lf 66528440295481)) (lf 878304191582781456))) (node (node (node (lf 1335443) (lf 107214061633582) (lf 1335443) (lf 1335443)) (node (lf 3959808043) (lf 9298239982621621616704) (lf 3959808043) (lf 3959808043)) (node (lf 9224371956382669815962) (lf 828755793682972680) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3219847)) (node (node (lf 85771571798148) (lf 79171279847440) (lf 85771571798148) (lf 85771571798148)) (node (lf 11363716797751741415444) (lf 1004418175020449804) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16443547813) (lf 990868890010025996) (lf 16443547813) (lf 16443547813)) (lf 3440955)) (node (node (lf 18143619751945) (lf 1080969471201902616) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550758555) (lf 122606687141926) (lf 12550758555) (lf 12550758555)) (node (lf 62129856946281) (lf 765702103586127908) (lf 62129856946281) (lf 62129856946281)) (lf 3408241)) (node (node (lf 1564815) (lf 105559559241768) (lf 1564815) (lf 1564815)) (node (lf 5033730061) (lf 6980100166) (lf 5033730061) (lf 5033730061)) (node (lf 16980599019) (lf 8707691962986127622194) (lf 16980599019) (lf 16980599019)) (lf 107214061027352))) (node (node (node (lf 11074183301) (lf 102265520914490) (lf 11074183301) (lf 11074183301)) (node (lf 7315169293) (lf 14965850175) (lf 7315169293) (lf 7315169293)) (node (lf 16980353181) (lf 1062960569982205960) (lf 16980353181) (lf 16980353181)) (lf 3522833)) (node (node (lf 1224988445433233416) (lf 1134986279256391696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702322458773) (lf 122605479165972) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925227) (lf 6567779561946705330196) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 10537361555) (lf 927827290380107804) (lf 10537361555) (lf 10537361555)) (node (lf 138551351525532) (lf 122606955577386) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577896691) (lf 990882084149559332) (lf 16577896691) (lf 16577896691)) (lf 3219847)) (node (node (lf 1335331) (lf 1135039055815114792) (lf 1335331) (lf 1335331)) (node (lf 12322920488879339945998) (lf 122609640210514) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 14020102025498824900700) (lf 1062950674377506872) (lf 14020102025498824900700) (lf 14020102025498824900700)) (lf 783715955829489692))) (node (node (node (lf 22541666230281) (lf 1135012670153392192) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174817425) (lf 14965850120) (lf 16174817425) (lf 16174817425)) (node (lf 942183) (lf 7453223273088327909388) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 12013707411) (lf 864776894657298456) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 1004400584444756004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389501035) (lf 9002812830075578630164) (lf 8389501035) (lf 8389501035)) (lf 3227987)) (node (node (lf 10478164982626875817996) (lf 864776898415689756) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1581241) (lf 1004413779926663224) (lf 1581241) (lf 1581241)) (node (lf 13724918087124272316468) (lf 765703200816054310) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 107212852977692)) (node (node (lf 125906229436549) (lf 864790090944610356) (lf 125906229436549) (lf 125906229436549)) (node (lf 12470512453668770955282) (lf 666609712007053320) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1007735) (lf 1098989367538040900) (lf 1007735) (lf 1007735)) (lf 1134996726765027356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 102262635233338) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 104575551798932480008470554) (lf 90164517175304) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8658034785)) (node (node (lf 1946263563) (lf 131954482479200) (lf 1946263563) (lf 1946263563)) (node (lf 1482805) (lf 1004393985764278284) (lf 1482805) (lf 1482805)) (node (lf 7315726437) (lf 8117369110137863028748) (lf 7315726437) (lf 7315726437)) (lf 3506479)) (node (node (lf 99516339626117) (lf 98962489376792) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279021593) (lf 1098983323445657636) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449960495) (lf 6789149506826970382372) (lf 7449960495) (lf 7449960495)) (lf 3162467)) (node (node (lf 516119) (lf 1080962874132037672) (lf 516119) (lf 516119)) (node (lf 7181295691) (lf 129755190755396) (lf 7181295691) (lf 7181295691)) (node (lf 13872528070710259515448) (lf 93465468239914) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212048089104))) (node (node (node (lf 872488965) (lf 927848737702264884) (lf 872488965) (lf 872488965)) (node (lf 7181131819) (lf 1080977167783559246) (lf 7181131819) (lf 7181131819)) (node (lf 53332555816989) (lf 97861098684424) (lf 53332555816989) (lf 53332555816989)) (lf 3326211)) (node (node (lf 3154239499) (lf 702640709391581200) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025331) (lf 76972794044428) (lf 134702591025331) (lf 134702591025331)) (node (lf 7986815079) (lf 1062926485121712140) (lf 7986815079) (lf 7986815079)) (lf 3375425)) (node (node (lf 10330428896601853558792) (lf 1080977167783411736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953542837) (lf 1004423674323501094) (lf 12953542837) (lf 12953542837)) (node (lf 1657395039200723052) (lf 801730898323456036) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3506545)) (node (node (lf 4362346525) (lf 113256140750888) (lf 4362346525) (lf 4362346525)) (node (lf 7315628101) (lf 134148203995206) (lf 7315628101) (lf 7315628101)) (node (lf 16846250203) (lf 945853783786160178) (lf 16846250203) (lf 16846250203)) (lf 107215269134360))) (node (node (node (lf 1543577607) (lf 1135014320964337722) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 122605478772744) (lf 61026049777679) (lf 61026049777679)) (node (lf 778331) (lf 6272559594774731063308) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 9731956877) (lf 810727105817378832) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 945837291984273428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7181262891) (lf 8117306064141126238228) (lf 7181262891) (lf 7181262891)) (lf 3342663)) (node (node (lf 14698111123) (lf 1080949679992406044) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 1098983323848310826) (lf 516155) (lf 516155)) (node (lf 16577880275) (lf 1062939679261245476) (lf 16577880275) (lf 16577880275)) (lf 3441021)) (node (node (lf 417827) (lf 8855274920576303972398) (lf 417827) (lf 417827)) (node (lf 1071978770998050958) (lf 122610311299164) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599005) (lf 8707773031077955321912) (lf 16980599005) (lf 16980599005)) (lf 837759151358033948))) (node (node (node (lf 1138699) (lf 113262784675918) (lf 1138699) (lf 1138699)) (node (lf 131954281660560) (lf 115455096930312) (lf 131954281660560) (lf 131954281660560)) (node (lf 1892581) (lf 9002749775282748817420) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 14161240211) (lf 1134992876326060056) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813337) (lf 90166329376804) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389533805) (lf 8707691946493453205524) (lf 8389533805) (lf 8389533805)) (lf 3490135)) (node (node (lf 10537361549) (lf 9298140883638609985564) (lf 10537361549) (lf 10537361549)) (node (lf 1597507) (lf 1062950674377465912) (lf 1597507) (lf 1597507)) (node (lf 16980549813) (lf 828753597881057318) (lf 16980549813) (lf 16980549813)) (lf 13086933027)) (node (node (lf 1026919682161262724) (lf 1080962874132316212) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1810643) (lf 801717702841434120) (lf 1810643) (lf 1810643)) (node (lf 909407) (lf 134148204068932) (lf 909407) (lf 909407)) (lf 107214463729704)))) (node (node (node (node (lf 1335429) (lf 878307492130979886) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 927847084408291392) (lf 31338833174537) (lf 31338833174537)) (node (lf 138003542139083) (lf 1062939679260966920) (lf 138003542139083) (lf 138003542139083)) (lf 8657838145)) (node (node (lf 237581) (lf 138551552344160) (lf 237581) (lf 237581)) (node (lf 29140480991253) (lf 105012756250636) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852630117) (lf 828739301813977100) (lf 7852630117) (lf 7852630117)) (lf 3326259)) (node (node (lf 1677910035) (lf 100062001020952) (lf 1677910035) (lf 1677910035)) (node (lf 12416630964) (lf 1004396186532397094) (lf 12416630964) (lf 12416630964)) (node (lf 16175194343) (lf 8117315080136474017828) (lf 16175194343) (lf 16175194343)) (lf 3342691)) (node (node (lf 1319063) (lf 100063611633704) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 134148203995204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056315) (lf 8707854088174666743850) (lf 2056315) (lf 2056315)) (lf 107212048171024))) (node (node (node (lf 1409392645) (lf 1080971125033140276) (lf 1409392645) (lf 1409392645)) (node (lf 837765199679471754) (lf 119853210615894) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8389402717) (lf 990893079265738760) (lf 8389402717) (lf 8389402717)) (lf 3260681)) (node (node (lf 5301985295) (lf 8855139796094808195088) (lf 5301985295) (lf 5301985295)) (node (lf 99517816152213) (lf 1098983321835044876) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040911015) (lf 9002920912068589207564) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 1946378259) (lf 8053850136) (lf 1946378259) (lf 1946378259)) (node (lf 16980074677) (lf 1098983323579875366) (lf 16980074677) (lf 16980074677)) (node (lf 1974509) (lf 828752495953510436) (lf 1974509) (lf 1974509)) (lf 3309941)) (node (node (lf 6509830169) (lf 131948912230440) (lf 6509830169) (lf 6509830169)) (node (lf 1495254456089526340) (lf 1004423676739420234) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 68727732084845) (lf 1098976173398474802) (lf 68727732084845) (lf 68727732084845)) (lf 119859854393368))) (node (node (node (lf 4764852231) (lf 981890282822516800) (lf 4764852231) (lf 4764852231)) (node (lf 11745452175) (lf 105014769303560) (lf 11745452175) (lf 11745452175)) (node (lf 1827023) (lf 666609717644263436) (lf 1827023) (lf 1827023)) (lf 3473689)) (node (node (lf 1319057) (lf 927820694518611984) (lf 1319057) (lf 1319057)) (node (lf 135802102669479) (lf 1062930883168428052) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906726059) (lf 6789167512429386874900) (lf 15906726059) (lf 15906726059)) (lf 3457357)) (node (node (lf 1286173) (lf 810733700605444124) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1004418177570586674) (lf 1564859) (lf 1564859)) (node (lf 16309182643) (lf 8707773020082839044132) (lf 16309182643) (lf 16309182643)) (lf 3359103)) (node (node (lf 1466531) (lf 95665565466670) (lf 1466531) (lf 1466531)) (node (lf 1974417) (lf 1099000919389798492) (lf 1974417) (lf 1974417)) (node (lf 17249050845) (lf 1062950674377801784) (lf 17249050845) (lf 17249050845)) (lf 927848736091652124))) (node (node (node (lf 5033385995) (lf 119859854393430) (lf 5033385995) (lf 5033385995)) (node (lf 32439284424723) (lf 122610311200776) (lf 32439284424723) (lf 32439284424723)) (node (lf 1876131) (lf 747674510937079820) (lf 1876131) (lf 1876131)) (lf 3195173)) (node (node (lf 15944596496403) (lf 102258474024984) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772715033) (lf 122606552924196) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135039063399416036) (lf 1098959680724041748) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3440987)) (node (node (lf 10537312397) (lf 9298239962830412316700) (lf 10537312397) (lf 10537312397)) (node (lf 680003) (lf 6375915588) (lf 680003) (lf 680003)) (node (lf 8121147495) (lf 8707773021182350671910) (lf 8121147495) (lf 8121147495)) (lf 107212047581200)) (node (node (lf 25841275035655) (lf 1080962874669400116) (lf 25841275035655) (lf 25841275035655)) (node (lf 2007261) (lf 990868890009567240) (lf 2007261) (lf 2007261)) (node (lf 2056439) (lf 990902975675990090) (lf 2056439) (lf 2056439)) (lf 107215269134376)))) (node (node (node (node (lf 1597575) (lf 107214061436974) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 1080969471202164800) (lf 57728185999397) (lf 57728185999397)) (node (lf 9224371956933029675210) (lf 91264028819464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304157569216)) (node (node (lf 702640716170477700) (lf 79167521751056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 122604942311436) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852564517) (lf 8707691942095406694412) (lf 7852564517) (lf 7852564517)) (lf 3473719)) (node (node (lf 12282159251) (lf 1080966172666970136) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957843482) (lf 1004403883113906214) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911023) (lf 6789167521225479897124) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 1269903) (lf 102262634922024) (lf 1269903) (lf 1269903)) (node (lf 1053962173196812426) (lf 115455096930374) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332443) (lf 9003074050948594499626) (lf 8255332443) (lf 8255332443)) (lf 107212852920344))) (node (node (node (lf 4630683653) (lf 878307492936286266) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 1135039055815114848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839492374438441861148) (lf 111055641018376) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3408145)) (node (node (lf 11745222791) (lf 864770297587630096) (lf 11745222791) (lf 11745222791)) (node (lf 16443187381) (lf 860278798225293332) (lf 16443187381) (lf 16443187381)) (node (lf 66528037642341) (lf 1062926485121990668) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)) (node (node (lf 6107127827) (lf 138546787581976) (lf 6107127827) (lf 6107127827)) (node (lf 16980123805) (lf 105014769516586) (lf 16980123805) (lf 16980123805)) (node (lf 7852679219) (lf 828752498369429540) (lf 7852679219) (lf 7852679219)) (lf 3449251)) (node (node (lf 10805813393) (lf 131948912312360) (lf 10805813393) (lf 10805813393)) (node (lf 1495254456089477132) (lf 1098989372571549770) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 14020102025499227619436) (lf 9003074055346641010738) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 13087211544))) (node (node (node (lf 13745036271623) (lf 107215269396544) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 6375899144) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12987084341976450695200) (lf 6567779557548658819084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3391773)) (node (node (lf 5570207763) (lf 79172891050000) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 860278799299035172) (lf 135801968320663) (lf 135801968320663)) (node (lf 16846250155) (lf 6789203541226405904404) (lf 16846250155) (lf 16846250155)) (lf 3457359)) (node (node (lf 51129237020685) (lf 9297969746852769595420) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 1098983324385181746) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 68727329415221) (lf 1062939679261524004) (lf 68727329415221) (lf 68727329415221)) (lf 3506559)) (node (node (lf 6778331173) (lf 7084369478396991160372) (lf 6778331173) (lf 6778331173)) (node (lf 50033618214931) (lf 134148204068959) (lf 50033618214931) (lf 50033618214931)) (node (lf 1056891) (lf 115454224416836) (lf 1056891) (lf 1056891)) (lf 89620667432988))) (node (node (node (lf 11476770955) (lf 13087211606) (lf 11476770955) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 129749620613128) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1892515) (lf 765688907164893196) (lf 1892515) (lf 1892515)) (lf 3162407)) (node (node (lf 29138736029701) (lf 131948911853592) (lf 29138736029701) (lf 29138736029701)) (node (lf 35737953542169) (lf 945846088077295652) (lf 35737953542169) (lf 35737953542169)) (node (lf 138554371817700) (lf 9002920916466635718676) (lf 138554371817700) (lf 138554371817700)) (lf 3318163)) (node (node (lf 270363) (lf 95663954444328) (lf 270363) (lf 270363)) (node (lf 56630687948871) (lf 122609103093828) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880247) (lf 801734196724121642) (lf 16577880247) (lf 16577880247)) (lf 783715955024183312)) (node (node (lf 88859811084653856798556166) (lf 8855301946572114755638) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12617996332616565440534) (lf 738671705165299720) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1958111) (lf 1062970465587101788) (lf 1958111) (lf 1958111)) (lf 10939531304))))) (node (node (node (node (node (lf 286725) (lf 138551552344104) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 8855301948771138011194) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398278171) (lf 765702099425329160) (lf 51133398278171) (lf 51133398278171)) (lf 8658067553)) (node (node (lf 13624369291) (lf 1135026963804553306) (lf 13624369291) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 1004384090159480844) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1990819) (lf 6789203536828359393292) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 10182836931262867980292) (lf 1080959575597105176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953443865) (lf 122606553202724) (lf 35737953443865) (lf 35737953443865)) (node (lf 7584211023) (lf 9003074038853966594068) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 221199) (lf 927840484519739432) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 12818645060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 70926621122665) (lf 828755796904312874) (lf 70926621122665) (lf 70926621122665)) (lf 864780748316999696))) (node (node (node (lf 1597587) (lf 1135002774548742190) (lf 1597587) (lf 1597587)) (node (lf 3154468875) (lf 1135012667536113728) (lf 3154468875) (lf 3154468875)) (node (lf 1810525) (lf 990885382684229640) (lf 1810525) (lf 1810525)) (lf 3227907)) (node (node (lf 1171471) (lf 1080943082922508304) (lf 1171471) (lf 1171471)) (node (lf 12416622771) (lf 990868890211549196) (lf 12416622771) (lf 12416622771)) (node (lf 134156258156708) (lf 76972793823244) (lf 134156258156708) (lf 134156258156708)) (lf 3506491)) (node (node (lf 31337759285257) (lf 105561169854488) (lf 31337759285257) (lf 31337759285257)) (node (lf 16845856939) (lf 1004413778718703654) (lf 16845856939) (lf 16845856939)) (node (lf 13577380161132323242088) (lf 9002776810074652622884) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3441009)) (node (node (lf 8191210140627507527822) (lf 1080969471201902632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315628107) (lf 129755190755398) (lf 7315628107) (lf 7315628107)) (node (lf 16980599003) (lf 9002839868166017318962) (lf 16980599003) (lf 16980599003)) (lf 107214463729688))) (node (node (node (lf 90169886736517) (lf 107214866743354) (lf 90169886736517) (lf 90169886736517)) (node (lf 164933992267788) (lf 76972189384712) (lf 164933992267788) (lf 164933992267788)) (node (lf 138553297944732) (lf 120953259130888) (lf 138553297944732) (lf 138553297944732)) (lf 3178773)) (node (node (lf 1224996691971784716) (lf 6862999522521609830416) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9002839869819446395028) (lf 81370236370964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449976939) (lf 6789140490831622602772) (lf 7449976939) (lf 7449976939)) (lf 3211591)) (node (node (lf 10537361547) (lf 85767678656540) (lf 10537361547) (lf 10537361547)) (node (lf 138550948823196) (lf 1004423674591936554) (lf 138550948823196) (lf 138550948823196)) (node (lf 16846332147) (lf 90166933356580) (lf 16846332147) (lf 16846332147)) (lf 3375485)) (node (node (lf 303139) (lf 138546787581992) (lf 303139) (lf 303139)) (node (lf 12322920488879339913230) (lf 1062964968028889170) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139105067245805) (lf 1098979471933341752) (lf 139105067245805) (lf 139105067245805)) (lf 878297595318222876))) (node (node (node (lf 9740061023700435124228) (lf 1135014321366990912) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12886327440) (lf 111063492804616) (lf 12886327440) (lf 12886327440)) (node (lf 843843) (lf 8117306059743079727116) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 12013723795) (lf 85768349646872) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 860288694903832612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389501035) (lf 828743699860488212) (lf 8389501035) (lf 8389501035)) (lf 3277139)) (node (node (lf 10478164980977407000588) (lf 9298023790048298139676) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559289) (lf 1004418177973239864) (lf 17248559289) (lf 17248559289)) (node (lf 13724936101522781798452) (lf 765703203097755686) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 95668450910254)) (node (node (lf 98967120789636) (lf 8855301945472603127860) (lf 98967120789636) (lf 98967120789636)) (node (lf 16309248211) (lf 738667307118723080) (lf 16309248211) (lf 16309248211)) (node (lf 1007727) (lf 120953259130948) (lf 1007727) (lf 1007727)) (lf 1135014318951071772)))) (node (node (node (node (lf 1106053) (lf 837765199141748782) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 1135009369001033786) (lf 31338833174565) (lf 31338833174565)) (node (lf 104576584825608357357961242) (lf 909817289648668680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658034753)) (node (node (lf 1946296333) (lf 10939727968) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579237) (lf 1004400582834143244) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852597349) (lf 801717706465624076) (lf 7852597349) (lf 7852597349)) (lf 3162419)) (node (node (lf 10537312389) (lf 1080962874132037656) (lf 10537312389) (lf 10537312389)) (node (lf 106115288719541) (lf 1098968476817285156) (lf 106115288719541) (lf 106115288719541)) (node (lf 7449731119) (lf 747687702660694052) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 778255) (lf 1135006070465789992) (lf 778255) (lf 778255)) (node (lf 7181393995) (lf 129749620613188) (lf 7181393995) (lf 7181393995)) (node (lf 13872496543863466164280) (lf 1062942977796112426) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981874338628845584))) (node (node (node (lf 1409359877) (lf 981891933230809140) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 1135020364117311566) (lf 102816082649227) (lf 102816082649227)) (node (lf 8389369947) (lf 97863514603528) (lf 8389369947) (lf 8389369947)) (lf 3350935)) (node (node (lf 5301723147) (lf 6641530507245635469328) (lf 5301723147) (lf 5301723147)) (node (lf 12148170917) (lf 122604942589964) (lf 12148170917) (lf 12148170917)) (node (lf 7047274567) (lf 8117477196528920117260) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 10330428900450345598984) (lf 113257751363608) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953542813) (lf 105014501376038) (lf 12953542813) (lf 12953542813)) (node (lf 1657395039200706664) (lf 8117369123332002562084) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313)) (node (node (lf 6509830173) (lf 113257751363624) (lf 6509830173) (lf 6509830173)) (node (lf 6241689613) (lf 134155384815686) (lf 6241689613) (lf 6241689613)) (node (lf 16846119099) (lf 990889780730953778) (lf 16846119099) (lf 16846119099)) (lf 113262784528408))) (node (node (node (lf 2617319431) (lf 927847087293972544) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 105014366601224) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778327) (lf 6789068428839538032652) (lf 778327) (lf 778327)) (lf 3375385)) (node (node (lf 1187983) (lf 9297969740255699828752) (lf 1187983) (lf 1187983)) (node (lf 93696104730989123407757334) (lf 990873288258060308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040960235) (lf 8707601874500905631764) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 14698111115) (lf 85769960357916) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1004403883919212594) (lf 516151) (lf 516151)) (node (lf 16577880243) (lf 1098968476817080356) (lf 16577880243) (lf 16577880243)) (lf 3473789)) (node (node (lf 1351843) (lf 864786794020339758) (lf 1351843) (lf 1351843)) (node (lf 1974479) (lf 1062970465587028060) (lf 1974479) (lf 1974479)) (node (lf 141304224719085) (lf 990893080071340088) (lf 141304224719085) (lf 141304224719085)) (lf 878304192388087836))) (node (node (node (lf 2885787659) (lf 113262784872526) (lf 2885787659) (lf 2885787659)) (node (lf 131954281660560) (lf 122609640030216) (lf 131954281660560) (lf 131954281660560)) (node (lf 1925349) (lf 6272640659568023879692) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 14161436819) (lf 95660598951960) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 122606552907812) (lf 35737953558569) (lf 35737953558569)) (node (lf 925805) (lf 909808493555908628) (lf 925805) (lf 925805)) (lf 3539287)) (node (node (lf 14832345243) (lf 1080949679992864796) (lf 14832345243) (lf 14832345243)) (node (lf 565315) (lf 1062972119954849848) (lf 565315) (lf 565315)) (node (lf 1135041812513980596) (lf 8707691956389057855526) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 119859854393379)) (node (node (lf 1026919682161262724) (lf 1080962874132398132) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 2007251) (lf 828739301008310280) (lf 2007251) (lf 2007251)) (node (lf 115457138689183988937637950) (lf 1099008059235991620) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214597963816)))) (node (node (node (node (lf 1597573) (lf 95668451065902) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 9298086860234290741312) (lf 57728185999399) (lf 57728185999399)) (node (lf 121510733373595) (lf 1098968476816801800) (lf 121510733373595) (lf 121510733373595)) (lf 17249050865)) (node (node (lf 86321394720907) (lf 131954482544752) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412517) (lf 76972189843468) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315693637) (lf 7453313345080875483148) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 3691192343) (lf 100063611633688) (lf 3691192343) (lf 3691192343)) (node (lf 12886417590) (lf 860285396503117862) (lf 12886417590) (lf 12886417590)) (node (lf 16175194319) (lf 747687705076613156) (lf 16175194319) (lf 16175194319)) (lf 3178857)) (node (node (lf 1319055) (lf 864793387331960872) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212802) (lf 134155384815684) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389615731) (lf 9003001993354556440618) (lf 8389615731) (lf 8389615731)) (lf 107212048367632))) (node (node (node (lf 2483134469) (lf 1135014320561684532) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 138546787385430) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6510321693) (lf 101162049536008) (lf 6510321693) (lf 6510321693)) (lf 3293449)) (node (node (lf 11745239183) (lf 702640714760290320) (lf 11745239183) (lf 11745239183)) (node (lf 134702322573477) (lf 1098955282677751820) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577781927) (lf 990868890815528972) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 1946378251) (lf 138546787385368) (lf 1946378251) (lf 1946378251)) (node (lf 16980074653) (lf 1099000915765919782) (lf 16980074653) (lf 16980074653)) (node (lf 2105585) (lf 7453313358275015016484) (lf 2105585) (lf 2105585)) (lf 3252619)) (node (node (lf 4362346513) (lf 138546787303464) (lf 4362346513) (lf 4362346513)) (node (lf 1495245658788495372) (lf 122609103339594) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 70926889558125) (lf 9002920932959310135346) (lf 70926889558125) (lf 70926889558125)) (lf 10939531288))) (node (node (node (lf 4765048839) (lf 981891934036115520) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 122607492284424) (lf 16040452267) (lf 16040452267)) (node (lf 1585337444088922204) (lf 8707529812508821061644) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073)) (node (node (lf 1204243) (lf 79171280355344) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 1062972117538930708) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040943819) (lf 765693307493105684) (lf 16040943819) (lf 16040943819)) (lf 3490125)) (node (node (lf 51129237069845) (lf 810733701276532764) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564855) (lf 1004423675128807474) (lf 1564855) (lf 1564855)) (node (lf 2007157) (lf 990882084955062308) (lf 2007157) (lf 2007157)) (lf 3383707)) (node (node (lf 1351717) (lf 1080959576134516782) (lf 1351717) (lf 1351717)) (node (lf 16107815056) (lf 129755190755432) (lf 16107815056) (lf 16107815056)) (node (lf 16980549869) (lf 1098979471933636664) (lf 16980549869) (lf 16980549869)) (lf 107212853395484))) (node (node (node (lf 5033517067) (lf 10939531350) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 6980100104) (lf 63225878470707) (lf 63225878470707)) (node (lf 1925351) (lf 8707610877302113878028) (lf 1925351) (lf 1925351)) (lf 3260709)) (node (node (lf 29139004465171) (lf 105557411561496) (lf 29139004465171) (lf 29139004465171)) (node (lf 66524279136297) (lf 909832139095752740) (lf 66524279136297) (lf 66524279136297)) (node (lf 1135039063399416036) (lf 1098959680724058132) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 14832345237) (lf 1134992876326813724) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 14965850180) (lf 1663171) (lf 1663171)) (node (lf 8121147479) (lf 990883184466690086) (lf 8121147479) (lf 8121147479)) (lf 734172510832263184)) (node (node (lf 56628003282983) (lf 9298239976024551850036) (lf 56628003282983) (lf 56628003282983)) (node (lf 1810581) (lf 76972793364488) (lf 1810581) (lf 1810581)) (node (lf 2056431) (lf 8707854105766852788298) (lf 2056431) (lf 2056431)) (lf 113260637044776)))) (node (node (node (node (lf 1204363) (lf 1080959579020197934) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 105561170116672) (lf 57727112224777) (lf 57727112224777)) (node (lf 8191345281055680184474) (lf 990883183660941320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3162371)) (node (node (lf 79174300680324) (lf 810727101253746704) (lf 79174300680324) (lf 79174300680324)) (node (lf 64325255864341) (lf 909804096918732812) (lf 64325255864341) (lf 64325255864341)) (node (lf 6778560549) (lf 9002839847275296391180) (lf 6778560549) (lf 6778560549)) (lf 3506487)) (node (node (lf 12282159239) (lf 927847081589604376) (lf 12282159239) (lf 12282159239)) (node (lf 12550824107) (lf 105014501081126) (lf 12550824107) (lf 12550824107)) (node (lf 16040714415) (lf 765702101170208804) (lf 16040714415) (lf 16040714415)) (lf 3211631)) (node (node (lf 1564827) (lf 1135009369000722472) (lf 1564827) (lf 1564827)) (node (lf 8634058124478159274122) (lf 122609640030278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266907) (lf 828760192534904882) (lf 8255266907) (lf 8255266907)) (lf 10939072536))) (node (node (node (lf 4630814725) (lf 927843788759089210) (lf 4630814725) (lf 4630814725)) (node (lf 2885984269) (lf 138546787582048) (lf 2885984269) (lf 2885984269)) (node (lf 16980353243) (lf 6979878920) (lf 16980353243) (lf 16980353243)) (lf 3440913)) (node (node (lf 13892968591) (lf 79171279978512) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025317) (lf 1004403881905946644) (lf 134702591025317) (lf 134702591025317)) (node (lf 66528037642281) (lf 1098955282677825548) (lf 66528037642281) (lf 66528037642281)) (lf 3260741)) (node (node (lf 3959644171) (lf 783712100156768284) (lf 3959644171) (lf 3959644171)) (node (lf 16980025501) (lf 93464864260138) (lf 16980025501) (lf 16980025501)) (node (lf 7986896979) (lf 8707691955289546227748) (lf 7986896979) (lf 7986896979)) (lf 3506553)) (node (node (lf 12953329821) (lf 8053850152) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 1098989367538212938) (lf 1695823) (lf 1695823)) (node (lf 14020102025499227619420) (lf 909828284765208632) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 138551552344088))) (node (node (node (lf 22541666164743) (lf 1080969474624847936) (lf 22541666164743) (lf 22541666164743)) (node (lf 12953444497) (lf 14965833736) (lf 12953444497) (lf 12953444497)) (node (lf 1585337444088922144) (lf 6789140486433576091660) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3440925)) (node (node (lf 5570453523) (lf 1134986279256850448) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 1004393987374891044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772246187) (lf 801722102096216084) (lf 15772246187) (lf 15772246187)) (lf 3490127)) (node (node (lf 10477894764999764770828) (lf 7600923335263932383260) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320504) (lf 101161445654584) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727597867109) (lf 1098968476817358884) (lf 68727597867109) (lf 68727597867109)) (lf 107212047671312)) (node (node (lf 3557072901) (lf 8855274923874838855732) (lf 3557072901) (lf 3557072901)) (node (lf 12470512453668972421186) (lf 134155384815720) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1056887) (lf 990902974870536260) (lf 1056887) (lf 1056887)) (lf 107212853477404))) (node (node (node (lf 13624254603) (lf 138551552344150) (lf 13624254603) (lf 13624254603)) (node (lf 102816619602099) (lf 129757338238984) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990891) (lf 7453250294686092181516) (lf 1990891) (lf 1990891)) (lf 3309863)) (node (node (lf 29139004465157) (lf 8053391384) (lf 29139004465157) (lf 29139004465157)) (node (lf 66524816023605) (lf 1004418176631062564) (lf 66524816023605) (lf 66524816023605)) (node (lf 138554573168868) (lf 8707854076080038838292) (lf 138554573168868) (lf 138554573168868)) (lf 3375457)) (node (node (lf 270359) (lf 1135002771930857512) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 115455096930372) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781943) (lf 8117369126630537445418) (lf 16577781943) (lf 16577781943)) (lf 810737552788455440)) (node (node (lf 88859811120682653817520134) (lf 864791192066850870) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248672278) (lf 801722100888010760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 1099008059235991656) (lf 1958079) (lf 1958079)) (lf 131952334995496))))) (node (node (node (node (node (lf 155655) (lf 810743601377476654) (lf 155655) (lf 155655)) (node (lf 1035923583015338118) (lf 864793391090106426) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 67626072694811) (lf 801730896981164040) (lf 67626072694811) (lf 67626072694811)) (lf 8658067521)) (node (node (lf 13624500363) (lf 1135026965952036954) (lf 13624500363) (lf 13624500363)) (node (lf 8929061900174174208146) (lf 1004392886252634124) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929278100447367282850) (lf 801717704049704972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 10182836931263069331460) (lf 95665565057048) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524816023593) (lf 1062954526426628132) (lf 66524816023593) (lf 66524816023593)) (node (lf 7584210991) (lf 6272640672762163413028) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 516123) (lf 981883680853491752) (lf 516123) (lf 516123)) (node (lf 1663051) (lf 6980100164) (lf 1663051) (lf 1663051)) (node (lf 66528306077753) (lf 8707691958588081111082) (lf 66528306077753) (lf 66528306077753)) (lf 878307490117713936))) (node (node (node (lf 7158066364012550996100) (lf 1135014320159031342) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7181033515) (lf 113256140816462) (lf 7181033515) (lf 7181033515)) (node (lf 6510321755) (lf 93465468026888) (lf 6510321755) (lf 6510321755)) (lf 3285391)) (node (node (lf 3154255887) (lf 79172890460176) (lf 3154255887) (lf 3154255887)) (node (lf 101716973740197) (lf 1004423672578670604) (lf 101716973740197) (lf 101716973740197)) (node (lf 1892455) (lf 1062926485121695756) (lf 1892455) (lf 1892455)) (lf 3522875)) (node (node (lf 10330320810210796666888) (lf 1135012667535654936) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845856923) (lf 1004418176765280294) (lf 16845856923) (lf 16845856923)) (node (lf 13577380161132323242088) (lf 6789203550022498926628) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3457393)) (node (node (lf 2214830105) (lf 105561169854504) (lf 2214830105) (lf 2214830105)) (node (lf 6241738765) (lf 129749620613190) (lf 6241738765) (lf 6241738765)) (node (lf 16980598971) (lf 97861233049650) (lf 16980598971) (lf 16980598971)) (lf 107214866432024))) (node (node (node (lf 1105927) (lf 107214866939962) (lf 1105927) (lf 1105927)) (node (lf 164933992218636) (lf 122604941836296) (lf 164933992218636) (lf 164933992218636)) (node (lf 1826911) (lf 129749620686856) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 1224996691971784712) (lf 810727104206766096) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1499191) (lf 122605479182356) (lf 1499191) (lf 1499191)) (node (lf 7315742795) (lf 738671707312914452) (lf 7315742795) (lf 7315742795)) (lf 3260743)) (node (node (lf 12550643867) (lf 981870486713860124) (lf 12550643867) (lf 12550643867)) (node (lf 138551351476380) (lf 122606955855914) (lf 138551351476380) (lf 138551351476380)) (node (lf 16443662547) (lf 1062939679261229092) (lf 16443662547) (lf 16443662547)) (lf 3391869)) (node (node (lf 319523) (lf 6715425586424339398702) (lf 319523) (lf 319523)) (node (lf 16040714443) (lf 1062972121699680338) (lf 16040714443) (lf 16040714443)) (node (lf 16980599029) (lf 1062950674377523256) (lf 16980599029) (lf 16980599029)) (lf 878300893853155356))) (node (node (node (lf 9740061028098481635332) (lf 113262784593998) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16107700398) (lf 122609103093768) (lf 16107700398) (lf 16107700398)) (node (lf 843811) (lf 738667311682322444) (lf 843811) (lf 843811)) (lf 3408159)) (node (node (lf 14161207443) (lf 1080949679992307736) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 1004403882979688484) (lf 1515577) (lf 1515577)) (node (lf 893035) (lf 8117396136133673811988) (lf 893035) (lf 893035)) (lf 3359063)) (node (node (lf 10478164982626875768844) (lf 927827291588378652) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581217) (lf 990893079467360312) (lf 1581217) (lf 1581217)) (node (lf 16980549875) (lf 8707628905994274553894) (lf 16980549875) (lf 16980549875)) (lf 107214463729699)) (node (node (lf 125356406513826) (lf 864790092555223092) (lf 125356406513826) (lf 125356406513826)) (node (lf 14698569875) (lf 747674506507681800) (lf 14698569875) (lf 14698569875)) (node (lf 974959) (lf 1062970465587003460) (lf 974959) (lf 974959)) (lf 95668450738216)))) (node (node (node (node (lf 1138821) (lf 878304193596047406) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 1080966173204283450) (lf 22542605918217) (lf 22542605918217)) (node (lf 104576584825608357357895706) (lf 990882084149297160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657969249)) (node (node (lf 1946296333) (lf 13087211616) (lf 1946296333) (lf 1946296333)) (node (lf 31339638579221) (lf 828739303625916428) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047258181) (lf 8707664920497642422284) (lf 7047258181) (lf 7047258181)) (lf 3277107)) (node (node (lf 12147990677) (lf 1135006070465789976) (lf 12147990677) (lf 12147990677)) (node (lf 105565532897460) (lf 1099000915631702052) (lf 105565532897460) (lf 105565532897460)) (node (lf 110620845065368920025317422) (lf 747687702794911780) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3260771)) (node (node (lf 86441664369572614215221262) (lf 864791188308672552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 129757338239044) (lf 50033081278475) (lf 50033081278475)) (node (lf 13872528070710259417144) (lf 1062942977796128810) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 79171279937552))) (node (node (node (lf 2483101701) (lf 98966986031156) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 1080977168320561230) (lf 129205167055019) (lf 129205167055019)) (node (lf 6241869853) (lf 1098976173398310920) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 3154239495) (lf 7084252365015470014480) (lf 3154239495) (lf 3154239495)) (node (lf 12148170901) (lf 1062926485121916940) (lf 12148170901) (lf 12148170901)) (node (lf 7047274535) (lf 909804097522712588) (lf 7047274535) (lf 7047274535)) (lf 3440961)) (node (node (lf 10330428900450345582600) (lf 138546787303448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980123835) (lf 1062954526560845862) (lf 16980123835) (lf 16980123835)) (node (lf 16175194349) (lf 8707664933691781955620) (lf 16175194349) (lf 16175194349)) (lf 3178869)) (node (node (lf 2214797329) (lf 1135020364117164072) (lf 2214797329) (lf 2214797329)) (node (lf 7315431437) (lf 945866978798223434) (lf 7315431437) (lf 7315431437)) (node (lf 9298289549712696230074) (lf 97863514751026) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 10939449368))) (node (node (node (lf 4764803079) (lf 927848738507571264) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 122606552645640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778319) (lf 666609715228344332) (lf 778319) (lf 778319)) (lf 3408153)) (node (node (lf 10805715085) (lf 864770299735310352) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 1004423673115541524) (lf 101717107957927) (lf 101717107957927)) (node (lf 16846266603) (lf 9002749779680795328532) (lf 16846266603) (lf 16846266603)) (lf 3375437)) (node (node (lf 14698373275) (lf 1134992876326158364) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 122607492431922) (lf 516143) (lf 516143)) (node (lf 16846315731) (lf 8117477209723059650596) (lf 16846315731) (lf 16846315731)) (lf 3506557)) (node (node (lf 1368227) (lf 927837188803641390) (lf 1368227) (lf 1368227)) (node (lf 1695889) (lf 1062972122370768988) (lf 1695889) (lf 1695889)) (node (lf 17249050869) (lf 8707854095871248138296) (lf 17249050869) (lf 17249050869)) (lf 864780749122306076))) (node (node (node (lf 5033271307) (lf 1135020366734786638) (lf 5033271307) (lf 5033271307)) (node (lf 16107700368) (lf 120959097602056) (lf 16107700368) (lf 16107700368)) (node (lf 1990885) (lf 6789149493632830849036) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 98959536488472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558553) (lf 105014366879780) (lf 35737953558553) (lf 35737953558553)) (node (lf 8389501029) (lf 990873288056537108) (lf 8389501029) (lf 8389501029)) (lf 3359067)) (node (node (lf 10805813389) (lf 85769960816668) (lf 10805813389) (lf 10805813389)) (node (lf 581699) (lf 1099000916973879352) (lf 581699) (lf 581699)) (node (lf 2023543) (lf 909818389160558630) (lf 2023543) (lf 2023543)) (lf 10939531331)) (node (node (lf 1368103) (lf 98964100350004) (lf 1368103) (lf 1368103)) (node (lf 1728661) (lf 76970377445384) (lf 1728661) (lf 1728661)) (node (lf 2105591) (lf 990902974870536262) (lf 2105591) (lf 2105591)) (lf 102265520603176)))) (node (node (node (node (lf 1138823) (lf 107214061355054) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 1080969471202082880) (lf 57727112241161) (lf 57727112241161)) (node (lf 138003407855819) (lf 765703198936973320) (lf 138003407855819) (lf 138003407855819)) (lf 17249050817)) (node (node (lf 86321394720901) (lf 138551552344184) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412501) (lf 122604942295052) (lf 64324987412501) (lf 64324987412501)) (node (lf 7315693605) (lf 8117396131735627300876) (lf 7315693605) (lf 7315693605)) (lf 3424565)) (node (node (lf 5838675991) (lf 864793387331960856) (lf 5838675991) (lf 5838675991)) (node (lf 12886417588) (lf 1004400584578973734) (lf 12886417588) (lf 12886417588)) (node (lf 16175194287) (lf 8707610890496253411364) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 1826977) (lf 102261024309288) (lf 1826977) (lf 1826977)) (node (lf 981897982089117834) (lf 111063492804678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389615707) (lf 1062942977796407338) (lf 8389615707) (lf 8389615707)) (lf 1134996725959720976))) (node (node (node (lf 4630618117) (lf 107214598225974) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 1080983764853325914) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725987057693) (lf 1062950674377408520) (lf 68725987057693) (lf 68725987057693)) (lf 3326217)) (node (node (lf 13892722831) (lf 9297861653864642740240) (lf 13892722831) (lf 13892722831)) (node (lf 12416622757) (lf 1099000914021089292) (lf 12416622757) (lf 12416622757)) (node (lf 135255904018598) (lf 8707854071681992327180) (lf 135255904018598) (lf 135255904018598)) (lf 3547567)) (node (node (lf 3959660571) (lf 131949449314328) (lf 3959660571) (lf 3959660571)) (node (lf 12953493661) (lf 860285396771553322) (lf 12953493661) (lf 12953493661)) (node (lf 1990771) (lf 7748461263454904713252) (lf 1990771) (lf 1990771)) (lf 3375481)) (node (node (lf 6509830161) (lf 119853210615848) (lf 6509830161) (lf 6509830161)) (node (lf 1495254454881517580) (lf 1062960569982378058) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 68727329366109) (lf 9003001997752602951730) (lf 68727329366109) (lf 68727329366109)) (lf 13087014936))) (node (node (node (lf 11208351879) (lf 105559559241763) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 122607894986760) (lf 11745419407) (lf 11745419407)) (node (lf 1585320401457348640) (lf 9002677717688710758412) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522841)) (node (node (lf 1812111379) (lf 981863890047156240) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 1098983322371915796) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040943787) (lf 8707628896098669903892) (lf 16040943787) (lf 16040943787)) (lf 3359055)) (node (node (lf 18143888187405) (lf 8855247889082935050268) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564847) (lf 1062954527366152242) (lf 1564847) (lf 1564847)) (node (lf 68727597867123) (lf 8707854084876131860516) (lf 68727597867123) (lf 68727597867123)) (lf 3408255)) (node (node (lf 3557105701) (lf 9298239972726016966702) (lf 3557105701) (lf 3557105701)) (node (lf 1728595) (lf 129749620686943) (lf 1728595) (lf 1728595)) (node (lf 16980484317) (lf 9003074058645175894072) (lf 16980484317) (lf 16980484317)) (lf 981874339434151964))) (node (node (node (lf 9597722763) (lf 13087014998) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 14966128648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990887) (lf 6789167508031340363788) (lf 1990887) (lf 1990887)) (lf 3309861)) (node (node (lf 15944596496389) (lf 113254932480024) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279136281) (lf 1004413778584485924) (lf 66524279136281) (lf 66524279136281)) (node (lf 131957302051044) (lf 8117477200926966628372) (lf 131957302051044) (lf 131957302051044)) (lf 3539291)) (node (node (lf 14832345229) (lf 810743593928343592) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 111055641018431) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 1062940778773151782) (lf 8121147447) (lf 8121147447)) (lf 878287698908119056)) (node (node (lf 30239321546759) (lf 1135006070466347060) (lf 30239321546759) (lf 30239321546759)) (node (lf 2007189) (lf 1062926485121237000) (lf 2007189) (lf 2007189)) (node (lf 2056383) (lf 1062960569982451786) (lf 2056383) (lf 2056383)) (lf 5771911208)))) (node (node (node (node (lf 1335435) (lf 1080971124630487086) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 1135012667535917120) (lf 57728185999369) (lf 57728185999369)) (node (lf 9224371956933029675162) (lf 91266444738568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3187075)) (node (node (lf 85771571798154) (lf 864770297587499024) (lf 85771571798154) (lf 85771571798154)) (node (lf 64324987297813) (lf 1004413776973873164) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443613413) (lf 909804095509397516) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 100065692762246) (lf 981890277923356696) (lf 100065692762246) (lf 100065692762246)) (node (lf 12550824091) (lf 91265841004582) (lf 12550824091) (lf 12550824091)) (node (lf 8855513644349823500462) (lf 765702101304426532) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 1826971) (lf 927847081589604392) (lf 1826971) (lf 1826971)) (node (lf 6241738821) (lf 120952655151174) (lf 6241738821) (lf 6241738821)) (node (lf 8255135803) (lf 8117396152626348228658) (lf 8255135803) (lf 8255135803)) (lf 13086556184))) (node (node (node (lf 10000375941) (lf 981886984287633466) (lf 10000375941) (lf 10000375941)) (node (lf 7315218469) (lf 1135039055815180400) (lf 7315218469) (lf 7315218469)) (node (lf 14832853149) (lf 129749620391944) (lf 14832853149) (lf 14832853149)) (lf 3457297)) (node (node (lf 1187857) (lf 1080943082922639376) (lf 1187857) (lf 1187857)) (node (lf 12148056213) (lf 105013293121556) (lf 12148056213) (lf 12148056213)) (node (lf 13282160193960349040680) (lf 9003074034455920082956) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293509)) (node (node (lf 6107389979) (lf 810733698323644444) (lf 6107389979) (lf 6107389979)) (node (lf 105565599989916) (lf 122606955561002) (lf 105565599989916) (lf 105565599989916)) (node (lf 8255332403) (lf 9002839860469435924516) (lf 8255332403) (lf 8255332403)) (lf 3539321)) (node (node (lf 12953329809) (lf 138546787385384) (lf 12953329809) (lf 12953329809)) (node (lf 61028197523471) (lf 1004423677276291154) (lf 61028197523471) (lf 61028197523471)) (node (lf 14020102025499227553884) (lf 990893079265837112) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 89620666974236))) (node (node (node (lf 13745036271621) (lf 1080971125838446656) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174817455) (lf 12818366472) (lf 16174817455) (lf 16174817455)) (node (lf 843877) (lf 738667309266403340) (lf 843877) (lf 843877)) (lf 3473693)) (node (node (lf 10134659219) (lf 85764591550488) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 860280998322323492) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224444023324234301610) (lf 801722102230433812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162451)) (node (node (lf 85837127537679366701088780) (lf 864776896805077020) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 122607895085112) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727597867061) (lf 9003074047650059616292) (lf 68727597867061) (lf 68727597867061)) (lf 89619861889040)) (node (node (lf 6778429477) (lf 837768494790950964) (lf 6778429477) (lf 6778429477)) (node (lf 12470404365078690807826) (lf 1099008064269221996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1056879) (lf 111057654333508) (lf 1056879) (lf 1056879)) (lf 1080971123422527516))) (node (node (node (lf 11476787339) (lf 119857706958938) (lf 11476787339) (lf 11476787339)) (node (lf 100617462112403) (lf 134148203995144) (lf 100617462112403) (lf 100617462112403)) (node (lf 1925315) (lf 8117333081340843999244) (lf 1925315) (lf 1925315)) (lf 3326247)) (node (node (lf 10182728842672787832836) (lf 138546786926616) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 31339638497305) (lf 990896932388569124) (lf 31339638497305) (lf 31339638497305)) (node (lf 1957999) (lf 9003001981259928535060) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 270351) (lf 819754091852234792) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 122609640030276) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805928259766) (lf 9002812842170206535722) (lf 135805928259766) (lf 135805928259766)) (lf 878300893047848976)) (node (node (lf 100617059360903) (lf 100062001283126) (lf 100617059360903) (lf 100617059360903)) (node (lf 12618104422856248573974) (lf 828743699054886920) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 9445859000902036996286) (lf 10939727912))))) (node (node (node (node (node (lf 286739) (lf 878300895061114926) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 8855364999165921312826) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104576584825608357357961290) (lf 828752495148040200) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8658034801)) (node (node (lf 1155085) (lf 131952334995552) (lf 1155085) (lf 1155085)) (node (lf 8929061901273685835922) (lf 860278797688422412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1876069) (lf 7453286323483111211020) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 10537312403) (lf 864790088797028376) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023577) (lf 1062972118612672548) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449960527) (lf 6567788577942053109796) (lf 7449960527) (lf 7449960527)) (lf 3539297)) (node (node (lf 188431) (lf 98962489376808) (lf 188431) (lf 188431)) (node (lf 6107553867) (lf 14966128708) (lf 6107553867) (lf 6107553867)) (node (lf 113643749955258445950943288) (lf 9002839863767970807850) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 927831143100301328))) (node (node (node (lf 1089541) (lf 878307492533633076) (lf 1089541) (lf 1089541)) (node (lf 3959775243) (lf 981897974907617358) (lf 3959775243) (lf 3959775243)) (node (lf 68725987057755) (lf 1062942977795899400) (lf 68725987057755) (lf 68725987057755)) (lf 3293443)) (node (node (lf 5301739535) (lf 1134986279256260624) (lf 5301739535) (lf 5301739535)) (node (lf 101716973740181) (lf 105012756545548) (lf 101716973740181) (lf 101716973740181)) (node (lf 7449944167) (lf 1098955282677530636) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 10330428900450345598996) (lf 113256140750872) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227823600260169882) (lf 990896932522786854) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1657386792662171752) (lf 801730898189238308) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3482023)) (node (node (lf 2214830097) (lf 1135012667535654952) (lf 2214830097) (lf 2214830097)) (node (lf 7315480589) (lf 129757338239046) (lf 7315480589) (lf 7315480589)) (node (lf 16846315739) (lf 909824986230325298) (lf 16846315739) (lf 16846315739)) (lf 105564055535640))) (node (node (node (lf 1006706695) (lf 1135009371618508858) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 81370235961352) (lf 1433647) (lf 1433647)) (node (lf 794719) (lf 6051198665889813790732) (lf 794719) (lf 794719)) (lf 3293461)) (node (node (lf 1224996691971768328) (lf 8855247882485865283600) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 93696104730989123407855654) (lf 1004413777510744084) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7315742763) (lf 738671707447132180) (lf 7315742763) (lf 7315742763)) (lf 3293511)) (node (node (lf 14698127515) (lf 85768349745180) (lf 14698127515) (lf 14698127515)) (node (lf 532543) (lf 1062972119015325738) (lf 532543) (lf 532543)) (node (lf 16443662515) (lf 1098968476817063972) (lf 16443662515) (lf 16443662515)) (lf 3416479)) (node (node (lf 352291) (lf 810743598491795502) (lf 352291) (lf 352291)) (node (lf 13893197967) (lf 120953259155548) (lf 13893197967) (lf 13893197967)) (node (lf 16980599021) (lf 8117477220718175928376) (lf 16980599021) (lf 16980599021)) (lf 878301993364799516))) (node (node (node (lf 9740061028098951421956) (lf 113260637192270) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16107552912) (lf 115461539381256) (lf 16107552912) (lf 16107552912)) (node (lf 106994141370981130044981282) (lf 8707601870102859120652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440927)) (node (node (lf 12013756563) (lf 85769960259608) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 105014366863396) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389533805) (lf 828743702276407316) (lf 8389533805) (lf 8389533805)) (lf 3424599)) (node (node (lf 10537361557) (lf 85768350122012) (lf 10537361557) (lf 10537361557)) (node (lf 2105537) (lf 1004423675531460664) (lf 2105537) (lf 2105537)) (node (lf 16980549861) (lf 828753595465138214) (lf 16980549861) (lf 16980549861)) (lf 107214597963811)) (node (node (lf 125355399856260) (lf 9298023803242437673012) (lf 125355399856260) (lf 125355399856260)) (node (lf 1089990970752647314) (lf 765688905285599240) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 974911) (lf 129749620686916) (lf 974911) (lf 974911)) (lf 98966985670696)))) (node (node (node (node (lf 1204357) (lf 864786796906020910) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 927847082797678656) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510733439179) (lf 90166933094408) (lf 121510733439179) (lf 121510733439179)) (lf 8657969217)) (node (node (lf 139277) (lf 138549404860512) (lf 139277) (lf 139277)) (node (lf 64325255864371) (lf 1004403881369075724) (lf 64325255864371) (lf 64325255864371)) (node (lf 7047258149) (lf 9002812825677532119052) (lf 7047258149) (lf 7047258149)) (lf 3309875)) (node (node (lf 810733704834072708) (lf 864791188308672536) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105565532897460) (lf 860280998456541222) (lf 105565532897460) (lf 105565532897460)) (node (lf 16175194347) (lf 7453232293481722200100) (lf 16175194347) (lf 16175194347)) (lf 3309923)) (node (node (lf 1319067) (lf 100062001020968) (lf 1319067) (lf 1319067)) (node (lf 58829979607051) (lf 134153237332036) (lf 58829979607051) (lf 58829979607051)) (node (lf 13872528070710125199416) (lf 8707773023381373927466) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 89619862126608))) (node (node (node (lf 4630585349) (lf 107214464090164) (lf 4630585349) (lf 4630585349)) (node (lf 129204361715851) (lf 9298239990318203011150) (lf 129204361715851) (lf 129204361715851)) (node (lf 68725718605853) (lf 101159633616904) (lf 68725718605853) (lf 68725718605853)) (lf 3211529)) (node (node (lf 5301723143) (lf 702640713149677584) (lf 5301723143) (lf 5301723143)) (node (lf 16443154611) (lf 1062972117002059788) (lf 16443154611) (lf 16443154611)) (node (lf 7986798663) (lf 8707773006888699510796) (lf 7986798663) (lf 7986798663)) (lf 3473729)) (node (node (lf 1269787) (lf 131948912312344) (lf 1269787) (lf 1269787)) (node (lf 12550840477) (lf 1062972118746890278) (lf 12550840477) (lf 12550840477)) (node (lf 1974511) (lf 9002812838871671652388) (lf 1974511) (lf 1974511)) (lf 3277173)) (node (node (lf 4362346521) (lf 6443155496) (lf 4362346521) (lf 4362346521)) (node (lf 7315628045) (lf 990902975072010314) (lf 7315628045) (lf 7315628045)) (node (lf 2072701) (lf 1098976173398458418) (lf 2072701) (lf 2072701)) (lf 13086933016))) (node (node (node (lf 2617368583) (lf 105564055715904) (lf 2617368583) (lf 2617368583)) (node (lf 11745452199) (lf 105014500835336) (lf 11745452199) (lf 11745452199)) (node (lf 1827035) (lf 7453151215494289850380) (lf 1827035) (lf 1827035)) (lf 3424537)) (node (node (lf 1187981) (lf 864770301345923088) (lf 1187981) (lf 1187981)) (node (lf 101717107859607) (lf 122605479460884) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906726091) (lf 9002758786880050085908) (lf 15906726091) (lf 15906726091)) (lf 3391821)) (node (node (lf 8043618171440365453450) (lf 7084360458003596869660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 122607492448306) (lf 1581247) (lf 1581247)) (node (lf 16846315699) (lf 909817291662245924) (lf 16846315699) (lf 16846315699)) (lf 3539325)) (node (node (lf 1400995) (lf 1080959575597514798) (lf 1400995) (lf 1400995)) (node (lf 16174932113) (lf 1098999263142862940) (lf 16174932113) (lf 16174932113)) (node (lf 17249050861) (lf 9003002001051137835064) (lf 17249050861) (lf 17249050861)) (lf 878307490923020316))) (node (node (node (lf 2885804043) (lf 1135020368882270286) (lf 2885804043) (lf 2885804043)) (node (lf 32439284441139) (lf 120952655151112) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876163) (lf 747674508655378444) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 1220629) (lf 100059182333976) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 90166329393188) (lf 66524816023607) (lf 66524816023607)) (node (lf 1024109) (lf 1062930883168206868) (lf 1024109) (lf 1024109)) (lf 3391835)) (node (node (lf 14832378013) (lf 1080949680529866780) (lf 14832378013) (lf 14832378013)) (node (lf 614467) (lf 12818366532) (lf 614467) (lf 614467)) (node (lf 8121147507) (lf 1062940778772873254) (lf 8121147507) (lf 8121147507)) (lf 138551552344099)) (node (node (lf 30239724216359) (lf 1135006070466150452) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443482323) (lf 909804095508938760) (lf 16443482323) (lf 16443482323)) (node (lf 2105583) (lf 129749620686918) (lf 2105583) (lf 2105583)) (lf 105564055535656)))) (node (node (node (node (lf 1204359) (lf 95668451147822) (lf 1204359) (lf 1204359)) (node (lf 31338833158153) (lf 8855419045659984740416) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410684874907) (lf 828753594659684360) (lf 120410684874907) (lf 120410684874907)) (lf 17248952513)) (node (node (lf 702640716170477700) (lf 702640708586242064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 76972189859852) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852564549) (lf 828739304229896204) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 5838921751) (lf 102261024309272) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 860288695038050342) (lf 1531963) (lf 1531963)) (node (lf 16040943791) (lf 6567806592340562624548) (lf 16040943791) (lf 16040943791)) (lf 3260777)) (node (node (lf 1269911) (lf 1080966172666970152) (lf 1269911) (lf 1269911)) (node (lf 1053955576127045770) (lf 122609103093830) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389615675) (lf 1098971775352242218) (lf 8389615675) (lf 8389615675)) (lf 1135014318145765392))) (node (node (node (lf 2483200005) (lf 864793393975787578) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 131949449314400) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8389369885) (lf 4698177544) (lf 8389369885) (lf 8389369885)) (lf 3375377)) (node (node (lf 11745222795) (lf 810727101253877776) (lf 11745222795) (lf 11745222795)) (node (lf 12416622741) (lf 1004392886789505044) (lf 12416622741) (lf 12416622741)) (node (lf 66527500754985) (lf 9003001976861882023948) (lf 66527500754985) (lf 66527500754985)) (lf 3178821)) (node (node (lf 6107144219) (lf 1135039055815114776) (lf 6107144219) (lf 6107144219)) (node (lf 16980123829) (lf 1004403883382341674) (lf 16980123829) (lf 16980123829)) (node (lf 7852679251) (lf 8117396144929766834212) (lf 7852679251) (lf 7852679251)) (lf 3424633)) (node (node (lf 6510092321) (lf 1135026961187029032) (lf 6510092321) (lf 6510092321)) (node (lf 1495254456089526284) (lf 1062972121162809418) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 114852675792889672658419804) (lf 1098976173398753330) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 131954482479128))) (node (node (node (lf 11208417415) (lf 105564055797824) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 12818350088) (lf 16040452263) (lf 16040452263)) (node (lf 12987084341976450695200) (lf 6125057699778824273932) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3244315)) (node (node (lf 3422724115) (lf 1080943082923098128) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 1099000914557960212) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846250187) (lf 9002776801278559600660) (lf 16846250187) (lf 16846250187)) (lf 3408207)) (node (node (lf 51129505521685) (lf 810733702887145500) (lf 51129505521685) (lf 51129505521685)) (node (lf 1581121) (lf 1062972119552196658) (lf 1581121) (lf 1581121)) (node (lf 66528306159669) (lf 9003001990056021557284) (lf 66528306159669) (lf 66528306159669)) (lf 3441023)) (node (node (lf 2751766533) (lf 6863008549512073887796) (lf 2751766533) (lf 2751766533)) (node (lf 63228026216531) (lf 129757338239080) (lf 63228026216531) (lf 63228026216531)) (node (lf 9445872513900345131228) (lf 111055641034820) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 981891931620196380))) (node (node (node (lf 10403029131) (lf 131954482479190) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 129755190755336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1892547) (lf 765688907030675468) (lf 1892547) (lf 1892547)) (lf 3326245)) (node (node (lf 29139004497941) (lf 6442778648) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953542185) (lf 945860936114782244) (lf 35737953542185) (lf 35737953542185)) (node (lf 138554573168874) (lf 8707773011286746021908) (lf 138554573168874) (lf 138554573168874)) (lf 3178845)) (node (node (lf 8117288054694580748428) (lf 927837185984806952) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1459221259480481796) (lf 111057050353732) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986667575) (lf 6789203553321033809962) (lf 7986667575) (lf 7986667575)) (lf 89619861667856)) (node (node (lf 56628540153895) (lf 8855274924974350483510) (lf 56628540153895) (lf 56628540153895)) (node (lf 134155184259220) (lf 1098955282677071880) (lf 134155184259220) (lf 134155184259220)) (node (lf 2023663) (lf 9003074068540780544074) (lf 2023663) (lf 2023663)) (lf 119859854393384)))) (node (node (node (node (lf 1597579) (lf 95668451344430) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 1080969471739166784) (lf 1400875) (lf 1400875)) (node (lf 9224371956933029609626) (lf 1062940778772611080) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195139)) (node (node (lf 85771370446980) (lf 981863889643962384) (lf 85771370446980) (lf 85771370446980)) (node (lf 11363716797751741530132) (lf 945832893937762316) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15906676901) (lf 945832893065232396) (lf 15906676901) (lf 15906676901)) (lf 3391803)) (node (node (lf 13745439023113) (lf 105559559241752) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845856947) (lf 122606687125542) (lf 16845856947) (lf 16845856947)) (node (lf 1974385) (lf 8117333094534983532580) (lf 1974385) (lf 1974385)) (lf 3375473)) (node (node (lf 1237135) (lf 105558888153128) (lf 1237135) (lf 1237135)) (node (lf 7315480645) (lf 122610311200838) (lf 7315480645) (lf 7315480645)) (node (lf 16980599027) (lf 828760194950823986) (lf 16980599027) (lf 16980599027)) (lf 95668450738200))) (node (node (node (lf 11074117765) (lf 981891933633462330) (lf 11074117765) (lf 11074117765)) (node (lf 7315218445) (lf 122606687084582) (lf 7315218445) (lf 7315218445)) (node (lf 139103053766813) (lf 990902974870536200) (lf 139103053766813) (lf 139103053766813)) (lf 3490065)) (node (node (lf 10035172900632860393480) (lf 79172890591248) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443154597) (lf 81370236354580) (lf 16443154597) (lf 16443154597)) (node (lf 13282196222757368004648) (lf 6272631656766815633428) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342661)) (node (node (lf 85232590957988797898440714) (lf 864776894657396764) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138551351525556) (lf 105014769532970) (lf 138551351525556) (lf 138551351525556)) (node (lf 7718199347) (lf 909817289648930852) (lf 7718199347) (lf 7718199347)) (lf 3187075)) (node (node (lf 105563922071696) (lf 131949449314344) (lf 105563922071696) (lf 105563922071696)) (node (lf 12322920488879339946054) (lf 115455701016658) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 14020088513050675347548) (lf 101162049634360) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 107212853018652))) (node (node (node (lf 22541129293829) (lf 107215269593152) (lf 22541129293829) (lf 22541129293829)) (node (lf 16174669969) (lf 6375915528) (lf 16174669969) (lf 16174669969)) (node (lf 942181) (lf 738667309400621068) (lf 942181) (lf 942181)) (lf 3490077)) (node (node (lf 10403094675) (lf 810733698323546136) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 860285396368900132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1941613) (lf 8707664924895688933396) (lf 1941613) (lf 1941613)) (lf 3195219)) (node (node (lf 10478164982626875818004) (lf 8855301932278463594524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 122607895101496) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528306044981) (lf 6789167522324991524902) (lf 66528306044981) (lf 66528306044981)) (lf 13086515224)) (node (node (lf 88255274414891845003001860) (lf 7600923348458071916596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12470512451469747699730) (lf 1099008059235991647) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1056863) (lf 1062960569982206020) (lf 1056863) (lf 1056863)) (lf 107212853674012))) (node (node (node (lf 13624270987) (lf 119859854442586) (lf 13624270987) (lf 13624270987)) (node (lf 6863008549520194945170) (lf 134155384815624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1925283) (lf 765688909446594572) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 10182836931263069331474) (lf 864786790262095896) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279119913) (lf 1004423674189283364) (lf 66524279119913) (lf 66524279119913)) (node (lf 7584211051) (lf 1062930883168501780) (lf 7584211051) (lf 7584211051)) (lf 3440993)) (node (node (lf 778273) (lf 837768490630152232) (lf 778273) (lf 778273)) (node (lf 12027664488512300269574) (lf 120952655151172) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528440393833) (lf 828755794488393770) (lf 66528440393833) (lf 66528440393833)) (lf 837759150552727568)) (node (node (lf 127005875364007) (lf 1080963973644025910) (lf 127005875364007) (lf 127005875364007)) (node (lf 1794139) (lf 1098959680723648520) (lf 1794139) (lf 1794139)) (lf 8658067577) (lf 13087211560))))))
set_option maxRecDepth 524288 in
private def p20816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fa329c7050ca5002635380088cef1a9c33b46358d4e18d2348c6a70d21189e37c86268e3b1c9c39246d98e4e1b62343c7270d0d1a0639386808d2b1ce434a46e78e721b9a38dc7470e891bbe3a386ee8d9f1d1c367469f8e8e1a7a349c7470d2519fe3a3867e8e171d4c38546298ea618a2376c7530dd91b963a986e48dab1d4c36a469d8ea61a72388c71d0e5d04fe399813e8d971ccc365450d8e821432336c73f0cd9186e39f861a8dbb1cfc36e45eb8eaa17aa387c7590bd51c363ab85ea8e171d442f5450d8e361432233c70d08cd1c2638584668cdb1c24233466b8e22119a334c70f08cd0636335818c8ccf19a40c646638cda063232bc667031918a6331818c827f195c09f40098c520022313c6270011188e31180088c3f187c004461b8c36002218cc3490631102e224840a87f7112c1fd43f988960fe21fec44b07f90efe22683be878711341e143e186e20f8222bc44708ad114e223845288ab111c22a4ea1889e3a8274dc1b71d3538a62278e2883c7072c0f14ebb836a11626fec6111bf939ae1b98e6a9cdb0dcc7364e718aa239c272fc3731cbd38fe0e88e3e9ccb0dcc7324e11887e384212cc35504b107960e581e4879311441e44231839e08c211ac1cf046908ce0e782328833113c20c439b86e60e6a1cac37307290e4e1b9839285bb0d4c16e42e186a60b82171c35305c50c9e1a88326840f07341034203839a080a104c1cd041108de0e7823684ff074413f428383a20a0a1f3c37507cd08060e6820085b70d4c16d42df86a60b7a143c1d1050d0a060e88280850b07441424239839e08e21cbc373072d0e661b983988843113c210441d889e107220dc44f0835107e227841e9c0b0dcc7024eb9893e396a650c1cf19410b0625082c09d6f049c75ac6ff0c9f1ce432740bf834e022c05f818302b53ace6368d6b047e357a332c66503193ac601c83769d5f040c756ce8106ed3aae34d86e98e0a1ba234bc7390d2d07a61008203001611a40f44ea98ac23a9e1bb86bd0e613a9606b89909d47191c3984ea1829638a274fc0b9016e00921bbc36b06ed3a76009846f1c35006623b801904093a6e223861108ad3a662348e1a9d2f06a474ac13502bd3a4e0d5870702be198635a8660931b06dc4fd445b888e116a287c5110a1e1212487c6ff0e6f1ce439b48ef921e263447982ef11dd263618382f51319243e18482f3060a243a748c24f046532c61cf83ad19613a3e2f685f10bad26461b5803902023a041bb49139322244a72ec7ff0f7201843c949fb888e184422b8e5d1c1119f601e867c932327ec18182ed132127ee4d282f113f5244e48988fb05d6248a258c4b3096217f213ac1c904e939663098e589957127c70d46c18e3218ce37c86328d071b043414ca189b6021411b4519891a12fa28bc5190a2e121264ecc9d195632841cf8cb499573274655839d19493a36246837699570e8c64eccaf19560ea464e4e8b8082043a744c3510a86151c1934de5874a0e846f241eb839607aa35ec6f90d793a1e250856a8c8f1be432341e3807e078a742c3090ac107ae01f81ea9d0712742e9856a9d031afc324c6a70c9139fe23984750b5939f6235846d0b5939ee2fa85f30be207fc171819f04b139e6300859509ce10ac2de85290e8a1d1c390435f8c060d1c0db835e9cef141427485289ceb18141ae4459888e183422c42c183960b0473a468b8e7e1a2a73ac04103d139ce7398499092a37aa739cd450922351a738c0eb07cd0b261a582c89cdf18bc35c4dfd868e37f2736c07b072939ae0a38143072939a63a986829ccf111c22c815d0cb31bf42cfc7470cb102862d0859f0909027604e800d014108160e682049ccb01ec1cb4e638306030a730c1370819397e03d83989cbb1ac4381c7050e05396e01f8e1a9cb3143c2fe4e57852a035c0814e55891e077a729c0631ca319c4317c7410c5d393e067809a9c9b1adc1bb4e4b82ea027a724c6130bad391e30e86b69c8b14c4721c5d509ed3906238846b04691896312872f0ac538fe2a785ab050938f606c81029c7706ac0c684570cc61d4c37d4e3986e214dc06c83e09c6f040c71ac6730c8b1c743224e33822a15cc095858d1c5f194c382873a9c53168c20e467d80f2025a0f3c37309b602141cb40df80f2093c11a40dd81be03740d1405f817a017c714867d004e00bc0e5802b1c5e079c6774e2b897e19e671586789c5300bc016802918ba072c0178029004e32940f3c49f03cd017e02f805d014e38a2718c4510a360f2233ec02f005a00ac7178cc48c5718ac33e46c78df21b1a717c02702e20282360c7530e3d187630e86c09c5b1b04715c73f0e2538a647a84eb079623e2368c7270da1389e1b083148dc718943714e2589560e0238ac4bf0c43188438a468d8c4a1a32361c6210d85388e0148c5c9c43127c6f34e1f8396078a70ec6070b11386e0e581e69c331cfc33c4e17839607aa70ac0c70c7b1c0427dc7270c7913de27d846b09ed384e08d8119004938462d181470839383e2778e0d811e0eda705c69d0ea61d0a704c34706bd02fe04580be9c0f381c6de83a11b8d381e1d283ab1b7538160a181470731380e7018dc9075a36ea701c3a707423702700c2f905f61ee26ffcdff1c0200a40168c469c0337fc5fc803317c137fe0158031006e2f8a6fec1b706b9) (ReplayFast.packedGroup 6 0x1a2c323872d020215841838f829f0b0d441a9828104fe11b40078e169f033e0414a8b129e8b2cc41a88353069e3d147c48f8516253e3e598849716353e367c78f8d15b13e3e24381e49f1b126c58d4f8b86a20d4c06980d704fe2c4a135c0bd0a3e09aa160c353069e0c3416042eb9d560ff2160c2c1069e2c5c7c582eb05e2241a7c5c8ed05da26027c4cb3106a60d3c59588c9061e161458b4f879f022c4c1a9834f1f0d0b067c08b1306a60d3c1608ad91f0f0a2c7c142c19f022c4c1a9834f05822cc47c2c28f1f050b067c08b1306a60d3c1608ab9051a3e0e1878b169f030d441a9828104fe3d142368547001e2ae470b8b31053a2b627bfc5050a51153e1a485970e15152e2a7854a9efb165c2de4f7b811a069c0b045178aca159c28b4f1381623c4a7bcc6e308cd3c7e78f874c9caf109c2ca87558c0606ac72b87549e8f06d40538f4708b539460328e5103bd3dde0d88f75824e193c37f845a9e8705342d5841c8267180c7a14089811204cc0b04f738af60b8a794c1b51e513dc60da845a9edf15dc08b82ca9edb10d40b04f6b822a15cc1fd4f6989360dda7b3c1ab026e10a47654f5985ea3d627b2c2f5022615d41654f6389d613bc51c4f61897637427afc5951cc13d760d8812a9eb715cc2c44f5982263d426f9cc9d0e7e376c1d68df281cb03a407281a292d310c4219842512d13d5e27589369eab10c421988e89ea702444724f518c123ad60d88eb49e4b06bc30282f906b93c06302859508563c024abc22112ad0ac61588f109dab06dc76a4e15834e18040468f248c7f069c31f865f1c2918f631e80c29e4f18340da8f268ccf199c06140c5836a3b8c0624e4d888e0454726845a83f7012c0fd4f4f89b208da7a6c1ab0ea93d2e2ca85bc9e9310c421b896c9c7f0a1471f855108393d1e1e086d98db21c027a2c0e104fd3d0e22b8e579cae16ea7a0c3e707ed3cfe0d68f269cc3180c730441b86ea0dcc20d4f3d802e043a762cec502b53cee3308160938f04d42cb89c702c11d0627487409e73188435c4f379cae115a79ac64f0d5a0d72799c4a103c9390670f81e5001a3902798c6e70dfd3cbe31e8f0a8ddf1bbc37e4f2d8d4e1032795ce0902c2197c3584f29814e030a77ccef906ed3c9e28180a70c813c962738f0c9e471b9437d845a9e4314a43948f1f8e06114a0a0c1410286009278ec11302553c6e0d182d504b1199e27d86668daf1bbc36b4f198c0a27b278bc6d507813c561c38f138a160f022a5c54b0bf9092e285824a9e23010470b4f0f8c4219c2786c0a50a0a1902785c0a501853c262fb82589e0f04d42cb83189e0b13441194f038c0a3c0670485bd1dff1c6c35549ed8366023c4f64efd84420c62761cec30a513ad622d8eb50255279630789e49df7077c77cc6770d7d3b8e31e845a9dc339a431b459d8b3a0e1c20642e19c260b824fdc1a9086a27ea760c5ab084127d60d5808b1d763b04380818309f6030a4f8c03d013127b67048ee30185279676889dd8e5614a24e3c5bd0cc319843a74957827a167418c48c993ea27b446483391dc123264fa89ed13e2255c0d5843313f62794196826104ba277446489c7012204d40528ef782c239d40614eef8aca175a4fac9ed13ea3bbc4f28ef1836e10c44fd4eef93da27d477788c9036a3bc44ab832b13ba3bd62cb8ef38c0610c42778e609de327b4712c1b50c0610d422b86fd0e02167c27d8e249ddf09844f84eed893e0792775c147083d3ba628183c09da716542064ec183563b4a3a0c6011dd23aea295c5970e821414110871f1cd21a74760824a8a4f14ac2ee85269db706ac22b4ed183523b9a4f8c9f113da183477589f51da2255c19c89e5036e3b6a768c1ab0866115c4fd86fd13ca167c7684eeb8c1a139c21884531dd31bf4380871b0e3a3b92773c60f1c113b962de85e30a513b8e31f86b09dc3279476fc1b71dbb184476dce091db31ac476bc70308b53b563088e089da73aec32c81609da30cb44ee80911d9f04d40b04ecd80f6027a765c1611d93196422b4ec78c1a140c22b87010e3a13ac294472b8d661caa762c59f0c993b0e75e845a9d83060c18c4ebf88ae3af638187289d2313bc1224e8d8a16093273bc6490cd539d627d865c9ccf1b8c35d4e638b2a102a730c4571cb316f472bc71b0df939561ae86b10e06115a726c6290df538ee31386689c4b022c70ace6302c1379670a8eba922706343874641818614a4320872a91df125c75447598b2a1c123abc0a701891d56301843508ad1d4e352870681d703ac2a882848ea3125c7264747888e38ea3a2c1ab1ccd1d063008e768e7f0e9c6f24739805e3a32399c5a11cb11cbe0e68e908e4f23bc4894725868e39d2382c4491cc11be61b68e248de7070c72a46b58072395a06fc1cf01bd092e1a6824a87230dbc1c8437d86da0df21c1c36d07050b2e1a582ca83f707140fd41f9838a07e2126c34d04990b1e1a582c683bf070c0ef4279839209e213bc1c904ed0d761a3835c86b70d1c1ad4359868e0d621efc37107bd0dfe1b6837e87030db41c043db86e20f6a1eec37107b910262248408881b112420643c1889a0f02203c449080d198e35a86628d671ad435946a58d6a1a9232ac6b50ca9190635a8640831b1c140c6465f8e0a197a369c7050da51b6e38286da8d4f1c14379463f8e0a)) (q (ReplayFast.packedGroup 6 0x127c15a81e48a6b08745224195971212345b78b550d6e1afc35c8b3f0d161b7432486770c422a944eb83f3150614d4547819505120ad45ca41959506065455a8eed150a0a740ef4195832a067422784510ba63a0c1f8847b0a8a151c552817715422a2c06d8401153a0e6c0428e89068514d62c28ab517463a0c29a85450a8e2a8454580d9051a09d417a810097470a2415f8b9583be2a125c7c6b90c421afc31a86b70c3a12ac580804d097a3cfc0314b89807600e45428a831707127c15e8f1096df2d5459f8aa507e60ddc01c8a8296ab113c2288b49899e0e4a4ebc9d715312cfe1ce83ab15392ce630185c08a7b14f42cb8276966b14c427b4b318476309a596cb2d05260a545fc4b2d97f60a746024b2b847e300a593c5a308312c6e1988236962f134427a4b138a6213d2587c4cf072d2c262398204960b136c1cc4b01895601341c04afd859a081a57bc4ad03f52bce25584be806700cc0168bec95db2af42c441f7893214e40ef82750d1619ba0fac1c503ea07dc71d4ae783523caa571c0cf01392b7e2e98ad881b7036c29f83e095bb272c3874ad9893a133c27c4abd8d661cf2348c2770d2219aa55cc1af06b92ac630585890e7a1acc1ae404f838a01bc02780088c5718ac35f4aa7801e006c7274a918246264253bc00f0036026a536c015013529760a8809c8133006c04c4a57801e006c067809894a3018c36084bc858312ac25e4201805e0ddc7378062808b0b04100804494970fa420f46f38d8e19a22fac6b706ed146631286c488eb087401786bf0d7218d4310806505ea1462100c35306aa0804005835306aa3a641014045808a11d4247848d15cd11d65c1849b16010116160804506aa0d3c298826487df11a423984f4861f04547ad82819c5e049a135c51f097908e601d83ef03bd08260268064834300dc09182171ca101160d08045051208241a9834f04722b7c147830f15c508e6144820906a60d541498280808b0d541a7804516de2e0c57384ab14ae013410d802d03be19d4338863304d501160d084750de617d40228b05047229da1f7c6710c42275a11cc03b04362c3c1bb40458bea12ac29c81c906d60d441a98355008a292c026820104060054239823915ba131c1cf866915e61b1c1f78396808b14e41a8835306aa299c10d82010406011400a8473098e08e452844e189c219b223aca5d06a20d4c1aa84750401299e01d8ef903bd06861a8835306aa068452e8a6708eb005c14384750405299e1a983550401298e026812300c929761a9835515be0a065aa8201050211cc1a88355002a08e411e8b3485030d4c1aa820284130d441a98355050209fc23a8017041106860d085f596022f4c7428241154d0fbe1dd8380834306841f78a5714ee17d45318ab914ba131c5284a5d8bea298c022853f06a60d541008203002a11cc5338399081e0ea453640458bea0dac54881c90e121b0c1a983550402080c022801508e62974531839707761be22fac3850be92a462558a5c8beb17d41a885fb06a60d54548847309ba082400a823095230d441aa823d046629421f7ca4b034307241a8835306aa068410d820104062b9c5768b09160a011400a8473094a0dac11c8add098e0e7c579839707761be436183ef0e11068655881a116de1bce5768ba30de60e7c5ca46f3957208f459f41a183422b9c582839f15e612ac1b681c915722b7426386f30cd20fbe29f8af707520fbc57e46f3805e0cf635e8376834312ac02685fb034200b456c8b89067a08f433a8671167218cc3108ab900c612f41e480bd0a3e0f4a19ec351069e1bcc1448291157a0cf4120817115212c3e01684ab009a0d541a786bf0d7218d4135c62100c609ac25e4ad9805a12ac026836d0e721adc35f86b90c3a18d431086f900ca018c25e84bf035a029c047860709d6140c3204ab986a20d5426d808504712ac61a88355171e2c245ee823d16920eb41cf8ab1177201ec7c24a879e1e12f2527c4c70cd9281676b869a93971134058818c922b189c33a437d806e0a5c0918e3485df133c72f42c196360b0459383a907562cb45438355069e14c4067826885db12ac1be42c185822b641a8834f05da2c3c11e823b165a2a1c2ea817506810bb61608ad9140a0bbc7a242c185820bb415e8ab885db272c01f82ed11ff128470d42ed91fe2cac598848b16623a8c58b82c105122c6c01c82ed05562c4a47fc9cb140a2c3c7518b1706a20d541a78a4f0246245411088fe940b0d441aa8f8293973a8c58b82c106a20d541a782bf16623e245958585140a272c1108b0f1f1b08cc1188f8b88d6003470d4f89950e0b0415e8ab900620afc59882ab16263a8c58b828905da0b0415f8f8e9d470ad41604e8586aa0d3c067826285df0d441aa8f0485db14e406b82ed04ea1a3c34586470e5a0404183856085db0bbc1768ea285e314e406b82f104ea1a3c34586470e5a3a1408042f185e20bcc751c1011d4615827c3c49f03d53e1626d82389d573aac7b74f8380f208c271ac1011c6a1bca7c0c4ab1ed301341c149d9820238d40ef49d7895614624e2c03b1ed119ce38886728583276456c8f8706a60d5416089c506a2275c4ec8ad904422c3c119823109a201e47a2cb2d04822a1a4eccf331f0a2c4c58d8f8d05820d4c1a78b311e8a2ae47c580391f02276429c82750d1e) (q (ReplayFast.packedGroup 6 0x2ca459982950a72013a0abc44f01b2035c59285351629054e01c803b17ae2b6a08bcb6714e2034e0158a6280cf019c2468b7280cf2dcc1b58a610e721aec38886bf0d6e07dc5788bd701a600ac0e5804916420e6c5d58067173e0fa45cd8537022e2d3c0a9899105120a6c5af82cd0a8a07a45d38a4f049e2d020a9cb2114c207dc5788bd702462d7c152830c822f0dac39c86b70dba1a2c14a8a911322047c1754067975619243458b7306d6034c0778a41088a113c21183f706ea0f547388067169e072414a804f8d6a3aa44c8856304ea054c0ab804f086a045a1cdcb2116e60dac53087390d7e192435b81f715e22f5c015804909420fac5cd83f1173e0fe40918b5f0576385c006839b06220b345a7439b8dba113c22881c90a7e036c3368b9709820e6a1fcc0d3132203f4144815903d62a621bec4c1098a38cc59141f783ee0ac454c8a83158e2e9c11e81711682033c33e41f781a62984016821b091e11740ef866f0cea1a2c36e86bd06fa276408f8465169e0bac5cd846307f207dc1f58baa88c71fd423143f99d560fe2175c53f04ea0f7c7b7857705d511965308b6f17360dc4231c73916e5034e06c80d701a62e6c2a88b4e88bb0a2414b829116be18b45a740d3889e034c06c83e71735100e2e984f2858f05c44f84067889e14dc29c8b9b1ce22d3a024c4ab14c20b1c14484ab00922eac03382b117ae2a0c54c8b3f007a0a4c72a8b4e80cf12ac25680491756160c1638289094a0a7414a8b3f169e019c0058e1e80cf2bf45904049895629d40178a4109521174230846308ca11141fa8aab07e20fac1bb86a517361adc06c86dd07be0f842008403156a2fe40248121023e0ff43758663008e186c0378b40809312ac1f58b9b07e21a9423083f51556036453a802f08ba0ddc35b86dd07c2100c1ef86bf0c6a192452084a9088a03f42148049096e24c2024c06700ca069c02480470cae0ff22c1c4ab16be160c5d58ad309562d7c2c18bab14ea00bc22e846102460fc41f583770d4a2e6c35b86bf01b21b7432483e1085a03f22c1c2c705320a6c74242c7858e29d2165c21b03bd0b1e74c803908ba394425584ad058e2eac1bb86b70d160b942548461094a2c842c18a6105962d3c2a382a90506005c10342cb80720ddc35b86dd0d16035c4c88275023e0b2c34d83eb0dd22e6c1fe83de8b070b141668b4f01ae09d2163ce9900723a2459f84ab095a394425484a708ba11847548583096e2c8401c83770d761c442b18ea905ca29042228ea30e1a1a5c7538b4f058e0a94166897c9d4f00e41bb86b70d16035c13a8f6513213a8e2278595056a2612744c45d08c23a2274cc4ab08ba11845eb8a83167e0fd401d8bab1d133aa41bb84b71df519ce33981de9d0b2f5c59f4e5189562d7c7448b6f14c239445cd80d91d0939467288a829d13394455584ab16be2d3c06b8a611d0b11745488a749ca30fd40778a27167e12ac5af845d08c22eac2c28a7500763aa2316cb21061b0b341b0830c854f3864316419595060ac40ca82a701c200f47284e6f8ac600ec7534e5581c239460b8810e9c6b01e411a4ad387ea2a0a364c6350d912b1e1588bdb03292a0e1588a83158e2b4c5edc4510a623792563c2b115062f6c5634e33889e114403d839a958f15845634de5819e0f4a5ebca2717ae113c2288e6d158e3ae45698bdb873e2b02513c3f3144d2f5e51382b107e62a0a5e9c1b51bc9293e0e38489149d289e5d98a2697930be45a3cf35024d289e51382b1089e11445418ad3159a39b41d18ac691ff00fc47f4a2785622e0c75c8a82832b065454a42b1944e2d541588b47144d2f160b98442968f2fe411f83ad16790ac629e82b1091a2e32158c53d144e2b4c5e48b0707da2f145fc8b4717a6113c2288393098211ac5c680350bea0dc40e3866d0a7e0ac45ab4bd389562e9a5e4ca2717922fe4120823b168d2f265aa8a26978305445e94bb9895a012c10a81f89767010415e8e1e958b17542214a27944e0fcc5624b8789a208da59fc4ab15e12c0e0db86111ca92b165628ac6959f0d841364ac587422b02555c4ab1589289e51383ab15552ad62558b9695570e945bc4a7589562dca518c0e10509289e5d886f587422e02378c0411c3d1a962558b9e81b7100406d4561889e1144736453d8a7a0fc45e48b3f170d14f65c38ab517660e84555839d17922ee45eb8bdb092e113c53a802f0a7a2b3c58183e9178214dc06c85610ac616bc22181511d5d15865c38a7517b600bc24b8ea68a7b2e1c55a8bb3073a38ca205c90f0b19013e29c8649092e0dac14a86b501ae158c2b081a5026e14f413b8275085e102c08986f10dea1a5c35286631eca013c7834117888a113c2288a31144e045c7b58b950caf1b9c32b4e3387e62f22613c1150362180c75b8456980b0c247194bfb8096186a312c6250d752c0e144829d16052cfe59f839d17652fe62278451010a136c1cd4bdd8a8e0a125e9c5af08852ee655a839f17652e8e2ee8456972b02ac057861a971f14c42794b8987ee2dbe2278534968b0ae42eb4b039f0e2c0a59fc44f08a239b40f38b5515562d1411f8bd6849702c41254ab5889e11447368b5515560eb45eb4a8b9dfe16ea4ebc6bf0c6a2e3c10447178e221c5a0cac195155514d61ba8e70832b065429a8a8f0a8a2a1410d8a448a8b) (ReplayFast.packedGroup 6 0x47258cc57505ea163258ac0e703452c46717812a960f380c64c8c91073e324a57ec12b1c5e162257bcdf519720e846f3417b81ce0c720b2c1371e763d2a0b1c1d3165a2ffc1488c2c825b058c0bc8164825304b40bd812895e306040af4adb886a3d3432c816495a724841808a1e958f0c244904ab580a612a2555cd4b198e0a546944a719a8a319c1d08d5092fb06c43184735829a0c9a33cc97d1aa235141ce8d548c47015c538413f895a2ee433c84bc80e32cb460940598aba17fc053844d035a162439d87350ca61b6c0c6854f0e16049c09583c101aa01c42ca80f701f2016409f8622954305340a38342863b0c741424a998bfe15742c449138aea044c4894a918c1206c422d4a89852a341a04cc03d013129d62ca870a94e30b3c1034a63809a0802530cb950e5927660d789d894ab049c0c0815a94a706dc4ec4a4181c20a0a51fc1750139289e220809c93b3184476c8dfc939715746ea409982e2026408740e581ca0f9a205c40b08b526462ba858c92fb25f46a083a31a7d25f61cf83a91a991fd6487845a8f5f148c2c687370e451eb638087518e3a148a39cc7391a7e0e9c62e4739875a0e7c63046e980f2026a36ccdeb1bee0e8465e42a7805e012c5dc82a700c51a9627789c0878b0f14732469b8a72035c13b46918c562ee207ec0d701f919f61b587508553181415442f185360bc232bc1b11c9918c62138f5e83430a5c0d0462d83563db20cec0e7033911160d58444871306d41c442a588520a92165c48f059507de01b81f688071274201459d891a3ac22c1c34d139515de0588f148aa304f42ce453f842a2bda019c03b006514d61b58738898b03bc51344c1889e3842164c575059112fe22b86d9078512de0a3841c8323065c0c88176895312b40fc44a189420a4c1488cf28943337414e8db0833b06740cd84658a960a12231c451016a068a22ec1af024d1116214845687f31eb43d78484873709bc14f4389814a18f475d437d89d21804294430d8106104c1cc42bb8bde17cc2eb42a9885616547a58f010e9a05e479642a5826e054a13ac1ab02bd054e0d58160822f18247ad410186da18743368389160103f629c8274809f18240d88f231ed500c65698031009e2e3424e80fd15d6123c1f58b7d022e03640808a950ba6054c0ab828905222d342a3856a82af00dc71b81de820300c40278bdb1719013e01880fd15d6123c1f58b7d009e019c1b6804915a603640e18241047a2a5459e8079049e037c11884c1062e0c6c5a6853f05221a4207ecbd70942045c01883eb00ce2df406c8a5b00560aa45ae812314c618c432280fd02020a240f58a9502a705641f88b80822f00c408b84a114b608741528b5c822f00c4575821b14b500c6569811700620aec0ab8153091a012401c80d906ee1afc35c86490cee18840fb84bf061a0df208bc03105760b940ab815300ce12340248bd7007203641bb86bf0d72192431a862114c612fc52283f1022e05641bec0fd0602040a018c2ef057608640ab8153091a2a14158803101b20ddc35f8649061a03f417e8102861b0fc418642bb85760ae418a836105750c36542815915fd0aee15d8ae505df128415f81e48577054c54782bb04822daa15dc49d0ba62e3c268823b166d082624e84d10805055e0a98067091a0fac2a9804915420ac401883770d6e1afc35c861d0c6a18840ab8b63057612fc25e860714d6013410483831ed63d6c175c6e50e690aee1f582a915f6086c53542a989420a9615d81e482af0ac40188067091a0ddc35f863502ae087453541578062298c5354153891a0fac0a98ad300720ddc35f867702ae23fc57d821903ef0a5c0ef415782a62b4c01c848d06ee1afc33b804f07d62d8c53588ff15f60b2c1448291061a2d420a9cad303ee23fc0a9848d009e00e41bb86b70dba0a941548b07043608640ab8b6a855323fc15482eb07e22bfa175c44f05de0e7457a42a982a623fc0fb82a5007212341bb86b70dba086410d804f02ae2952152c039091a0ddc35c8621009212f428f8239091a00e41bb86bf0cee013c58381df052e0a445b5830d16ad08e624e8e830ba611ec27941f795a60a2447f8153091a00e41bb86bf0cee2f6c58382cb14f507a63048f6682a7054c0cac2b91c4d055e1f88a710ac2299406d8a53059a0aa4188415382a6055c10c821d11fe29320abc8ff15ca086c52a415391fe019c246804f07ea2a0c01c83770d7e18d433b815315ca298c526415383be0a5c148823d16962cdc18d8079049e08c2027c04f15060ac45448bd715b60fb4592848f0386019c1b6804903ee2ccc29b8157163e054c1bb86b707e61b743368b2909820df47198b2f1646065406d8b1482af07dc599804f15060ac45448bd715b6055c24781e900cd07de0278ad283d32c6410c858504722c7a0abc03d05120fd459982931caa2c52027cb1f02a612341bb86bb0e221afc324804f164a055c59483f1166607a459781f7053a0a6c56d8545163107de29b844f1c7a2f042b141e9809e2c9458f8153091a0ddc35b815716520fc4599853703d20e7c59141e980ce0db40248bf916aa2c445278b2e82af2c7c2278451073a2c8c5fc8b551cda2c44597823f1511013e58f806706da12340a983770d761c4435f86490d6e1a2c22783751ce22c540e483d502ae28fc22283e907d6)))) (q (q (ReplayFast.packedGroup 6 0x17bc595823f184a084c60a4b2b97e6084c5f245ef843a08446b1823f18e10566595833718663b640ac85ef1c16108c0ef80cf1836342c5f5823f1841342e685823f1abe08546c14d0b98da085464b45ef83be2cac19b81591db217ba637c4eb180117be10585f30bde3aa460d41df82b22cac19b82650676091c76c80bd186e077c60fcc6f188a084c60f4c6f843a08446ba4c37986a35ac6e082a71ba130ce1298264982334ec64c823b1b09301e1208c10968b268c58189b896570ad46038159168a108c76b8253019e0a2405e8c371db230cc6378b2b17c531be1208c2298673b246198c3b847e343a61bc25b183713ac7774c079dae094c1238159019e0a2405e8ed91662301c24a8d6e980f356468a82a71a892f9e6038be6982308347624c07847e0904601420f841e35d46ac820d1889083e6038c11041e307a603c21b180d306624f84f48e571cac77343598e560d620efc4fd180206a40ef4c01937e268c18388f890bf217c5cd4bf1835606c446e472b8e563a220acc3cd1736217c12d849f09be3b640ac820b17e1077e0ef8e93128d2fc627e833b1ac206a40ef8eef086626e20efce9313ca26820acc2b7079a05645cd849f019e217c1298ed9048e121c14485d503be2ad46888c00956b306c606820f1885077e6ff8bf1156a077c600cc0907562f8a55ac66f0cea386435e83771876306455a8c3697e32fc46064159879a2e6c067885f04a63b6405e833b1736127c24384fd09be0a242ea8159180231bc6ad8c330756350a637c2150436315c1d58d0a98033434761821b1ae505666b08c6f180208046a08cc502b231726b0c8dd128e38dc4a44d5b98ca08346384d4f80a638ea688cc2304763c02611cbe5041e2fca5f8cbf10476308a687cc65042a315a686cd53042a3442637ce531d8631bc026823b1ac130ce76481d91d86086c11d8c70983b125c6ad4c179a9e08546874c079a2a08546ac4c0180960134686420b9a26082c6078c010426301a105cc170432082c60e4c17982e30ca689cd69043a084410b8d129ad335a468482151a7135a610d820d1ad13be6249848d1ab1125624784950936379a60bc20f182d35be7618d751ade3be2153c215054d3c466b5823d1abd3b0e1068ec29e1f350c685821518113c06612820f18293bfe29b85629df710cc36bc1ab0dad3be610d8e529ddf26e44c689a29db3095c76bc33704c93b26764821504363412764cd21041a358a5f3cbe7047a2f8a762c23d18d5365611d8d9496632fd45988c109d87012c729c02d1ca6077a637c04d009631ba6b7c04d009635ba75ec03911dd3ade2498e729d5f308411e8c069c0335fc11e8d30835306a47004e0b8be617bc7054b458be617bc5a245fb835617ea573c13515cd3aae3068eaa9c6f18340d88ec29c03380471b409f8022007404f4ea988463aa2755c4eb1d853aa62b485d69d4708841254275826e10a413a4e999d7a149a749c60d1d853a2630785289bbf107c1f341a99c0206bc0d488e282bf057c2de47539e9a1d4c78347f58c121fd408b4c9d8876175a39fcc9d1be61cfc1d783ab1bbd2e3e36d8b8e80b30c042b9811500b13a1609b86569d0703bc0934df789ce3df234ccdf71e0d17e630585f88d0f1a1c34c4e71814e284a72acabd1eb539460db845a881718242b9840a897f180c25f4a55834a03dc52a4b158be617bc77745fb826a1b5a2fcc5ff14390c762fd85f90bee0b8c0d18b1506392d9e21a8b66962b17ec2fc80e316292eae6e88c97075a36fa48ec43b1239292e07b8baa8843292c2104e4d874233ba719c6090c162862700c1b7035606c44704ad395a6278a42fc4691c651ea63d48e0111920c1c3d147a9904e217c18087a89c6f247c0d2895c8bb704542ed4adb83562b6a719c46b0a39159e2b382ba9c5f134c1cb45478a8e3a1a03bc07700ea068a26ac4d50469384604081a29c170afc2eb4e03839e07444288735106d37de7058f7c9a9710a409b87469a530dd47a188848c5b10d4764862c850315cc08a82810b190f8e21e83e29a0f108c1fb4af181ee06941ae86ad0d62193c32f8af099e70be4464437986f238ea66ec3071e4a15745764cc781de0572609c03d021d2ee60e681d105b92eae0d284570dfe1bf4327859f15e32bc40934ba7825e10825cdc4cb09e92d1e009801f013d0f8e1f184b68bb706bc07b8b468b1f00bc364437b83622d3c37f86e70c9e15cc08a83fd1ea2049c1bd802b00c5162e2c785db0b152e5e2b9858c967b180c21884528daf2cf422a466181223d9a2a8c5510dae15da0afc66102bd2e3e1c28f1296e70c1c3924b679e6e3df259bc7370e362cda59cc55d1671276618389d8964302445904b378aba2cda5afc0d902ad2ce62ff843103622ce25abc71b1e9504b604880f7086604b221fc43f1dd52d461408588969f182422d4b399e6e2ce25a5ce9308ad2d060d881ad11752cfe30489be967b19640a946c9809a3e040b1c6c900c501c60b18070966f16e42f08588966703dc0934b2f865a0cdc1424b11886a2c0a4c8c11305ea2c444c84b2d81de0fda3d7c6070f5d18be048843316510b2608982c88c3f018c317861e965306ac7674a058c122812591c0f716452c962b983fc940b06c45024aab8c1a116a250c4a115552c8e0d28ec5024d28165028f64964303dc0964b1f81ba) (ReplayFast.packedGroup 6 0x214c27583871ae235441068c4098f73a7442e846f08fa218c27984e918f5322621e870498f7083c3f84c3380c21efa0b2c8331056180427481649853343c10d8d5a854b39d41524b37966e22343068892966f181c30488888c470d5412a862303451b3659b86cc983b22442148884980b181c25d8c0497f3355c695828f1a6d2f466448cb6979b0dcc1ba8b269747140c7494b3794e22c6e12e83d2904f209c217843510fd209e3ed84270fad1b3636688588da3023476746cd8d9a214c59b86d10c0610ec43146d18f0a29c44268b37084606d43688b4f08ad1b4604787848d9b2cdc2118785036a29c442680a7070e209c26f8e0d0d9a1b4436a870117460f02413ca71109a0e1c3c2801f08fa004c1b9809b0fe23a74047859b195e075411e84ef104e31ec58d8862966f2cdc5dec01f0026026c1b985310e7d2ec60b883f6969f1c0427d8f28969704341fb4b3794e20f4a584c4fb0e023652538c51b14e12b3641c85951c76214a538c37301760f22533c77d00c21fa239cc3731be51c2611086e28e0b051c20d46e39e523b8412546c7817638c2362cbdd01d6039c714466989ce1eb22cdc73914e1166609a8433012239522a6c1ab09cb10a45a544db884a2612265c4350356398220ac41507ed0dc62a68370892b132c26685fc8813044c17a8f5c877f0c044c043b3892a34346a284891a850de64df8301131109de29c8276815f126c53340ab870e04dc38280910812178c2cc859b076605741db83d907820efc2498039015602bc1bc43c789d610cc3d643bb836a2d3a07fcead01fd0dc65668d46838f375459b8c9a80d70eb461483ad075e36ac03583e91b5101ae1d6806b1b5e0ebc1f88daa80d70eb46d28537075a36b41dd804d09560dc40148489074e0eb46d383ff160a35e40e3806b098e1c2433486c30c4e0f647c043bb875a36b425583a71b4e0eec29b837109121b1436386e307c2001c272866887772c041dd81e7047e35e2042c08509b608d203fc07f078e0e52270c4111ac10a1e248853709c23bfa0b2c42f02c905f62a5828681bf095410240c7849e2c2406f40c1818205f406346638696044c33146ef884a0e1c206c4570dde10325cfcf390a692e2610882150b192e063008df696a702447484201891a08025a1ce991d752cde11f8d86963f08c403e8e1095ff2c7c0d14ad988fe11c427c4acd83a615346d7829119e12b1e249848d092e37ea552c48d1839293e1828ac68deb24d41818a1e85530e1c154468f89d613bc51e44f188fa11bc278433d839e35d213ec27d05b501a66198d8b1a8a08ec6524053835e06cc4504037970200dc57f8bd7007214f4024848d06d60ddc35b805300622f445de833d17622fe45aa8b43149e2f32029cb81089e11440298069072a2ec419ec3a1073e3afa029cb81006e2bfc5eb8039166e0dac0e2861b00a62e7a18bc1c700d6186a158c1c51a9d00de5c0803717620ac41d08aa4856300dc5d88b8117b60c5a01bc03717f22d0c11e8eb715b22f3201bc037168608f411d8ebe806f2fe45d880370dea2a9201bc079056203bc5c0803717122d4a01bc2b117a22cdc5fc8bb1177a00dc18bc39f179900de14e803709322e1c18b8277067a1a3a339c4990ce63bfa158cacd05622a9403c89f182e2033c4f84ebf954a2f6c5e64eb7847a174c5e64b3781b2035c59b4bbd8a7214dc59bcb5316de2ef2392c60505f61c943568b370d553aa629b83e09d1b23e44a480f713111d5621a87549d1316e42f185249ccf10dc27789c69cab06ac765414b829639521c8c373093a0e4272ac149004938ee0a68ec08b4f169c2d4848499f7125c67d44c9899a133c20c4391899e1212039c44d089201cc2648390858f01ec1634e3780f6026a693c2ed0c3a19f267dc3771cce14dc224844b07b50bb6226844b05d907de10c81f699df399c23ac449089603641ee437f809a0dfa0fdc4ad00961adc23a8e1903f50ff65558f3107f9183e058860e980b06b40308c04960b02145824cdb8022007404d454d8a9a0a741498cda9913318c1498c88998b0c8c7a7454d998a0a54693454999f633bc1ce8cf68a8715342a485fc8a83150c2a085fc9c6706cc3058e5506b9382e0588e8c964b04545924d958c1a3dc22c1c3071bf91016285834d08921ab435886a90dce160c385840507f536160ea8244849b02c41264d75839a09626b9cca104b135be0d9872a86b71acc1ad4d699e120b8a341c1b31c11093628285290d060932307c50b1e26183c1264abd957a0d6a6b1c5030e5504162818104951718145458f249ac3135c1c949dd84963c4c307c6db0d1100c6018853c820b183c4ee835a81ff041400080fe8a470e1c281860109ce10ac2ca85230e521a9c36d840d1abf060c1e04d1b8c1a180c5104d11937a10bc4a34d0d89363be22fcc4df1d6d151e30485f885670acc2a34d0b8c0e38ca164c2f505910b2e01682ca87c7169c1f1443f8b4610fa1e2c4d307890406255810098ef0d5478d4c6f8482346261dc60908ad30ce6198241047e346a619cc77047a3172610c4d30725306e6ac8d95197130560418417029d05662978158980f0c144984be58c1a3c8255acab51a1a086c1068d728f5b183475f85288bdf18343d6845684272f9c6038c3b1d91077e247804d1ca50566067833703be3b64619815918de)) (q (ReplayFast.packedGroup 6 0x4cc144836906e60dd40568101022e04341fb8423087a115c37f86fb0e6e1bb4001856f0ae215cc3b48871000e162c2ad813b1eba049c01580d50c86191430e866d0d760e2c1bb8f691bad03560818e3d0272398a003c5e10362180c22b86fd0e3615fc27785b6800706c430184570dfe1cdc37383730b1a03540018007038a07243b58769022a309c5928f5d0206190c322861d0d762c0429a83871b4e35b41668dba81ab180c0d884570dfe1cdc2c4855b0aaa163437d86ed0dce0da409285e3094e04ec7ae8127005605747b588711cc6101c06a838b1cee040a0aec02b094e036471e86430c3a1b7433683df0a0e2c04592413b86d2060408a811110e2398c76983df07163de2092c6030362115c37f87370b1a162437d86ed0dce1c0c223813b030a04940958189022a05720c2c1b10c06115c37d8447024e309c0c4815d94ea21c209dcf6b10e2165473181850e1d049601585550dfe1b9c381836906e6036471e86430c8a187436e86bb1d520f7c29a8595164a1c3c0268b0116ea0e3430d41178362180c1b483750ec2209c3e981151eba049c077802b07ee108c22b86ff0df61b9c39b86d5164a3dac0ae85890b1a12ac02680d90ab638f4321861d0dba19b430d86f91d520e3c5ca850707810406183830904d20cd43df40ad815a0c2417a87ea815b06c4301837502020fdc21184570dfe1cdc05684090256045441a410181de043409381130f8d02b60d88603088e0a241b483750d2e02b40ae8101022615d41648b191eca049c2c481c901ae122c10a84ad009603bc0158e3d07ee190c2118e190d1619b422b84a902761bec284854e8203180c056815d0dce06c4144836906ea1f1c3b3810d07ee108c22b86fd0d9e049406c802b0206190c32286470dba1aec39883df164a045c5cb84ab0b3a156c14381010761057629d85550b1104966138834815b1a5c37381b105123dac0568127022620d2056c1b10c06111c1ba80ef00560fdc21184570df61c1c05680d50206190c345812510e204f441a813b8aea0b2413b8588824b0da41b983751c7610f43e587610f8e04ec5fd8f64815b1bb4211802b06e60dd473188711c7610f43e588270f8e153c2c682c90cc63d9412484a701ae011c10a81f90206191c33d40a98f7622540d886090152108c22b86fb0e0e1acc09287e3087a221405687e3027a0cbc424412586e60dd40928137026a221471d8848824b1eec0d888950c1202a421184570e0e1acc37d80ad8f76148c44a81b1088e02b44128583028902b61a68629014a02c43cb40a98f76148c44a860903621dbc099844706d20dd41fb80ef021a1f8c54886ff0dfa193c373859f0b760ef40ae841b024e0494183830900520514412834d10f6352c7b580a9014a02b41ec861e8a47045443d441b8b760dcc1ba88851a52106c20c8849033216442f983491d2e0f240a2887b10de1d5441243bd8fc616ec54886ff0dce1bec304844706e60dd421485231a52106c20c8849033216442f98349079221ec4378573164a195c1de870a8b7704bc09b841b110904ce09988950f76154c4be873b0b760c24401497d8e062a422ddc11710f504ce2dd83f10265209e2b987d28eab04542b987548267154c0998603088e0dcc1ba8435104e1e643ef8e3b083610640d887cb025e06642c885f306920f243e887d3022a15cc3aa87c3028a2dcc1838aec8eab142c56e4133826609a41b983750eaa16442cb859508320ca441f413386e60dd40db8e9b02661bf438385910b2a1c6c359841912fa1ec22ddc55307e210c430184530e0a180c37e87070e361acc2dd81b11a1a25f65b9897d110116ee38287b10b2a16ea687c3071a1b0cd413447558eaa04cc0d88798996f09843c847978f2e0f34437438987121e2205ac0b5079131ee1a3834d028a206260ec5030a0a2f364348a71103117be28185ee977b02341c44759870e1d62566cd3d1b0e08ec64d497d8b2a18142dd4863868e0d340a2880690bb14c4136481d828a207242cc891085621fa41cc0a7107220a45388806909b20bc3d1897d105520e605280b10efa0f3441448118a0a140c43587ff94e220823e7c4230862109444a8bcd1101188e1ab826c84d3188c43187ff028a2044134884d10b220e43e781ab08520f3e22a86fb0daa15da134c85910721f3c0d58269028a20441e7885d10a71414755483990b209a43118863028a20441b9843f10a620e442683cf10ba141421284eb17c920e63118863159a0ccc41c4acd828a20441b9862310c610fc42988590aa310942a847ff90a61e1621d8bcc84d30514134862310c605144088785014a2ef42118859036a115438084fb08821f3c04680c28fe306d4061462389de188c59e88588c47216421886030c463962366c63d08ad188e1b983750b2e2b32278c53109e1148e4138c1d0fc5083617e83010ffd0516366825b028a1f3c538884d0d9a21640d5843307a23b1c42e41458d9a097c366825b041a218c42e8a71109a11bc23e84f303720dcc1ba87f11d3a32dc71d814510a631ec274847706e60e1c2918bb71aa208641278623019e304265bc86310ba1804281883906fa39e439088530e361c142118df6841b1b3412d8373087e214c538884d04be21743f88e9d196e083412784eb070e35446c780cf047632ba65bc46f08fa13d2106c373087e) (q (ReplayFast.packedGroup 6 0xd1c1a4834d028a09a4194880c80a306c42b4837507ee108c61d86ff0dce2c9430485af02221d6c028830704d20ca42cc878080a301440d881150ae60da407c87f5081603d4245802314c2158a088c1b118761bfc3738b2500a21c0427d86090b5e029c046874502221fd4011840a8223048c06040238916146437c4013822a02a400f80030f0a218c3e2801310561df441786091072352a009c01f0152004c011810f0f8a15cc08a81a5105e013c304876510c6000c2d78369079a20a409c80f902221fd420580f501e210ec29b848b1056158c5308d4a8153007c00180db0f4602a400180db088220bc088c11506ea18240d887f51eea154c59640db88820dd42b48b4a81530ce43d4401f8152004c00f837301b6393c39f40db88de11f458940a98152000c220843b0f321ed43d886090cc102a608a83010ae6000c05482690c16176c0d7860b06020dd41ae8bc90d5a1ac407787370e0616242a983f70846110474d87da8153000c19c811506020a242b980230026043c05480f901b606943ed40db8ae60c0408a82890026008c08780f906ea049c325864d0ca61b942cf86930e763dac592811107ee154c187858b0c0e04cc15081dd03aa076c14f837305821c4c38c86dd0d7a036c1bb8cea826712ac23780130512385c6768cc9091a00ec1bb86b90c42075425e411188462c843ed40f986ea18240d88b51024e154c32783f70dfe108c61d40a981ee1f6c0d880f701f202a43ba40f986ae05143e180f904c21f7207cc3cd0fa2142c75540a98c1203dc08a830118663ad2004c1a5035a1dd2001c003015220cc44a87bb0602148c240846f0ad60dd400482690c1606bc1ae8bc90d6203bc38183f708463a6c44840199af60a4c6c9400986c2007c23e8357028a08d4054882508de004c0018e17106622543dd83010ede12042b5836906e60dd400c880303aa34f46998d191a6a34242af85570442089411181f103e621243358e3b110a21ec20083d91a6e00241f980f9198502a600180a904d21ea408888c90f4606bc5b986b10e0620bc74d8427162220ac64487c48223000c05482690c0a1ea423780131c2e12042b581110f723c94358870302661f7c644888d1102109c74d41338046004c1ba815115e2043c68341118c0a04440998abd153104ce240846f08fa11dc2b983f882231574302836906ea3c940d78cdd0d5a1aa439285e10ade15c42ba864f0d2a1a7427185f91516108c1fb80ef08ba0a8414f81810222070c11e846706321a3413c40a986c2120423780030ad60dd400980230152043c1fb8423003e11f41ab8145046a385c1b983431c7604ec27984ef02661ee43d1855d1baa340c14b8d5c826704cc240846f0ad605740af8863100e20c43e2882b0a0a069422485951e9605943a1874b010e1c2c38e8c110b0214920afc3011395057609988c90fbe220444981a501ee165409b84e902bd04ee054801f08fa0d5c0a2823508de004c0018e17090215ac130809709e204ec09c8c1102ba39745f34139827208343f4415d959a30442ae8a6717cd04ee3dc87a30f3a0bfc2ae8acc827303543dc82ff0f45035617e8309119102a61b0846f0026000c70b8c89090215ac05484f101aa0dcc277859b0db20a6442640d586e62c1a054c37502ea2ec2001c00301521f6c06a8c8910fd035605480030fb6224444685ff0f6a0ffc06a88891a1e216409c8d0d06ba1aac2778b56827306bc0d68cb704d10356001888d027622442ff851f01aa108c09c413b8ae621d209cc5950892139c60e8c7b0e161c3c38f813910d229c47bf881882731b6c35383871abe3b4a06ac00301521f6c0868889183a224444685ff18f61ed41ba870507ee21fc2a9887501aa16542b9870d0e6e343c2c441338c0217fc44941258f2621ac05287fe81ab112c22488708153000c0548890815b029c0528bcc8153000c44685ff0f6a06940a8837506e610dc05484431c76210c0488e66815311bc23e84f9168e1ce2001c37306ea04cc054800302a202b409c8e3b08860fdc07780d5024a220209cc0a9000604cc21a86030356115c37e859f027603bc06a8e95027220fa09dc15106ea0fdc22181398356180c1b983751de602442c88ba70c59049621a8117184e21c208bc3090fed04063a3811510f1035621a86030356115c37e859f04e902b60548003026610d430181ab08ae1bf42cf815106e60dd405687710da202343d28e3b0f62110c09b8cc707ed02b605683cd0f5502b621a86030356115c37e871b0b3e1bec37686d506e60dd43ac87b11c761e947678f7d17020e9c3db8f1304be1e82001c0a90c0604cc1ba80030f3204341fb8423087a1ec42ca80ad0f560e1c22986fb0daa1bb42bb8ed30f42060c77487b701aa097c3b840d58c06114c37e86cf1c1d02b63dc8447090211bc23e847714e21e841a683cd07f21dc42b981b508ae1bec385850507961eda001c0a902660dd400187df021a0fdc211843d110221e40d8860308ae1bec36a8595022a02b42f285e701aa21ac37783871abd03560d8844714e20f344108793014a18a409e832f108902b630184570b2a1bec22380ad10d629c4410834d0e1620441e58892815b180c22b87070d661bec36a85950dde15dc1c3818310423ba40a2889307a21a0c3c940038006001e32786ff1521000e0d880a90c06) (ReplayFast.packedGroup 6 0x180c5b341c5807619f20c4c21b03bd06161c389dc8303023c2758640816b183405a415f830210d40af41818faa109c3ec415f885e21f2099c915059504ae009824704c504a611087ec8043180c22d4013802604ac42b802104ba04a412d83d282570084095825f19b604cc00981cd0ff2072c0e782128267004c0e6812b0ff214c40e5820e8257004c4438623019e1fe409581af0f6504ae01081290026219c28181cb039a073c109872a80273b7c09580210026096c12f885b08e211fc27a84eb026504ae010801301660cf427e825b04be1fec3f781b701b5004e0098777036a057c76e87ee8027008409481cb039a004c10582e514a61e0c42587a7036a01843ab863b0c9e04ac08a884e82cb1c0427d808f1e51004e0e581cd0025057e010812916350576665828d1a5905160868176827b30a46118be28277067c12c4139814e3c62099c1cb039a083a094c0bb0a360cf2010c81700423b7c407410f81ee0184094409f88662632010c7e5013e0084404810f057204f204fc0211012027c4058805062204ea087c79f066e0cd441181330f8100861b0879f03a207344098115013e202c01081cb039e004416e881f0ada04e44118339066e1f040878805026a03dc1808cc3164608ec66841398f3e207c08a8139013e202c2cb85ff02ba206c0a2879f0e9a1c0c548881682bb1e7c09c82610ef21f940d6806106122bf20a2c60109d216e209ec81f0272072c23f81cf05e604f440d84bb1a72360c6e98403047a374209ec09f10161d8c0e881cb003a07340e7801104c21de409d8805066a1f0404b808b18da31d46418c5b0452089c139827103b2075c0fa413b84de04f209cc13b100a04e4411855d103d04f60e881cb05ce0754692413982720ce43e0413b82720cd43e041398272208c09d8337100902fe32686510b3e13ec05f413b8f3e207c0a8802100220a2418080f7021e0d840e881cb19b20a4c66141398aa6207c2ae88050f3e04ce21b87e5034a207c2ff809f101607440e58309027204cc404830b10260b0c08a8e828267027c405881f0bfe069409c830902663c7209cc597026a192c326869d0b3e1c6c7838161047e16f2099c1cb039a0d84689409f86522014195832d10461f040e881cb039e027c56c84ef01220d846088c8d0516319a07ac14d01e9049e2e085d90b7d049601c849705e1045e5cb82eb16490406127826481f310ec20f40f583a2073c2d5832681e3125c1bb40db89d61caa05ac1b51e1902b67578c3481572f9c59840a99c0e3252028c6d9196237841d38ca6804706d41dd808f1e5d007e31e8454800f38b45794003800e2234003801f0f2601444358023028a20843dc81ad00061e1444087cf079d014602883cb166d014600387b9003e1e4c0d6845b0e0213ec0038023028a20843dc801f0f2606b40478f0a8047001c446801f000e0144092802280a3001c00f8793014e2234011c34706ae001c3dc80030f0a22043088a530f52036c43c8e850fbd007e003888d003e20840a286111ca21c1c35987b90362382200fc0070f7206c400f8edd04d1007e003834d079a21ac05880030672001c3dc80030f0a22043ef8137085204041308b3680270d8410540078026001c001848108de11f423b83f9003e21dc0d8878510e22a4437d87010e0e1b5438e86b3084a008c22087d300a229c41e68815177a1e22028c87710ca15dc40a8ed10289008e21288770c120dcc01184df00a221941e983870bde02f461f8ded1bb612ec2c7405194e23dfc40a4023884a21dc1b9873f010e008c53883cd07122052011c3731bca1cfa00fc01308fa11dc003846f09020fe40d880030f0a21c4304801f0846110422b87d30df604dc36a83d107961e2443280a7070e1bbc2f183c0803f1e1443883730796219421283871bda376c61f8df1009a12ac1c18e470a69004e0038874801311041fb400780061e141b9801f0152001c3d187b10f32004c36a86ed0f6a10a40d580090dfa167c367802302b2014405a87aa80a31d7c1b480aa80471e643b8808b0f0a1ec40f487988027000c3c287b10df61ed4004c6090889001e05480030f0a0dd408a80130ad2001c3eb81a50012192c37d802307ee03bc08b812680471e142118c3b10fd002600187850152001c3eb801f0dca3dac3c2887f0f0a16bc08b8609034a04547ba87f5081603c4754848b0dba1cb477f40078026000c003864f0d5a03e4011860b1571001e003800300260454054844b00a203d4004856906ea0d1c183845d01de0fdc21187db0f2204dc05686650223167c7bd4051800e000c0098115015215cc237847d06e603e4011860b035e1f6c1e68869070e014412f8889168e13d404884eb195d014640c840506b9008e07a8002800f000c0098569022a007c2b985af06ea18240d88051017a001c07c812b024e03bc1fb842318761bfc37d87070dce1cdc73486b31ed62c942c4858d07ae013424580230ac60f44398863306f612ec5c48dfd1c16207207cc30701eb0cdc1344051802602a400f80030362182408a844b00a203bc54880f5026e1392028c1b10ad20454225837507ee108c61d805101eb1bec3ba80f501f218a405380a50fa229c43e140f9827a0cc43e540f5868e0d340a287c280a306c42b4837507ee108c61d86ff0dce3dac1ec83d70c12045409b80511a96))))) (q (q (q (ReplayFast.packedGroup 6 0xdc227845101ea2d2454a8b7906de01b41f48b7d01b214f4095813281eb2a541208b8c8093296c00e8a4507420eb45328b5514f5007602480b1006e0fa453583f114fe14dc52d8067149a00c400e80b1006e113c2d781750885012603382b10a7a04ac0248031054a09d454181030386123c165826b0cde19d433b86dd06de02c401b83f107d22e4c5be80f501b20f84335838f0c4d040e01880b1006e113c575848d07e20fa429a8b0d15f61afc35d81cd01b2192438885631782040a158c56100ce29945bc827715e909ae24d80310256086c72980bd093600c4228804904360b2c338862104d60f4a150c1370a9909de018853d03d7086c057406780ce02c41f4803681a7125c069406784ee019c5b180b1006e113c01882a104ee019c5b6853716ba125c1f9827501e21aec38885630b5e2aec06c86bf0c920ac2033c2c903d60a8429e8bd7043a019c47d86350b0a1afc29a8b92859307ac0918bd683d70a8453f853d098a16141508a7f016200dc1f4827514d614dc0f542b18562040a13bc2b51c4d07ae0188a5b11de29fa018c0310512389a018c031051209dc0f581e515c907ae0f5803105422db422780b1006e0a745e28aba83d700c41508b6d016200dc0f58ae5053a0fcc55d41eb80622d7405880370baa2dac13b828903d60eb45474277806209dc05880370baa2dac2358b5d089e11441c9839f16c109de23580b1006e09dc24f82c902ea00c4227845107262c1a164c44f0162110c01b427780620a845b680b1006e2b9414e8abb02e609dc25142b182a2110a143c00b1e7909de0588037089e2b120fac00b040900c6143853d098a2f5c14d81f500622e4c2ce86bf0c6a0b9413b806714fd07d61438bd7053614f41508b9314fe07d429a4287816200dc15083f3050d0a9605883f3006d0a8605883f1006d0a1e1438b0d05362ada143c29705322b5a069c2951d49019e10e802b00ca034c033427796da2b5c0918a7e84eb09d401c802f149109d6560802b14b509c619c826c83a3109c4a240ff807203fa0e6c5370a722bec5b78ae080cf012c03341cb822a3dda0e0c1b106021fd2079c47b08da13d2058c1c1016203ca0e0c39d07460e945c68bdb152902c65aa80b081e703cc5bc8bb707562f6c54e412b809601340334129801629b207ac5370a722df45b78b4c81e70ea41d18b788163113c2288e6d01622e341d78a9481630ea41d58aae812f104420a4059997a08ec6cc40079f020874003401d893639ba008c1f90eee1e6c0d680111002016400983cb0ff602c42828268802300443f38013048e0cdc1314011802207e400e83010ff900760fc879a802300440fc80f3002604ac1b0832b025203d2008c01d0022025c0fc80f30026091c0e881cb0eee1ef4131808b06c2057e62d8c9b0526320a088c29d19b103ee68b823f1a5903e611f8d5c81eb07440e581cf1aee34641498d8681e70a2409581f900261ddc052848308e215ac19683390fda1ef409a81a701163bdc21982a08163004c282888f09ce38546b788570026223c3ec832b050d016600980b1014a070402c80f901ea03cc3e6861113d903ce0da801301e6022c78584fb0e021abc7a68ed510c220dc2d28e0281eb219c420885701ea09dc43e40f98162070402c801301f221043ec808b01ea0cb40d38f0b10fa223c31c813702be044207cc059016207040da80f90f9203d419687d50fc213bc31840f9836a004c079808b1e1618dc31c84fb0daa167c3808f4d01f620ec423883d1e260e1421985a302a604bc07c40fb81ea0cb444140f3836a004c04582a51e1502c60e0805900260d343b987870eba1e3c3bf81ab089a02c428580f50f1604dc2148271065a0ca43ca877b1e9a180c3188595097e395c37d82750a9a13b4271870b0ab207341c680fb01e612bc1584271931a1e0a0e0c1c100b2004c3b987870f1e06ac09a822104961a2434287030d3e3bf42ec845a8383016400981c110ce1f6411081a70116092c7708f0a838307040fc87f2838307040094059802609c4195833900b21e54423886d111e07061108179811e1b8a02cc271066a0cac009834d038205e416488670eda20b428588730f66016444542c986560b0c0fc87ec858706d477a417980261e1c3c7877f0c06165c110824b0d121a14381869f1dfa05e422d4271802609c41618edf111e219c19988410442277412583850d0a10fc34f895710f90b0e009884b10c20ccc41b822113ba092c1c28685087e1a7c4ab885084e30a847788270854307e43fc429f870a2772143c52b108109f63068eda84f305040bb4277814e06cc04789ed070e030c2ee8f170c6d036e28180da84eb04dc0d5840c84e71bcc1c0427183f21fba137c1ab078d09a621886688007000c2d3414b8006052a0a0c0030281098600182e084bf000c28b42358006143a050c003014108a60018e12804b000c0124227800612120e6c1d10396073414e8a88844b08f41208c6a8447315c11f8d04841b359411d8c7283f73b247808c0283f3004c12381f906c2098c06781f90026091c1b08265039607340e782130a62083a0fcc1cd0396082a0fbcf111a11075e0d581d683eb08440fd41f38b4632720f8c49b154906de24781f680a706dc02941e9823209f20efc6111a35077603c8cc483b7000c12380131d3d07661a5891283af) (ReplayFast.packedGroup 6 0x246a2f3cd9b1a620a4c6e145dd9376268417d898686e7005c1b945db875a35aa2b0c5310ac1169612e85a51c81174605884dc80332f445fc823b003106164bc89a9030a26d22e5c1fd0455172628d83d28b87170c5f5422f845e09622e1cc970436316a2e0c51b0d8e02ec6b944d9975608cc26c8507075a08546b545bf82e202722ddcba3128116b658b8b9b04b116ae048808f1151169e47d88f71132237447a83bb01162d3a2d2c25d06523e322c7c3d1013915fe1e8838c8a33226445f8307117108ce2bf8211965608741088c708463093c115832904661464118447d88fa11120bcc89911d623dc0bc88f48b1b127c58b4373802a053c13542dd86e60b7207ccc6901f2348a2c5c48d092637422c1c02f00722ff22c0cce919a208fc625457f992e2fac10a8c6c8af705c4571457184da15c411545778ba613da2b8c0cb04b115be0678a3e8ac3033c136416587a222640da83cb08b6059447a4455877e26ec45f89ab011e3ca427d870108aa2cf42198561089d15ae0b883c08acf0cb44bf45618672252a2afc9bb060223da2accedf11e5135612984d488fb11f40554263869e098a1afc6b306bd155e2828e92896b038c142426386aa08ae115826287f307fc25a414b8296138a0eac1d5134109961e884f684570f441324229845608a2121c5cb0b860fe20b7c091048505ae0b7816b00910cfe0b681690091039e2fb833e81c7038c073445d88ba23ca2a6c1470aad02a670380a90a9a0e746494557887a10021c1cce71a720a446cf438187020e0c1d383ad19d515461ae839289a70d741cc445d94a623da1aec4d306b90efe254845d077e153e1838cf2877f0efc4d2454d9c0e32422a5c5e31e050fe61a983f88a8f300452786f4883f17cc0ac841e8a873b7c49f454182b20c9229ec53d0a8235041d28c5c8a830e741d08c628a7b318469f83ab1a990b9e02b82e6838700e40e144278c0e109a058c1ed01610de606a8378827f085409f453b8612233a292c525123e278417e89a085ef0bdc17e89248a4b149417c82f711ed14964848303130d142e2a38603144511fe23f850a8a47186c2fa44f3960613ca28cc4730a2f0054102450f860a0c0c495447f88fe0c0c1848a1a8a1726844dd830711ed09865dc82608a130e7c6e340e781ce0122283cc2f075a30d2272c43109c913ce36b893e89db13b45f784f1873e2fd2276c3ad07423102272c6031cb22cf2271c083072913761358204854b0fa41f982a4812b024c04a802489070c0c52941ef83de3d943438e0a846b159c11a40b1808a02c211acb15046903260b480c887af39ac1eb410380ce040c04b848289b3359c10a8c2e899b10942198944895f10c425744c59862372c10d8d36897f24040f78910896326844dd8995128e182c573442d936a10b44a344af886e251a255c97f1306261c4ba8551130912a606a84a905ee0bfc49144a991920c241828906864f35fc648823b1a6108361068d1484f70d041a2827b064d128611e824118fd033610a80cc892b305c60541f583ca387c23481f4890b0d141a082a30819120e26b85ac89033704648823f1afd11fe603891e88fb087410b8c1b08f7319411f8d2088ef083c1208c29184511c64de8edf134d11be235800d072d119e1c98f8b072911961f9873e88bb23b447982fb11f511464648981130e2764476444f931623f418089c2888b3044222823f18dd111662d823d18e90b7e15582b505bd10be2e384cd09f10b8e0d688ae845b08b418d837305c50e2607a8388883f0d1420f8340884f18242ff8a388837125c24d85f91ab90dc603d83c880e312841b88a6300e10cfe2f8841a82fb0cfc0be441f85460c9a203c4d9080d106e26e8372881b16ac39a440983e20dc2203c32304650f1e1e38948880b022c4aa4401837205da1c3c5c9070d0fe61b9806687c334f4692829519850f7e1a0844307d238ea1ecc04300490f5e0b5873e879f13ac35243579a760d5c67443c7812210cc5e843c194ae304a1dec0b1040d0ec60d581a711750e3e1688066837f0f440df438d807e1ba21c5c1b111390e2608183f6800f1614003434d846e11cc1a643878ba2019a1c1ce4d19ed0e066268c53073e313a1bdc16f037d0dd62778f5686e715ec2bc822686df3114612823d181d0da60a5841e86bb135c0334357852236821a6c47b0af90d1e48589e9009e27aa19fc32100910c962e385cf00cd0c3e71a846b1cb50bce0418b0e85d7275c29a42e785b204720cfc48f173e0b02066c04b095a294203bc0770135032606680c9009103b60cc819f01d90b862858f4681cb03941414145867e05141a042c985920b84654823b1b190b8611e824118f10b36001841e85970c9402442c998be352411f8d1c8563347c631823f1aa90a9608c80ec84ef076c12c4275849e0212135c05700aa0122032c04d043a048c0158064839b125c75840fd852a03f20e1c6b51d0203c2040c0810091007600e84948347007457f417d803a2c7a099c01d02f904ae00e846480ef007403b4103803a150a07ac01d0a81039600e854a81bb007463b40d9803a1cca058c01d096101b600e80dc80cf00742fe4049803a068a01bc01d0a860392018c33503c900760338031149a0074542853d054a2adc01481028063012413b8031054a2b02018c049005a070c00e80310162)) (q (ReplayFast.packedGroup 6 0x138a152c2a506e20e2622a83a71bb90dee6518c511976034c6454351892e1892166c2cd194632e41d48cb2859b0b346f383ab1bf10b361d783ad1bc50a967108455197109460658048842301a40c98201015507ee1b0822a83bb098c02441db891e122c2448d5c837f256421989ee820b26a408289b8835b3d0c65082370b5210620c9cc1b032611ea0d3c4ef02dd064e2508c1a80a7014c1a840ed80a603b40d688cc82af26e40a7c4e7137905160d281a6827708f4640400586c2001418a40ed80a60d4448f40b786a615441ca839305a202da05cc0e9029e028620983f680ff105c1ca4005856a0a8c15b83610a6614bc0028331067606fc04e80430bde128c0088313045601fc2eb8e8f07f2028203fc22b04c60274172842307d20e1c16982d101da0944024812f042204f427984b0800b14bc29985ef06c20ad425182b705460f2c17280110626098c1158005013a29dc51f832f07ee0e241f3807f03ce040c16982d1067e028c05c813b08e23c644c98597134102e655a81fb041e0ea411e8f0e80ff05a477582cd03ba39ea002c361056a07c425182b705460a24008807f065e0f5c002873f028a0e240f3819304b20b440ff80b8800b0f5c0a8804307d210f41bd82a503b6012416782d30aa2166c23b800480ff06fc0ab83f70e7e079c242807f006d055e1ef81e7088500161c0859b015e055c1c585f9000a023c72945fd87520e7c67a438b987a30e41d38bec86a306d41c540e586a203922fccc9f16be3172221c485088517be2988ace8b6f111c225844d144912be2ff85b684ff12bc13f894c8bb73d244b9843314750f66218843712a509fe21989bc84ef09fc464422f87b2310c10c8c0c81db0964076827683ef10f40fb40b7816e08ba1b6c4230e7d09ce1b6827287af05a41eb422d839e08b22d3c1b11d5516962c4845a89ab135403340258216041c012458b92a2254c02788de85eb26ec4c782f511ed16260d8861e8b07023c4554307898a17e41d585c284ff253c18388de81c7038c13f457f915610cc462449982f605da0f8c49903e2351c2458d4286a30d4413f436386c618621b9c3730409158e64283a51b4d157e2b987ae8a77025c73f4529809e250a28ec1ab08b503ae07583f68a33181c294450f8c121622204c40900e114261e483d289e318ac29f4427884e180c3068a3c89af135c033442d899a10b226cc5050a0625da26bc0b10a3912660f88499091e37a225ec4bb0a4d12de0d88ba281d303a460a44ab97c60874632445587420eb46fa442189ae39921f2c50f14220c242f743d9842e08746a9438d82e63a3a1b8ccad073e328a178c22b0a5e0962040c4ef0ac501f603e808085c314ec28c429f8ad23922113c29b11d907a672f8382830b088414f417980ea0dc209dc8b914a622ea05cc35d044d00c62988030815b26f452989a6806306140bc8031015a0f44008852f05c2096439383bf027602dc05c81e9055a0aac1ec42e1806208aa0c2c179015a06120cfc58b033e0eac1d68dcc833f32641d48c9482f300c405683d102f20f2c0f3819e8423023c04888af1dbe22b20cfc73f08fe0e3476f851911e6023c1f983e482f32c1c0b2c3cb03cd00c605683d104ba0d940bc8185079600c439f8385033e0cac19c833507ae05dc378820b05c2113c0b2855e833f0f2c1e882110b56169c5a0819f08aa0cdc19485fc833f13bc2578cb4806302b41e5825d02f206140cf82ef176610840a8803106560cd4243846b08da387c006800f004e0e5c142843d0702014414d88c909560c242c282f101fe36b2210c3cb07a208442d585a716820f941c2842108ab115418082e0884316ac19b8329084217f409184ef17e908461e88211011e02444598309112d067e10584b706560ce419a819f089d12de1e583d10b56169c0558b41024610841f983f108aa31442c28c54884316ac19b832907e617f42778c52830b147c26c8bab088a12045d984bc82f3097405683d1043e1694042840704162c1c1e5817906560ce419a83d7089e0594210818482f3021439f821f07e616ac0bc83e58702048c5f784f117d90e3629d808f04210e0e1c185db075214221c1cdc11b9a0e746e440ad8a6602b20fbc3e5096d02b61e8858f015a14bc0fb83bf065e0cec1c1820b0afe0aac09d438388fe3b7c28c8993058611c20fbc3cb010e0f4412e832b06720cd40f1820b0bfa067e0b281718abe261a0b2c4ef0c06165c0b28999167225fa056c58f04c60f441e5852f14ee07dc1158247015a0e3401f8276815b0f4453b817502e2147c10583b3033e13bc238833b066611440958383015a07740f385d70cf2154c2c188bb137626bc71981d48b07294c4cf88f3038226920cfcdc51ba2370461a819f1a7507de2c783cb02e2021c12e832b06720cd431181e304160ecc1e8851f0c1617f42c183770d7218842778dc505823742056c0ad027e07da311c3d11f060cac04e413b8e4e04ec11541a7834e228230fc1b50356225a2cbc4ef0b2e139209dc13b05b50b86464898312ea261c45b860905c1182e7008dc083a310d40e845fd92f6266c46089ad0e1226f22fccdbf185e086c69845f3986a35ac10a8dd08bb736f41d18dba8b1737046de83af192112f62c5858306ee1ae431084bd095a176c636453b8be60c0c29d45f3913a0c1445245ef8a1e) (q (ReplayFast.packedGroup 6 0x1cdc3048a050aea2e247ac423189b23a4a0e9c32906ea0f4427b824f0c12033c12d825306c20cd47aa845304621bf438081d30cfe1c7412284bd1ea5094e1e888f911d623f429588f0849f096c1e8824f120a24c449a850504de0cd4473425187a2245c49989010a5624ba127c3cd04b60f44194833704a6109c0d8825108ae1bec734824f13a628b47518a0c84a728dc4e88a3b0a560c8a128c3350bb5093e27583630f5908c623e82310415090e2ec841a828b09d40c940ed855e2f7203cc0791c95037e06f839f0746378c06f839f074e15bc65140df81be32b426f838881bf033c04e8ddd075205d46f84081853a124429b8e390dba1cb404040458332011202ac05501bd014e02980ec810706ac0a2407f810601fa0e7c3d1039d043e17e810e8413127412141cf89be094412d81cf079a012a0e7c25105e22e1c0068cab049e082c128825b05e20d541298ca1170e003400d801509ee08240e78313062a171c2ea82b7064a0da42bc8f4085e3094427b825b08320944127858d04150b6e6b189a884a3094427b42d192ea24f44768989130e14140d28e9284a33c14196822a846f0cdc77640cd836a3b8c217405799e2015c68183ad075231542b78cfc80af015c1288eb918a9015e02b80cf05a1015e02b819b18a9015e6668bff1a02033402b84f705b608ec11b8cd708d60cb439742db80ae09b2168cc5504a333c402b8e43075633f211bc05704762c5c66b405780ae335c1288c5505a233342988d0319e20f4401f823685a314c46818057047a335a02bc5311a062ffc68082d100ae3332168ccf117fe34042988d030926147c0b58ccf027e091c1d6830f18a90946298823f1a05015e066824118aa2b5411e805719ad08de1d6839f18aa38dc67c41ed80f600fc72740cd999e07b40668c55019e066c6818a3f19e20ea467e419b8a62066a066c48f005a023c06641ed8a3e13ac681819b18aa390c67e83ab19e1066e27b80cf04e22b8a0bec28b00d5046e08d82da827b0bc41364105842a38ac29f407d884a10ac4de4045832e066c0be401d80fa033c2ea83d1017a0f341f780f3003a01141a78365065a096c1ef83370672032c25a84dd1dda082c168840907da38a42168018808b0f44022849f170632ac1fb800f083d011626f83d101e60fbc08281ed008a0c942be82d901a20942025c3d1009504161e8820b0097012c76f847f0209012e1e8832111e5007626f83d1017a13f40ac885f1dda096c1df801d0416012c22e8253064e0c841d581af06b22d1200ec5f70b9e0f4400e407d9c4e0c441a98159066e0cc42a0813d05a60f442b880d109a201f411b42d187a20b2c19e8201930e166449e413d85a204f412d831280972fac64b8c6d1922012c100433d866e159a191c32914110c864d189a1096e267209ec5f10bda02c409e4057849e031c115805500ae0d940be431186260cdc188406b864236bc0358c8f019e28fc1918db5075200c404e8db9067a1582191c0cf147e0d846da83a90ac236e2035cdaf00d634bc1208db90a621152190cdb70642093c6be806b1a5e30b41918da3047611dc64743238642093c6be806b1a5e0c8c647823d1b720d842b0432380d634bc190824f047635f2190c22b08f6323c0358d2f16b208ec2448d7d06420c8c1b283670ba112260358d2f048208ec6dc8f051af911ee0fd8da31b6e01ac6978c2d08ef15ec67081b70cea18cc0328db080d711dc6dc806b019e00fc23b8db9147e026c6da807b074636ca23bc4771d72323a23bc5311b5e11561d58e431b6901ae0358c8e8887264c5298994885f030c3f880ec88330cc418a44178022003c00b8a7704f1100e24c8a7705090e1e2a485fd19da0e8c67543638a0614144e6435b8a7a02a41458454868302444ae433d867213da084c109008500161e88004818b3d440c380c4859f1c041dd42cb8596183459f42cb9372181c4dd42a3998a1352116c339045508a6267840284273124629823d188d083e17e8f5c84070a5434d416b849e08c4720413d85a2080a057c4ef088501260248335056a0cec1978313019e07ec06580af084605ac16982cf045204f410783a704263284120849484530b941e88619082e0f3c238814b04a6019c2c885bd09ca1d3c1ad89a0829702f410840af80920cec19a80cb03f60cbc06782a3015e328439f40af8802051c0a1819107a218641898d6905a2134c39f404985120f4415a822902b20cdc19880cf019603441e680490ae232846ff85af03e208b405e873f0b360e2c028842f07d202bc339804d1bb1012602181fb067a0c4c16782d103fa01241c3814b0e7d08b609e820f0482166a114c2b509460f441b1836103f6033c06580d106260d04123804300260b2c20c8229045910660fd836105461062165c2cf05960e3a20cc419032e35a2031c0630d822bca22ac56307560e74643444389d62882217c38b1ca6166a108c2c901560134108437587a20dd220fc0f309ea10bc2678dde883717842c3441987a2107c2b844179a1626fc30689ba871713b41c544138b0a03e21fcc41b1ce50f9e6c08d37047a37321efc25b065a3c1200ec1ed008a00741ec422f845e13121ecc5cf0b8e0c9412b84d6871f095c1c743d7958e0f5c6f484911bcd0f5e244848b1bd506fe1ec81be872b0fc439f43938832171c55043718826) (ReplayFast.packedGroup 6 0xb401c8cfb02d600b401c8cfb038a0fa456441c5839a1adc1f4861d03f229a20b5c3e9173100e60178039148d058e0038a9307e62a040038039005a2a5c6938aa880530eac5e54007832200b40e28b8b16e20f5c5c28a5904822ba40038215163a05ac11f8b3a800f112c0038b5b05da18743898029089a058c16080bd0a3e2b3a0e2c1c5005a00d40c883ad1a4e2e920e2c191075a2f520c8c02d0336086c0c88253006a0e841358cfb175a133c27a8bbf093e2be45cc82ed0c3a0712129ca9f19f600bc5214191805a066c10d8191092e112c14885ef151a2aa454b800714850646016821b092e094c13583ab03220a461e685b68323112c2f78191081e2f1c5ce8a6f000e2d92135c44d088e0f441e5808f11a1094e298821b074213dc1d585d5175d086e016844d0896111c5c28b7114b2122c0038b5b0bde0f342a289a904362ba20c5c3ab175d03c624b80f111de1ae423087148303391c176417f89ee17a4224817f0316177c223843f146a190446a41418c3a1adc4e2402d94fa2ea45ec81411616086c016848f0bd205fc0c585df08960bb4364861d0e260604160414182822f7c24f806317763ae455983a1172106462f4844902fe062c2ef844711aa060451a414182822c2c0c88ab317220e7c0f68bba83230eb45c84141832205020fcc44d08960dfa0c8cb91019e28fc1d48bce82830904559410985b20b4c01840e780321c9c00c8253019e07e40dc83d105ca08ac08080cb04ae07f407384a9021205040ee82d908fa076427b40e7819e0f340738e1f03ca3bb4237826e81cf06e406783cd04a608ac0fe83d1020207e413582bd080209e40c88e6b03c20cec27b80e68323064416f42879b1208fc6f3426b88460f341e8826a84df0e2c10e825084d7151c1f2847f09d6140c5f2426386760efa129c3d105ca08ac06582530b5a127c105425387a2307c275854684a3037c57b4243869a090a127c6f11dda33a2126c1c903a5058e580804d02c5092e109823f048232fa088c3e10222015c148806a82230a4c0884249959a0a74668823b1895090e13182a28467098c1ec423184c60e3a071c26301c501de1318076845f098c2e8422784c612d2108c26309a507c6131833e83df098c1ae41d984c60c92081c2630205032613180c883a7098c1de41c984c609aa01bc263006d068e13181a28267098c099412b84c604aa07ac26301e906f6131846281b3098c06c406d84c601b2033c26300cd0636115801904cd061612185b88243037c6ac41058a2a172207ec0df1bcd0216156817a808f0dac026852280570dac29c802b01ae07240e180d3039a3af404281210d6e17fc345804701fa080c09a810480df124429c802b010a073475e85b30b621adc03786b8822700e4042404980920d3c1a9831280df070c06981a50d16080c09a80fd0a72035c0e4803906d6044c18c84c70cda011c08284a703b1011e023806f0c35044e2ba834b0226035c0e4803906d61a84351869f0d2e1cdc0c685eb1d4e2c645ca84a70a42130c124850c829704d47be89c70d321d3418b804703190416331873d163102161a880f080e3127c031c4cf16250116026806280330f4402280f309ee074c77684df00320f3406580cf04b606f41a783610672390c2e9832d096a01c410582d117e208c41e3407183a606f406583d1008a03cc1a784f706c20cb425a8eed0ba607c4721833904b60f341f784df0032033c26e820506e60bcc143839307aa01c4117835b11920d1c30384bd0b161ca4381851c80e30f4405e807105a101161b081d3079a033c0228e1f03ca00342358397010a2c1c1c5821d0549021602281d3079a033c70f800d03ca11ac1cb86f11e6608cc1c08b07044e0142022c019079a033c12d83d1017a041402288f909b213ac1088be5010a0db2022c0cf04b606f41a7836700890416067825b020a021423e825b020a0214067814a820b033c0f7401983a60f34067825b06c200640c2824b130e26a44bc8233076604140f7c73f07e607ba082c385010a183c22280ab032612b417483010209092e0c28019069e06f412d80cf079a074c1b08367008a08ce3788e1f03ca0034235839703df2c1c1c581230701011623e820b008a101c2e8418580320d3c0de825b019e0f340e9836106ce242447b8927120207bc17f893080330d3c1e881bd04b6033c1e681d306c20d9c06581cf1dda390c27b80f30ba60cb42e384b50032082c11782330ba22424179835a8033261c4d48979132a00640c2835a8467082c2e882f301aa02a20f7cb07033e2eac1c284e106e2183c2e882150a0e08ca0e9c3cd04b60f4412781d3049626e451489cf125e093418581ef13fd093612781d307a2092c49789b90612096c4e783cd1452033c19b84f71ec637445838c35070a0854307424b83a6093c12d83d104960ca4185833709ee3d8c128824d12f226f429589948497093c30381d3079a033c12d83d104960d8419b84f71ec6093426c89a912f20bd428c8b07171e1ca2126c3091ec1092e47b8927120212fc275824c83a70cdc12783cd019e096c1e884f703a606c454887010e3a0ca412982af049627242cb89d484972a4437d86d51cd2092c11089970612091413742af945e165c503426f84963c4c110838513ee0c2c583425384a60f3c118425389d612f2122ca910dfe)))) (q (q (ReplayFast.packedGroup 6 0x3dac4d7409b928e01762118433099a168c46e805d036202d44a48aab0dfe1cdc00f809b0aa615a449e83011c3a179475540b5803e1ef4724829f046a154c016893d0ada0c041128a9080bb14c446e805d1292137c0d883cd0b7501764a4860d09be23740d888a90b563c9c05a89411276146c05d8943022a169c2d285e50dfa1c041fe86cf09f61c7406085270792017458081c5070a187424385f50769026e2eb86150a8502163fa801e80eb05f401d80f9051e03ea035c2b1010a08f41208c7c80af00fc14482bd05de0aac1eb80750136329c035805702463a92032c0650d820b0204dc21d00ef161400f407597da2f845fb8be90b0a049400f403f83c6163c19d8eb900ea078c15a83d10b1e00fc04d807b02ea0e0a03ac1e307a200fc04d80750b1e0cd4374813d0252396c23482070a6614bc04380770212019c0bc859105c2014c23f8181019a3b7c7798e70802f17b400b407388f201ca00ec5d3003902de61080b68193039416b80c883d70a3c14d8cc0839b015c035828d022106de10c8a87036d071e1b0844482bf0d8401dc15f02fa00ec63441bd8122160a0d5c08f012222ca00fc01f1375062e2a5872a82ab022c21b863e803f05544a58433003e26fc0aa894b031627d445f418b803e26fc0aa894b03161c1c13e418b8d663b4400c89a482f718bc32c827c803f0f4445f8155129610cc04581ab003e05544a581830dad05560bd89a502aa3bc44e1417b86560ce44cc89c30c0613bc2188f7d0e9a1c0c47d81b10041055619c8edf1349044e0d5843509d219a42f184ca81c3073c01a40dd9462100a06bc0ab088a048c09940d395a6153c48582fb126902a647382f912c1021665a823b1b2101ce234847303fe0b7201dc28f18b100ce01d80331c463022038c5150a22144c28b8e2e800f0854003406f98620ea41d58c3503362faa02ac52d01e500d601a806300aa0c9c037823b07563602037c035064e015403183ab1a6d00d601a806300aa01c470340639c8a00d202ac0350a62390c01a8c9100aa14c40548063099e01c423684f7192e316c042806f049201ca042cc5b02be01ce0f58bea80df03840fc8085165e0b140378c6d04362faa037c53105ae09b416a823301a206f202ac5310aed00d601a8c91006a2fac2228073088a034c01a80d71932073435b8e1900de0154641406f852a01ba06bcc97006b111401a80d385de071a01ac481088a00d415583ad049e0eb401a8dd1186a073435b8e1900ab111415581e51c3e11a4236800f02f60a0c162853f1d6607d402a82d704ae0374064836501a214cc1364035875a36845b48c35088a00d4039cbb30b0100d629c803506d60a541d580d7022607340e1818b01a61adc0aa85ff023e1a2c0398202844b243c28740f18b0a03c210dc4f10a690856172817d17f1084e06f8cfe8267092c1098ccb0476335203ec07d026626da064c067063e04aa03bc0c902da01da108c1b904f107e61568a40838b13d41e984cf0d8d00e6053803882fb0a640be41b3844a08320c8cce3032233a40d98e43032214c467441b38366312c67183ab19c906ce6718ce5036614c407984f719ce2ff467180cf1d722b8c53b8cc30ba60ccc19d8285022207aa0d9c3a919d106461d68c4b075215bc672403b806a00bc01d8be2831714e414a8ebc830b019c2088e7c83031844285417f8672098a08cc0c9023202520b5c00b002a172c1304163834a0c04599414b8c02052c39b81850b0e1d2c2f287508297180439187491d1105060d98ab0826710c44da400380ce000c10840c58c12018418480c481031704133407991ce238417d88de805702c4102401785ae12cc103801702650006000802a80df000403740738002052a01cc0010ccd00b62e685c500cd00a60e48206800f373c69b82931b3900060008b71000e0fac0008ba100e600a45778b99007200b456140738002297a014c00711fe00a201cccef0a6900b60f582890ad600a2000c001005a2dec01c8bad073e00a4067808717862b8c298817e807300040168a69000200b45bd802903da2be40a081f8805b0fac00340018002001c0b184750dbe1b0c03c400180021adc30e86dd08ea00e2000c449089600b41ee83db0002117c1bb402d8dbe1b0c016803983f20204523402d8dbe1b0c0fc802d14e500a6039802900e6001c24e85d309f2133c0b580390742062a014c16b00720eb4014416b80e62dfc01c800702d62e2c24e83a500c62dda0b5c07316fe0ebc01c416387ea2afa040c3f5000d01e617681f914e500e6549807315460ea4556803915362b7c003407387e2001a01cc00700720fc45514039873a2a4a016c1810b39001e03c80390322001c039802d01020ea41638162810300e4003807300f200b401e819117960e7c71b8bae805b00e4003816b005a07140408191173a0ea45d241c583220714565400780f200e40038191005a11242238a9317162dfc2da82150dee297421c42158c3a05ac0fc8b7082d7296401c816b14dd07161d48ad082d706441d48a7882c70e745da40798072001c03c80cf152502060fc8e47039901e60678073800e064455683a9154500e60b1817500e600e40b183f3157e00b401f8ae903222e2c22483e901022dea039c03902c60fcc55f802d08920fa45bd8e390dc21b2c03c8b3b00e63b345bb403987e6) (q (ReplayFast.packedGroup 6 0x1141e880ad005e019c51c896b125e069400c8a190c0a382418186b10d561b4c33f801d079a28a47b182a9012210dc0d38a35076e087c1c28485013500be056804507a200741e68019019e06a40578f63017e283c4ae88550682140c21b8bf5194a0df401787290e42197c36d867f02c202245a981830262126c02383c2817f062c06d843712c902be50e80db145502b600c80af008a0a241e881a901c2044c7a6843501c6019c05686fd131a280c33f86cf0e3602fc2658631024e02440d385910b26285c56d83b9043e3af40a6824504f627e2070c1a907a23bc44af82690a060f344ad40af808a006407980e1015e23a4241896281c30f440708a20815f011400c81a907a2077c22d87070d663b441e883cd142602bc5d140f3929a027c4d340e383ae3d3437e859f086a2ca411f875281c33bc41e8809f12e102fe1e880ae815b0f44472892f13f62482022c3d101c20064022833b079d011619d832f008a0b9407083d100ce02b422180130b2e268405f88f6808b038c022817f01c20f441e740e381c603ec0d8804502fe038407940fb81c601140bf80e100320f4403389a1137a06bc009818a81e700641e880671d2611c4072c5e309c9038e07088f701c200642ac4045808a073c07083d1017a019c00c818d0202091c2758c3681c3033c07180e701c2033c07180e7006a033c19780e301ce32845834049811a0122071c10d011a0ae4024404b87a2019c275804a81bb0ffc68881d10852253206cc0190629033610681b304450116067803480670af41fc80cf00660a2406c8019019a02f41e6804503ce1192022c19308fa02ac16481890826011206cc019019a033c1f9819e819b0adc18a40bf835e062a05dc95d01ee278205acc6d1ad60eb46b340b382ba34ea054c2970516337a011c0230b8501e613b8079060202a2058c3e51339026e0678b068133029c066409580c2083a049c60308621b32046c01d0bdd01f6041858905c501c61378b0680cf26e403388bd00e227047128071138226e403e808d066a2522046c01f1312023418088f8811b01c44e08989003e15744dc8067117a06d43fa89b080fb3bc44d1407191f226c403883791372007c16581cb1d1a276419c89a280e30a2400f85af00e2019c45e89b907761bfc37381b513621fd4027840b164a122c77f8717058101c619b854680cf019c00c89a280cf3b7c4dc405d80c2043c07b80be80ab03e4120813a803b00740e783d109ee033c00c805502fe00d202ac3d109ee0f3406784df035201541df83310a8e11fc76f860d174628042cc895a80ab0074070404388fe2e8c1f2401d803209940e783d10b9e171c00e818f032e0664079831304560f44118857102b20c7201bc3d11242257c07b89e2804b0b6412640238956086410b8bf2803704440e6829903d5005624781b680270154011833908460154011805d0456019c0bf81b901660ccc19d807d00e20094071801b002a004c01b811113e200ec1d585e6806f078c776819e8027091c009825f0059005611580b30372091c009800d002a024c0a181a30421006e012822b016606e401b80150036050c08e81dc806f0094115805d0bee17c42f68333016606e4121803704b202c4126857d02ce15941fb402586760ccc11580b30372091c009805d011a17b42fb8579006e089c04a802503fa046a012c1b90456091c0098119004a09e41fb82ef008502560dc800d002a024c0a18279003a0fd41c6408d845605fc123801302d60464070819e80fb136c4c3406780aa108c011807d10ba019c0bf819e80fb0154011807186760c52033c22b04da017453b833b062a05fc28a803104aa07c417381d901b207a202ec43f066632841158247002613040a3805d00ce097c00e82ba80cf06e40a3822b07a2091c00985a303ee13042b881c9012a0fb42a6405d8b4609b430983eb10ba175a011c05500e2008c218805d084601f4033833502e10216180801e80cf051c19a898707c606ec033832b02ee078c06e84ef06c22cd41ab4067828e042c0838335130e22ec1958e3f0132387c047806680e30174011843104da268445d83cb027226a2011c05500ba11c4011836108e201c419a89bd1382183447e898b118206d427b83cf011e32640f189b31a76072c14e808480e30cd4227402380ba230423889bd04ba25ec011801e80cf0fd40af405d80ba26f447e81b107a2270423883cf0aae096c4bd405d886200641e889b911ee055c4d081af079a0b6a02ac27f00aa026c02e8423085a02ec13688bb0a62184c4d085a30ff20a7c11a8e49003e177403385530ada050202ac42300ba026c21680bb1176023447b8337130e168c05a841d003e0c0409780f70762056c32d86950b4610740cb8f43132a2c9c7508337130e1fe404e81ad00aa154c79986c50aca0e6c0e3898f045213241c8820900e23dca02ac5a3083a05247a183370c2a07cc776815f165e01540ce40b5866e02d44c340bb91ee02ec19b898701ee039405ac8f7135e045400f80b50dd619540b140e587a226e4275809111ee06942d18f43083a2654097815b0cba1a040b7822104b625e205dc8f7034a0f444dc89a11da2024427586ad0d621b9c32f80bb025e056c07780f7130e15a400f80b507ed02ee1e889b91da21ab437388f71c520f544d7811507f617944f240b587aa) (ReplayFast.packedGroup 6 0x24f40568423168608745e940ad919212ec16640a9809602a4055c4310e8102a6054804b0026026c1958ef5019502a602581b1036a02ea025c98700960354484404b806e01bc05e890900c2261a024c9f51299006602484e900950006000801880cf000403340a1800203ea04cc0010d1d025e00080e6811b000421340878002034203fc00112a901de00089da80d7000448c40658002240a031c0011251015e000896a80a700044974051800202b2026c001015101260008062807f00044724033800227ca018c001146d00ae0008920804b00044b7401d800224da00ac0011471004e0008032801300040c64005809200060028001002a14c458380010012004c10e80150a62007403b8050803b000400a85310729004e00080150a620942004c001002a14c41c5400180560594012803100260aac15f8bb30512005401a85310002054400480d9011e015a004c0150a620f5c00e8009050e00fc6cb823f1bf500fe0e180ff024630aa004cbf302460dea000c2ab057e2ecc00a85310012015c5f98c7f1946314465d80011915004e00a80350a62004a018c02b004a059400a83bf006900ae012831502ca14c400a802b004a0f2c055822b048e064c299851f056e0ae40ed813f019a00c405b823109c21052018c025062500ae15a81e51c3e11ac00683cb072d009612e81fb02ca00542988035004a004e23e8531002a02ac0c9851f07660b24032801302660fcc035402584ba0f2c233861700620d945d982ef012e08bc03f80a0802b00dc01f85310a3e14cc01883cb01b6031c012825d005608142bd856f084212940298679070e0054026836e80a714c41c1402580620f2c2998ae3045609540698025011a39940f782d903e100960298025010e036423f818108b6026438380b107ca0d7c4d640d381b60f2c018853303a61084393808d8a6215bc1c1404d876603f406f81211bde37446fa804d073a06846fc83f3042501be617808d186a3914037408d985e02341d68bea811b30bc1d4856f1861008e2b983fd030e008a017c5310471000614a800080472c243f8401786ce095c0644011966a14c407d8011166a08dc07240118a62390c59a819b011a00cc1968337002203e404080e105fe0c1a008cb350a6200cc19b818d01a607640cd808d00460b2c02486c70022005c017820112fd034e29880f3031900de0698005832a0012004c009006d00be004802e8033002400c40998012026203ec00900f903ee004827081f300240d54081801206f2008c0090101000e008800281e7002408240ef8012105a073c0090a11014e004805281cb002442e40838012020a071c0090afd038600485aa81bb00242c440db801204a206cc00905c1034e0048ace81a3002445140cf80121e32065c009118502fe00488ca817b002446240bb8012226a05ac009114d02ce00488d8815f002446940ad8012235a054c009118d027e00488ba813b002444c409b801222aa044c009114101e600488a480e300244604063801222c202cc009112d015600488ae809f002444e404b801222d2024c00907a5011e00488da808b002444f401180120042021c0dd136e07444da403b86ae02a40594037835616ac0478091060a22b2016c0f900aa0162012c02507a2289a012c3d1013a009419d83390629009630983d10a6216fc04e803f14ee0ccc116816d02d20cec19c8515006204ac12a81f1004a392400d8037084211442548382804b1714012802c806f14c472485a10b46397c3634033801209b2017c5d3099e027460c803a803b334c628823f19fd006620288c680130024021801d0066033c04d819f08762c1403140098012010c00c802f02fe149404f807880130064004891f005e011c05d83d1143200741a084eb006e006400483d1143213ac0238341005e278400e83c1019603440368e8b03aa319a01bc0cf18a5002601b801900120f4449084eb0c1a010c00e802f008a03bc47083c10866024465a82a1123900de00c800907a22484275802f120e00dc4708433012209f437e867f1b0a23ca01bc043003a1104067873f080215341e684e2801300240d88036808f010c00e804582fe033c2208033033d00de1e88019005e278c2758ba3079a277a004c043003200bc1e8804501a6287c54886ff0dfa193c373859f0012285c01b895f0122295201bc01907a213041ea8f6b1429002600c83d1008a287c685802f01a6010c01b8a150382072c027855301de0f540044037803200bc1e8895f006e0a82022c1b115561bf42cf8043003200bc0238019005e0c54022404782fe04b403c404595561c0438e801d017a13ac4298c351b82149c15380cf013602d413a8034808700740198043019e026c01a83cd03cd010e01780470032010c4f3890d0606262a021c02f00320114023802f0032010c0738980808f00cc00c801d005e011c067809b068a067c01a81730a9a2c12023c019008e0bdc02482f911f9012600c82f7134d011e00c802f0a4a011c17c82fd00320f4421881b11de6178c33489a2808f13bc00c83d1008e247c49080e5123e10c42778be4808f006401780459de21492021c019005e0d12019c0d9005f00bc2b4801d006600740178331066e0f4402480430a8e033c04d8ca10069010e0178337003a0f34025804503520cc427580cf00e232840218034805f))) (q (ReplayFast.packedGroup 5 0xd9c19b8329001a0fdc18681dd00520b640c2400d81d2040c0ee82d90051002e00080d50109000e01681ed005e00b4009836706c20d94007800d0012095412b801104ea000c0f2801708d60e6420681f30685000e020800f001a002c19b832905560784019807300060b6405c81dc8067081c29d81d2805f00b400981bb17660cd40f28e1f08d600347028399087a05da016c02f002609d4019801106ce0d94016803d03261614004825704aa01b401f8335066e004407c8099003e0864633403f807a0b9400080c900e900ce0088275005a04cc01e829b05ca11f4019403d838e004a019cdff04ea051401680f100d100be03d8aa71c9e2b8c1e2803d006e004c1b383350002032400d4023804605d40dd857b004200bc07780ec805f00040f1857b004600bc01d833901320c0400e402b8d8e0022011c1e302ea00042bd802101d6006a010c32b15c500760118021003a014c0158433014200fa015c02300420074029803302fe2c0c19c802a8067008c01f8023008a014c4c6802b00420074047832d0bf601aa010c0450046014c0da808f004210c427780930dfa028c05280a70d9e019403183b70a36013a011c023006624c2026c601086e0554394874d1dc900ce27580450066023c5718023002223dc25d8cb88067004c01984eb008a023c01188f7097a1c8433f8d85066a0002025c0011d0e0fd401d40339262008e022808f00120014011804b125a0284019404b81560112011c04509d600cc02584310d8e0e1405080231272365437e87010d9e01341da4023808a06d40118938809713ac025403389d60114571808f0065013e1c2809680670114019801111ce3294022801119520b3c026c1b50c1a13ec38e80c30182149c25e805f09720baa025cebb0dfa1b3c1db83850d8d0116043804b00b201340228137009e022404184590dfa167c0488152809f0134022804b00b210a4044404d809a02d421d80890022012c02c808715c6024427584331969013602580590112044c043404b810e0224306804b000201e402780b50aba139c218804d008a165478f84ae809b022402780b50862021c2738079002210f40268df8809f022419c8edf009d013625d809c80970cd40094001809601fc0a880010226013405f81bf13e90136009832d009a032c000807f02a2012c071817a809b012c03f8001006710cc4fa400180fe0544000804d0026012c7128efb006604d4196807680ff004c0258081009a01fc19c832b00660b0c03b4081802602a4040809b067202fa040c0a90026020419c898b0152004c04083390096243406288c88103004c02583610022020457184eb1932) (q (ReplayFast.packedGroup 4 0x1bfc327801d00120234000800b00de06445258023023e006404a8016800700ac1948001065a0d84010802d07ea0fc41f58f43001a3ccc00880030076082c0218016801b004418d82b30019001600280310066020c00f801509d200dc0074015800a24c40028033001202cc02e8001065200a4045805d00020cdc5198a0b1456045400a401f800a007a00ac349026a00e2002c01d006600b40178015007a26f4004832d000900f6303807d09760c2401f80af008e0a0407b803c807f0c2425d860700ba0184602800100de264418589fc802b0054028806700ba00f619b8000805f00f4028806700c20c24017403d8bfe13a401f84bb061200bc0a5806100b6156c2aa80cf007a02ba01fc4e9009a027a01ec1170abe140c27f850104e500964b9801f004a13a40074033805a238c016805500ae259c4a38c0512d900be1b0806e805b0cac015c009000b0014014c0030b81008e03782470022000c6e08d6b1ba212343488376802f019c274814f009201c2007c0110006307c2f94003800600ac00240038012095c0098003002209d4177836106ce03d40078aa715c600842b78335014203b4011804b0c160ea41f3400f800609d41fa82ef00260d84008800d81ae0072001c02d03da002412a8257002600bc0018e1f1c3611a423583651766) (ReplayFast.packedGroup 2 0x2600ac010832900020c6c1b0803500160072000c00300560ca4000832d06c20014016800907e60fb47a189691766001a004c00300560ca4000832d06c20014016801b0012387c013800d08460fdc1ea801d001601bc0c8802301ee009400c80610a51003604680dd08ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20816 : (runProg 6 (evenMask 217) (s20816,get4 s20816 0) p20816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4250 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u84 84),Z5655,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2300,(R Z6748 u68 68),Z2300,Z2300⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z237 65),(R Z4704 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1283,Z6031,Z1283,Z1283⟩,⟨(R u113 Z2537 113),Z6945,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨(R Z483 u42 42),(R (R Z4962 u76 76) u112 112),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1410,(R Z6222 u116 116),Z1410,Z1410⟩,⟨(R u63 Z2811 63),(R Z7171 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3761⟩,⟨⟨(R u15 Z731 15),(R Z5224 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),(R Z6556 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3080,Z7430,Z3080,Z3080⟩,Z4004⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4364 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1025 22),Z5751,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2347,(R Z6781 u68 68),Z2347,Z2347⟩,Z3320⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4747 u76 76) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1314 u30 30),Z6080,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u113 Z2576 113),(R Z6997 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3593⟩,⟨⟨Z576,(R Z5009 u76 76),Z576,Z576⟩,⟨(R u94 Z1481 94),(R Z6260 u99 99),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2860,(R Z7199 u116 116),Z2860,Z2860⟩,Z3827⟩,⟨⟨(R u79 Z754 79),(R (R Z5264 u84 84) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1931 38),(R (R Z6591 u99 99) u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z3152 127),Z7576,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4498 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1095 22),(R Z5918 u99 99),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2393 106),(R Z6861 u68 68),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3399⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4783 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1334,(R Z6132 u98 98),Z1334,Z1334⟩,⟨Z2700,Z7040,Z2700,Z2700⟩,Z3642⟩,⟨⟨(R u79 Z645 79),(R Z5065 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z6316 u99 99),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2940 113),(R Z7253 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩,⟨⟨Z811,(R Z5311 u84 84),Z811,Z811⟩,⟨(R Z2001 u40 40),(R Z6664 u116 116),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3203 u30 30),(R Z7650 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩,Z4130⟩⟩,⟨⟨⟨Z158,Z4550,Z158,Z158⟩,⟨(R u88 Z1228 88),(R (R Z5996 u68 68) u99 99),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u49 Z2515 49),Z6909,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨(R u65 Z440 65),(R Z4910 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z6184,Z1392,Z1392⟩,⟨(R u38 Z2761 38),Z7106,(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3701⟩,⟨⟨(R Z695 u30 30),(R Z5146 u124 124),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6464,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R Z2989 u42 42),(R Z7298 u99 99),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3902⟩,⟨⟨Z910,(R Z5538 u112 112),Z910,Z910⟩,⟨(R Z2108 u42 42),(R Z6713 u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3237 63),(R Z7747 u98 98),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5703 u112 112) u124 124),Z969,Z969⟩,⟨Z2317,(R (R Z6754 u68 68) u98 98),Z2317,Z2317⟩,(R u63 Z3270 63)⟩,⟨⟨(R u38 Z256 38),(R Z4712 u112 112),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1288,Z6040,Z1288,Z1288⟩,⟨(R u49 Z2542 49),Z6967,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3542⟩,⟨⟨Z502,(R (R Z4975 u76 76) u112 112),Z502,Z502⟩,⟨Z1414,Z6230,Z1414,Z1414⟩,⟨(R u63 Z2821 63),Z7176,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3765⟩,⟨⟨(R u15 Z736 15),(R Z5232 u84 84),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u38 Z1874 38),(R Z6562 u98 98),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z3094 u44 44),(R (R Z7450 u98 98) u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4028 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4392,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1032 22),(R Z5832 u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2352,(R (R Z6808 u68 68) u98 98),Z2352,Z2352⟩,Z3327⟩,⟨⟨(R u15 Z314 15),(R Z4751 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1318,(R Z6091 u116 116),Z1318,Z1318⟩,⟨(R u49 Z2596 49),(R Z7007 u99 99),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3614⟩,⟨⟨(R Z589 u44 44),(R Z5033 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 Z1527 94),Z6280,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7218 u99 99),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u15 Z761 15),(R (R Z5288 u84 84) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 Z1941 38),(R Z6599 u99 99),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z3164 127),(R Z7591 u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4512,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R Z5960 u68 68),Z1148,Z1148⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6886,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨(R u88 Z382 88),(R Z4824 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,Z6147,Z1364,Z1364⟩,⟨(R u49 Z2719 49),Z7049,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3651⟩,⟨⟨(R u79 Z657 79),(R Z5070 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6346,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2952 113),(R Z7263 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5451,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2029 u99 99),(R Z6692 u116 116),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u94 Z3213 94),Z7665,(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4142⟩⟩,⟨⟨⟨Z194,(R Z4636 u112 112),Z194,Z194⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6007 u68 68),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u113 Z2525 113),Z6916,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3464⟩,⟨⟨(R u65 Z450 65),(R Z4920 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1397,(R Z6195 u98 98),Z1397,Z1397⟩,⟨(R u22 Z2768 22),Z7116,(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3722⟩,⟨⟨(R u94 Z705 94),Z5186,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1659,Z6485,Z1659,Z1659⟩,⟨(R u106 Z3010 106),(R Z7340 u116 116),(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z3950 u107 107)⟩,⟨⟨(R Z914 u84 84),(R Z5574 u107 107),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6718 u68 68),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u63 Z3244 63),(R (R Z7767 u98 98) u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4200 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4328,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R Z5730 u124 124),Z978,Z978⟩,⟨Z2329,(R Z6762 u68 68),Z2329,Z2329⟩,(R u63 Z3274 63)⟩,⟨⟨(R u38 (R u22 Z267 22) 38),(R Z4720 u112 112),(R u38 (R u22 Z267 22) 38),(R u38 (R u22 Z267 22) 38)⟩,⟨Z1296,(R Z6062 u98 98),Z1296,Z1296⟩,⟨(R u49 Z2546 49),(R Z6972 u98 98),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3561⟩,⟨⟨(R u15 Z513 15),(R (R Z4987 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6236,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u127 Z2837 127),Z7184,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3774⟩,⟨⟨(R u79 Z743 79),(R (R Z5245 u84 84) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,(R Z6567 u98 98),Z1897,Z1897⟩,⟨Z3124,Z7484,Z3124,Z3124⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4412,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1070 u86 86),(R (R Z5853 u107 107) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u38 Z2362 38),(R Z6825 u68 68),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3355⟩,⟨⟨(R u15 Z320 15),Z4765,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1322,Z6098,Z1322,Z1322⟩,⟨(R u113 Z2633 113),Z7015,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1533 94),Z6290,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7228 u98 98),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3848⟩,⟨⟨(R u15 Z765 15),(R (R Z5300 u84 84) u107 107),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6616,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z3182,(R Z7604 u99 99),Z3182,Z3182⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4534,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1158 88),(R Z5970 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6898 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3436⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4879 u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1376,Z6163,Z1376,Z1376⟩,⟨(R u113 Z2733 113),Z7070,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3675⟩,⟨⟨Z671,(R Z5109 u107 107),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6428,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2958 113),Z7270,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5504 u112 112) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6700,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u94 Z3219 94),(R Z7685 u116 116),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4160⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4676 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1247,(R Z6016 u68 68),Z1247,Z1247⟩,⟨(R u113 Z2529 113),(R Z6929 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3489⟩,⟨⟨Z460,(R (R Z4925 u76 76) u84 84),Z460,Z460⟩,⟨Z1402,(R Z6200 u99 99),Z1402,Z1402⟩,⟨(R Z2800 u102 102),(R Z7136 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3737⟩,⟨⟨(R u94 Z714 94),Z5191,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6535 u98 98) u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z3023 63),Z7375,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z3976 u76 76)⟩,⟨⟨Z923,(R Z5584 u124 124),Z923,Z923⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6727 u68 68),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3253 127),(R Z7812 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4212 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4356 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R Z5747 u112 112),Z985,Z985⟩,⟨Z2342,(R (R Z6769 u68 68) u98 98),Z2342,Z2342⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R Z295 u102 102),(R (R Z4734 u76 76) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1303,(R Z6068 u99 99),Z1303,Z1303⟩,⟨(R u49 Z2550 49),Z6980,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3577⟩,⟨⟨(R u79 Z550 79),(R Z4999 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1471 u30 30),Z6248,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 Z2850 127),Z7190,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨(R u79 Z748 79),(R (R Z5256 u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1922 u102 102),(R Z6579 u99 99),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z3136 63),Z7488,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4472,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,(R Z5870 u112 112),Z1075,Z1075⟩,⟨(R Z2371 u42 42),(R (R Z6840 u68 68) u98 98),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3393⟩,⟨⟨(R u79 Z343 79),(R Z4773 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1327 94),Z6106,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2658,(R Z7034 u116 116),Z2658,Z2658⟩,Z3633⟩,⟨⟨(R u15 Z631 15),(R (R Z5056 u76 76) u124 124),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1542 94),(R Z6310 u98 98),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2921 49),(R Z7235 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),(R (R Z5307 u84 84) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6626,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R Z3199 u30 30),Z7632,(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨Z146,(R Z4540 u112 112),Z146,Z146⟩,⟨Z1181,(R (R Z5991 u68 68) u98 98),Z1181,Z1181⟩,⟨(R Z2478 u40 40),Z6904,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3452⟩,⟨⟨(R u1 Z415 1),(R (R Z4899 u112 112) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1387,Z6170,Z1387,Z1387⟩,⟨(R u113 Z2744 113),Z7095,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3684⟩,⟨⟨Z689,Z5114,Z689,Z689⟩,⟨(R (R Z1627 u24 24) u30 30),Z6446,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2972,(R Z7290 u116 116),Z2972,Z2972⟩,Z3885⟩,⟨⟨(R u22 Z877 22),Z5510,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z2096,(R Z6707 u116 116),Z2096,Z2096⟩,⟨(R u63 Z3232 63),(R (R Z7735 u98 98) u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4688 u107 107) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1261,(R Z6023 u68 68),Z1261,Z1261⟩,⟨(R u113 Z2533 113),(R Z6937 u99 99),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3498⟩,⟨⟨Z473,(R (R Z4934 u76 76) u84 84),Z473,Z473⟩,⟨Z1406,Z6211,Z1406,Z1406⟩,⟨(R (R Z2804 u86 86) u102 102),Z7151,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3756⟩,⟨⟨(R u15 Z726 15),(R (R Z5218 u84 84) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1782,(R Z6540 u98 98),Z1782,Z1782⟩,⟨(R u127 Z3057 127),(R Z7413 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3990⟩,⟨⟨Z940,Z5605,Z940,Z940⟩,⟨(R Z2211 u44 44),(R Z6731 u68 68),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3260 127),(R Z7849 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R (R Z4238 u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4252 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z965 u84 84),Z5660,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2302,(R Z6749 u68 68),Z2302,Z2302⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z238 65),Z4706,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1285,Z6032,Z1285,Z1285⟩,⟨(R u113 Z2538 113),Z6959,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R Z484 u42 42),(R Z4963 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1411,(R Z6224 u116 116),Z1411,Z1411⟩,⟨(R u63 Z2814 63),Z7172,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u15 Z732 15),(R Z5227 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R (R Z6558 u98 98) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3082,(R Z7431 u116 116),Z3082,Z3082⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4366,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1026 22),(R Z5752 u124 124),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2348,(R Z6789 u68 68),Z2348,Z2348⟩,Z3321⟩,⟨⟨Z300,(R Z4748 u76 76),Z300,Z300⟩,⟨(R u94 Z1315 94),Z6087,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6998 u98 98) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3595⟩,⟨⟨Z579,(R (R Z5010 u76 76) u124 124),Z579,Z579⟩,⟨(R u94 Z1482 94),Z6264,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2880 u40 40),Z7201,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3828⟩,⟨⟨(R u79 Z757 79),(R Z5265 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1932 38),(R Z6594 u99 99),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z3153 127),Z7577,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4500 u112 112),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5955 u68 68),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6878 u68 68) u116 116),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3412⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4814,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1338,(R Z6135 u99 99),Z1338,Z1338⟩,⟨(R u49 Z2701 49),Z7041,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3644⟩,⟨⟨(R u79 Z646 79),(R (R Z5067 u84 84) u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z6336,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2943 113),(R (R Z7254 u98 98) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5312 u84 84) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),Z6667,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3208,(R Z7651 u98 98),Z3208,Z3208⟩,Z4132⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4552,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5998 u68 68),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u49 Z2516 49),Z6913,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3460⟩,⟨⟨(R u65 Z446 65),(R (R Z4917 u76 76) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z6186,Z1393,Z1393⟩,⟨(R u22 Z2762 22),(R Z7108 u98 98),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3703⟩,⟨⟨(R Z696 u30 30),Z5147,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1645 94),Z6472,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2990 u42 42),(R Z7304 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3915⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5539,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u106 Z2115 106),(R Z6714 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3238 63),(R (R Z7763 u98 98) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R Z5704 u112 112),Z972,Z972⟩,⟨Z2318,(R Z6756 u68 68),Z2318,Z2318⟩,(R u63 Z3271 63)⟩,⟨⟨(R u22 Z261 22),(R (R Z4714 u112 112) u124 124),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1290,Z6052,Z1290,Z1290⟩,⟨(R u49 Z2543 49),(R Z6968 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3553⟩,⟨⟨(R u106 Z503 106),(R Z4976 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1421,Z6231,Z1421,Z1421⟩,⟨(R u63 Z2826 63),(R Z7178 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u15 Z739 15),(R Z5234 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u38 Z1879 38),(R Z6563 u98 98),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3095 u44 44),(R Z7451 u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4404,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R Z5834 u112 112),Z1063,Z1063⟩,⟨(R u38 Z2356 38),(R (R Z6815 u68 68) u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3328⟩,⟨⟨(R u15 Z315 15),Z4754,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u94 Z1319 94),(R Z6092 u116 116),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u49 Z2597 49),Z7012,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R Z590 u44 44),(R (R Z5034 u76 76) u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 Z1529 94),(R Z6282 u116 116),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7223,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u15 Z762 15),(R (R Z5290 u84 84) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1942 38),(R Z6600 u99 99),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z3166 127),(R Z7593 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4522,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R Z5962 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6889,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3432⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4825,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1366,Z6155,Z1366,Z1366⟩,⟨(R u113 Z2727 113),Z7051,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R (R Z5071 u84 84) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6404,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2953 113),(R Z7264 u99 99),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5462 u124 124),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6695,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3214,(R Z7682 u116 116),Z3214,Z3214⟩,Z4144⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4644 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6008 u68 68),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u113 Z2526 113),Z6917,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3465⟩,⟨⟨(R u65 Z452 65),(R (R Z4922 u76 76) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R Z6196 u98 98),Z1399,Z1399⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z7129 u98 98),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩,Z3724⟩,⟨⟨(R u94 Z707 94),(R Z5187 u112 112),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z3013 u124 124),Z7341,(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z3954⟩,⟨⟨(R Z915 u86 86),(R Z5581 u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6719 u68 68),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u63 Z3247 63),(R Z7768 u98 98),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4204 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4346 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5731,Z979,Z979⟩,⟨Z2330,(R Z6763 u68 68),Z2330,Z2330⟩,(R u127 Z3292 127)⟩,⟨⟨Z275,(R Z4724 u124 124),Z275,Z275⟩,⟨Z1297,(R Z6063 u98 98),Z1297,Z1297⟩,⟨(R u49 Z2547 49),Z6974,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3564⟩,⟨⟨(R u15 Z518 15),(R (R Z4989 u76 76) u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6242,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u127 Z2840 127),(R Z7185 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3793⟩,⟨⟨(R u79 Z744 79),(R Z5247 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1918 u102 102),(R Z6568 u98 98),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3125 63),Z7485,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4420,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),(R (R Z5859 u107 107) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u38 Z2363 38),(R (R Z6826 u68 68) u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3357⟩,⟨⟨(R u79 Z334 79),(R Z4766 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1323,Z6099,Z1323,Z1323⟩,⟨(R u113 Z2635 113),(R Z7031 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3619⟩,⟨⟨(R u15 Z620 15),(R (R Z5053 u76 76) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 Z1536 94),Z6292,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7230,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3854⟩,⟨⟨(R u15 Z766 15),(R (R Z5302 u84 84) u107 107),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6620 u116 116),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z3188,Z7611,Z3188,Z3188⟩,(R (R Z4106 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4536,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5980 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6899,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3437⟩,⟨⟨Z406,(R (R Z4890 u107 107) u112 112),Z406,Z406⟩,⟨Z1377,Z6164,Z1377,Z1377⟩,⟨(R u113 Z2738 113),(R Z7079 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3677⟩,⟨⟨Z678,(R Z5111 u112 112),Z678,Z678⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6436,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2965,(R Z7287 u116 116),Z2965,Z2965⟩,Z3881⟩,⟨⟨Z864,(R Z5506 u124 124),Z864,Z864⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6702 u116 116),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u94 Z3221 94),(R Z7686 u116 116),(R u94 Z3221 94),(R u94 Z3221 94)⟩,(R Z4168 u107 107)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4678 u107 107) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,(R (R Z6019 u68 68) u116 116),Z1248,Z1248⟩,⟨(R u113 Z2530 113),Z6930,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3493⟩,⟨⟨Z465,(R (R Z4926 u76 76) u84 84),Z465,Z465⟩,⟨Z1403,Z6202,Z1403,Z1403⟩,⟨(R Z2801 u86 86),(R Z7144 u99 99),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨(R u94 Z716 94),(R Z5192 u124 124),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6536 u98 98) u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z3024 63),(R Z7392 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3978⟩,⟨⟨Z924,Z5585,Z924,Z924⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R Z6728 u68 68) u116 116),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u127 Z3254 127),Z7813,(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4222 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4358,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R (R Z5748 u112 112) u124 124),Z986,Z986⟩,⟨Z2343,(R Z6775 u68 68),Z2343,Z2343⟩,Z3317⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4737 u76 76),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1304,Z6071,Z1304,Z1304⟩,⟨(R u49 Z2551 49),Z6981,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩,⟨⟨(R u79 Z555 79),(R Z5004 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1478 94),(R Z6254 u98 98),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u127 Z2852 127),(R Z7192 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3820⟩,⟨⟨(R u79 Z749 79),(R Z5257 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1923,(R Z6580 u99 99),Z1923,Z1923⟩,⟨(R u63 Z3138 63),(R Z7568 u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4054 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4482,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1082 22),(R (R Z5871 u112 112) u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u106 Z2380 106),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3394⟩,⟨⟨(R u79 Z346 79),(R (R Z4780 u84 84) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1329,Z6124,Z1329,Z1329⟩,⟨Z2665,(R Z7035 u116 116),Z2665,Z2665⟩,Z3637⟩,⟨⟨(R u15 Z632 15),(R Z5058 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u94 Z1545 94),(R Z6311 u98 98),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2926 49),Z7236,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3863⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z6627,Z1977,Z1977⟩,⟨(R Z3200 u30 30),(R Z7644 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨Z149,Z4542,Z149,Z149⟩,⟨(R u88 Z1216 88),(R (R Z5992 u68 68) u98 98),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6905,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3454⟩,⟨⟨(R u1 Z426 1),(R Z4900 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z6172,Z1388,Z1388⟩,⟨(R u113 Z2745 113),(R Z7097 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩,⟨⟨(R Z692 u30 30),Z5140,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6455 u98 98),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2976,(R Z7291 u116 116),Z2976,Z2976⟩,Z3894⟩,⟨⟨(R u22 Z881 22),Z5529,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z2104 u42 42),(R Z6708 u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7744 u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4692 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1262,(R Z6024 u68 68),Z1262,Z1262⟩,⟨(R u113 Z2534 113),Z6938,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3505⟩,⟨⟨Z476,(R (R (R Z4935 u76 76) u84 84) u124 124),Z476,Z476⟩,⟨Z1407,Z6212,Z1407,Z1407⟩,⟨(R (R Z2805 u86 86) u102 102),Z7168,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3758⟩,⟨⟨(R u15 Z727 15),(R Z5221 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z6547 u98 98),Z1783,Z1783⟩,⟨(R u127 Z3062 127),Z7419,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3994⟩,⟨⟨Z941,(R Z5606 u124 124),Z941,Z941⟩,⟨(R Z2212 u44 44),(R Z6735 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),(R Z7852 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4314,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z966 u84 84),(R Z5661 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2314,(R Z6751 u68 68),Z2314,Z2314⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1286,Z6036,Z1286,Z1286⟩,⟨(R u113 Z2540 113),(R Z6961 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R Z485 u42 42),(R (R Z4964 u76 76) u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1412,Z6226,Z1412,Z1412⟩,⟨(R u63 Z2815 63),Z7173,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u15 Z733 15),(R Z5230 u84 84),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1871,(R (R Z6559 u98 98) u116 116),Z1871,Z1871⟩,⟨Z3086,Z7432,Z3086,Z3086⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4368,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1027 22),(R (R Z5824 u107 107) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u38 Z2350 38),(R (R Z6790 u68 68) u116 116),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3324⟩,⟨⟨(R u15 Z308 15),(R (R Z4749 u76 76) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1316,Z6088,Z1316,Z1316⟩,⟨Z2594,(R Z6999 u98 98),Z2594,Z2594⟩,Z3596⟩,⟨⟨(R Z587 u44 44),(R Z5011 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 Z1483 94),Z6272,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2881 u24 24),Z7215,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3829⟩,⟨⟨(R u15 Z759 15),(R (R Z5266 u84 84) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1933 38),(R Z6595 u99 99),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z3154 127),(R (R Z7588 u98 98) u99 99),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4508 u124 124),Z88,Z88⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5956 u68 68),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2401,(R (R Z6881 u68 68) u116 116),Z2401,Z2401⟩,Z3417⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4822 u112 112),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1341,(R Z6136 u99 99),Z1341,Z1341⟩,⟨(R u49 Z2706 49),(R Z7043 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3647⟩,⟨⟨(R u79 Z647 79),(R Z5068 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R Z6340 u116 116),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2946 113),(R Z7255 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5418,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2006 104),Z6668,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u94 Z3210 94),(R Z7658 u99 99),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4136⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4628 u107 107),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z6000 u68 68),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u49 Z2517 49),(R Z6914 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3462⟩,⟨⟨(R u65 Z447 65),(R Z4918 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z6188,Z1394,Z1394⟩,⟨(R u38 (R u22 Z2763 22) 38),Z7114,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩,Z3716⟩,⟨⟨(R Z697 u30 30),(R Z5168 u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z6479,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u106 Z2997 106),Z7305,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3918⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z5540 u124 124),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u106 Z2116 106),(R Z6715 u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3241 63),(R Z7764 u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4324,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R Z5705 u124 124),Z973,Z973⟩,⟨Z2319,(R Z6760 u68 68),Z2319,Z2319⟩,(R u63 Z3272 63)⟩,⟨⟨(R u38 Z262 38),(R (R Z4716 u112 112) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1291,Z6055,Z1291,Z1291⟩,⟨(R u49 Z2544 49),Z6969,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3559⟩,⟨⟨(R u106 Z504 106),(R Z4978 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6232,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2829,(R Z7179 u99 99),Z2829,Z2829⟩,Z3771⟩,⟨⟨(R u15 Z741 15),(R Z5236 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R Z6564 u98 98),Z1886,Z1886⟩,⟨(R Z3096 u44 44),(R Z7459 u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4033 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4406 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,(R Z5835 u124 124),Z1064,Z1064⟩,⟨(R u38 Z2357 38),(R Z6817 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3351⟩,⟨⟨(R u15 Z317 15),Z4757,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u94 Z1320 94),Z6095,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u49 Z2598 49),(R Z7013 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3616⟩,⟨⟨(R Z591 u44 44),(R (R Z5046 u76 76) u107 107),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u94 Z1530 94),Z6286,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u88 Z2889 88),Z7225,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3842⟩,⟨⟨(R u15 Z763 15),(R Z5291 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1943 38),Z6607,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3175,(R (R Z7594 u98 98) u116 116),Z3175,Z3175⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4524,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R Z5964 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6891 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3433⟩,⟨⟨(R u88 Z393 88),(R Z4855 u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,Z6156,Z1369,Z1369⟩,⟨(R u113 Z2731 113),Z7052,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3671⟩,⟨⟨(R u79 Z660 79),(R Z5072 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6412 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2955 113),Z7268,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5486 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6696,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u94 Z3216 94),Z7683,(R u94 Z3216 94),(R u94 Z3216 94)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4646,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z6014 u68 68),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u113 Z2527 113),Z6920,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3467⟩,⟨⟨Z455,(R (R Z4923 u76 76) u84 84),Z455,Z455⟩,⟨Z1400,(R Z6198 u99 99),Z1400,Z1400⟩,⟨(R u22 Z2771 22),(R Z7133 u98 98),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3733⟩,⟨⟨(R u94 Z711 94),(R (R Z5188 u112 112) u124 124),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6492,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3018,(R Z7354 u98 98),Z3018,Z3018⟩,(R Z3959 u112 112)⟩,⟨⟨Z917,(R (R Z5582 u112 112) u124 124),Z917,Z917⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z6721 u68 68) u98 98),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3249 127),(R Z7772 u99 99),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4206 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4348 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R Z5740 u107 107),Z980,Z980⟩,⟨Z2338,(R Z6764 u68 68),Z2338,Z2338⟩,(R u127 Z3294 127)⟩,⟨⟨Z284,(R Z4732 u124 124),Z284,Z284⟩,⟨Z1298,(R Z6064 u98 98),Z1298,Z1298⟩,⟨(R u49 Z2548 49),Z6978,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3566⟩,⟨⟨(R u15 Z519 15),(R Z4991 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6244,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u127 Z2841 127),Z7186,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R u79 Z746 79),(R (R Z5254 u84 84) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1919 u102 102),(R Z6570 u99 99),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3127 63),(R Z7486 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4448 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z5863 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2364,(R Z6827 u68 68),Z2364,Z2364⟩,Z3359⟩,⟨⟨(R u79 Z335 79),Z4767,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1325 94),Z6100,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z7032,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3620⟩,⟨⟨(R u15 Z621 15),(R (R Z5054 u76 76) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1538 94),Z6298,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2912,Z7232,Z2912,Z2912⟩,Z3858⟩,⟨⟨(R u15 Z767 15),(R (R Z5303 u84 84) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u38 Z1947 38) u40 40),Z6623,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z3194,Z7629,Z3194,Z3194⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4537 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R Z5984 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6900,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3439⟩,⟨⟨(R u1 Z411 1),(R Z4894 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z6166,Z1381,Z1381⟩,⟨(R u113 Z2739 113),Z7080,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3680⟩,⟨⟨Z682,Z5112,Z682,Z682⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6442,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2966,Z7288,Z2966,Z2966⟩,Z3882⟩,⟨⟨(R u22 Z875 22),Z5507,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z2083,(R Z6703 u116 116),Z2083,Z2083⟩,⟨(R u94 Z3223 94),Z7687,(R u94 Z3223 94),(R u94 Z3223 94)⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4680 u107 107) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,(R (R Z6020 u68 68) u116 116),Z1259,Z1259⟩,⟨(R u113 Z2531 113),Z6934,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3495⟩,⟨⟨Z470,(R (R Z4929 u76 76) u84 84),Z470,Z470⟩,⟨Z1404,Z6204,Z1404,Z1404⟩,⟨(R (R Z2802 u86 86) u102 102),Z7148,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3741⟩,⟨⟨(R u94 Z717 94),(R Z5208 u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6537 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z3025 63),(R Z7395 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3980⟩,⟨⟨Z925,(R Z5586 u124 124),Z925,Z925⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z6729 u68 68),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u127 Z3256 127),(R Z7815 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4231 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4360,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,(R Z5749 u112 112),Z990,Z990⟩,⟨Z2344,(R (R Z6776 u68 68) u116 116),Z2344,Z2344⟩,Z3318⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4740 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1308,Z6072,Z1308,Z1308⟩,⟨(R u113 Z2572 113),(R Z6993 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3589⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5007 u76 76),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u94 Z1479 94),(R Z6255 u98 98),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2855,(R Z7193 u99 99),Z2855,Z2855⟩,Z3823⟩,⟨⟨(R u79 Z750 79),(R Z5260 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1929 38),(R Z6587 u99 99),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z3140 63),Z7574,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4056 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4494,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1083 22),(R Z5872 u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2381 106),(R (R Z6846 u68 68) u98 98),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3395⟩,⟨⟨Z353,(R Z4781 u84 84),Z353,Z353⟩,⟨(R u94 Z1331 94),(R Z6130 u98 98),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2670 u36 36),Z7036,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3639⟩,⟨⟨(R u15 Z634 15),(R Z5059 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z6312 u98 98),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2930 49),Z7237,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3864⟩,⟨⟨(R u79 Z792 79),(R (R Z5309 u84 84) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1996,Z6660,Z1996,Z1996⟩,⟨(R Z3201 u30 30),(R Z7648 u98 98),(R Z3201 u30 30),(R Z3201 u30 30)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z152,Z4544,Z152,Z152⟩,⟨(R u88 Z1217 88),(R (R Z5994 u68 68) u99 99),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u49 Z2509 49),(R Z6907 u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3455⟩,⟨⟨(R u65 Z434 65),(R (R Z4904 u76 76) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,Z6174,Z1389,Z1389⟩,⟨Z2750,(R Z7098 u99 99),Z2750,Z2750⟩,Z3697⟩,⟨⟨Z693,(R Z5144 u112 112),Z693,Z693⟩,⟨(R Z1629 u30 30),(R Z6456 u98 98),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2978,Z7292,Z2978,Z2978⟩,Z3895⟩,⟨⟨(R u22 Z882 22),(R Z5530 u124 124),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R Z2105 u42 42),Z6710,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3234 63),(R (R Z7745 u98 98) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4694 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1264,(R Z6027 u68 68),Z1264,Z1264⟩,⟨(R u113 Z2535 113),Z6942,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3506⟩,⟨⟨(R Z481 u42 42),(R (R Z4936 u76 76) u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1408,Z6218,Z1408,Z1408⟩,⟨Z2806,Z7169,Z2806,Z2806⟩,Z3759⟩,⟨⟨(R u15 Z728 15),(R Z5222 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z6548 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z3068 u107 107) u124 124),Z7422,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,Z3996⟩,⟨⟨Z960,(R (R Z5639 u107 107) u112 112),Z960,Z960⟩,⟨(R Z2214 u44 44),(R Z6736 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3263 127),(R (R Z4246 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u84 84),Z5684,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2316,(R Z6752 u68 68),Z2316,Z2316⟩,(R u63 Z3269 63)⟩,⟨⟨Z247,(R Z4710 u112 112),Z247,Z247⟩,⟨Z1287,Z6038,Z1287,Z1287⟩,⟨Z2541,Z6963,Z2541,Z2541⟩,Z3540⟩,⟨⟨(R u106 Z492 106),(R Z4968 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1413,Z6228,Z1413,Z1413⟩,⟨(R u63 Z2820 63),Z7175,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3764⟩,⟨⟨(R u15 Z735 15),(R (R Z5231 u84 84) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1873 38),(R (R Z6560 u98 98) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3093,Z7433,Z3093,Z3093⟩,Z4018⟩⟩,⟨⟨⟨Z35,Z4380,Z35,Z35⟩,⟨(R u22 Z1031 22),(R Z5828 u112 112),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2351,(R Z6791 u68 68),Z2351,Z2351⟩,Z3325⟩,⟨⟨(R u15 Z309 15),(R Z4750 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1317,(R Z6090 u116 116),Z1317,Z1317⟩,⟨(R u49 Z2595 49),(R Z7000 u98 98),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3613⟩,⟨⟨(R Z588 u44 44),(R (R Z5032 u76 76) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1499,Z6278,Z1499,Z1499⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7217 u98 98),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u15 Z760 15),(R Z5267 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1934 38),(R Z6596 u99 99),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z3162 127),(R Z7589 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4510,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R Z5959 u68 68),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6884,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3418⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4823,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1363,Z6140,Z1363,Z1363⟩,⟨(R u49 Z2707 49),(R Z7044 u99 99),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3649⟩,⟨⟨(R u79 Z648 79),(R (R Z5069 u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6344,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2947 113),(R Z7256 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5429 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2007 104),(R Z6691 u116 116),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u94 Z3212 94),Z7663,(R u94 Z3212 94),(R u94 Z3212 94)⟩,Z4140⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4634 u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z6006 u68 68),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u49 Z2524 49),Z6915,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3463⟩,⟨⟨(R u65 Z449 65),(R (R Z4919 u76 76) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,(R Z6194 u98 98),Z1396,Z1396⟩,⟨(R u38 Z2767 38),(R Z7115 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3719⟩,⟨⟨(R u94 Z703 94),(R (R Z5179 u107 107) u112 112),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z6480,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u106 Z3008 106),(R Z7333 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3922⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5541,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2135 u107 107),(R Z6716 u68 68),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3243 63),(R (R Z7766 u98 98) u116 116),(R u63 Z3243 63),(R u63 Z3243 63)⟩,(R Z4198 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4326,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z974,(R Z5728 u112 112),Z974,Z974⟩,⟨Z2326,(R (R Z6761 u68 68) u116 116),Z2326,Z2326⟩,(R u63 Z3273 63)⟩,⟨⟨(R u38 (R u22 Z263 22) 38),(R Z4718 u112 112),(R u38 (R u22 Z263 22) 38),(R u38 (R u22 Z263 22) 38)⟩,⟨Z1292,Z6056,Z1292,Z1292⟩,⟨(R u49 Z2545 49),Z6970,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3560⟩,⟨⟨(R Z506 u76 76),(R Z4980 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1442 u84 84) u124 124),Z6234,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u127 Z2834 127),Z7180,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3773⟩,⟨⟨(R u79 Z742 79),(R (R Z5243 u84 84) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1891,(R Z6566 u98 98),Z1891,Z1891⟩,⟨(R Z3097 u44 44),Z7466,(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1065,Z5836,Z1065,Z1065⟩,⟨Z2358,(R (R Z6819 u68 68) u98 98),Z2358,Z2358⟩,Z3352⟩,⟨⟨(R u15 Z318 15),(R Z4764 u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u94 Z1321 94),Z6096,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u49 Z2608 49),Z7014,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3617⟩,⟨⟨Z618,(R (R Z5051 u76 76) u112 112),Z618,Z618⟩,⟨(R u94 Z1532 94),Z6288,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7226,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3847⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z1944 38),Z6615,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z3177,(R Z7596 u98 98),Z3177,Z3177⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4530 u107 107),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1156 88),(R Z5966 u68 68),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6893,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3434⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4857 u124 124),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1375,(R Z6160 u116 116),Z1375,Z1375⟩,⟨(R u113 Z2732 113),Z7067,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3672⟩,⟨⟨Z669,Z5104,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6416 u99 99),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2956 113),(R Z7269 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5503 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2066 104),Z6699,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u94 Z3218 94),Z7684,(R u94 Z3218 94),(R u94 Z3218 94)⟩,Z4148⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4648,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1236,(R Z6015 u68 68),Z1236,Z1236⟩,⟨(R u113 Z2528 113),(R Z6923 u99 99),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3488⟩,⟨⟨Z459,(R (R Z4924 u76 76) u84 84),Z459,Z459⟩,⟨Z1401,(R Z6199 u99 99),Z1401,Z1401⟩,⟨(R u38 (R u22 Z2773 22) 38),(R Z7135 u98 98),(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩,Z3735⟩,⟨⟨(R u94 Z713 94),(R Z5190 u124 124),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6534 u98 98) u99 99),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z3019 63),(R Z7368 u99 99),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3970⟩,⟨⟨Z922,(R Z5583 u112 112),Z922,Z922⟩,⟨(R u106 Z2168 106),(R Z6723 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3250 127),(R (R Z7794 u99 99) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4210 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4354 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z5744,Z984,Z984⟩,⟨Z2339,(R Z6767 u68 68),Z2339,Z2339⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z294 u86 86),(R Z4733 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1302,(R Z6067 u99 99),Z1302,Z1302⟩,⟨(R u49 Z2549 49),(R Z6979 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R u15 Z531 15),(R (R Z4998 u76 76) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,Z6246,Z1447,Z1447⟩,⟨(R u127 Z2847 127),Z7189,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3797⟩,⟨⟨(R u79 Z747 79),(R Z5255 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1920 u102 102),(R Z6572 u99 99),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3128 63),(R Z7487 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4470,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),(R (R Z5869 u112 112) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 Z2368 38),(R (R (R Z6839 u68 68) u98 98) u99 99),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3392⟩,⟨⟨(R u79 Z340 79),(R Z4770 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1326 94),Z6104,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2656,Z7033,Z2656,Z2656⟩,Z3632⟩,⟨⟨(R u15 Z622 15),(R Z5055 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1539 94),Z6304,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2920 49),Z7234,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3860⟩,⟨⟨(R u15 Z768 15),(R Z5306 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6624,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z3198,(R Z7631 u116 116),Z3198,Z3198⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4538 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R (R Z5990 u68 68) u98 98),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2477 u44 44),Z6901,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3445⟩,⟨⟨(R u1 Z414 1),(R Z4898 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,Z6168,Z1382,Z1382⟩,⟨(R u113 Z2743 113),Z7081,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3682⟩,⟨⟨Z684,(R Z5113 u124 124),Z684,Z684⟩,⟨Z1606,Z6444,Z1606,Z1606⟩,⟨Z2969,Z7289,Z2969,Z2969⟩,Z3883⟩,⟨⟨(R u22 Z876 22),Z5509,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z2095,(R Z6704 u116 116),Z2095,Z2095⟩,⟨Z3224,(R (R Z7733 u98 98) u99 99),Z3224,Z3224⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4684 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,(R Z6022 u68 68),Z1260,Z1260⟩,⟨(R u113 Z2532 113),(R Z6936 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3496⟩,⟨⟨Z471,(R (R (R Z4933 u76 76) u84 84) u112 112),Z471,Z471⟩,⟨Z1405,Z6210,Z1405,Z1405⟩,⟨(R (R Z2803 u86 86) u102 102),Z7150,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3742⟩,⟨⟨Z719,(R Z5214 u84 84),Z719,Z719⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z6539 u98 98),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u63 Z3037 63),Z7411,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3982 u84 84)⟩,⟨⟨Z926,Z5595,Z926,Z926⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6730 u68 68),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u127 Z3257 127),Z7817,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4236 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4362 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R Z5750 u124 124),Z1023,Z1023⟩,⟨Z2345,(R Z6777 u68 68),Z2345,Z2345⟩,Z3319⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4746 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1311 u30 30),Z6079,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u113 Z2574 113),(R Z6995 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3591⟩,⟨⟨Z567,(R (R Z5008 u76 76) u112 112),Z567,Z567⟩,⟨(R u94 Z1480 94),(R Z6256 u98 98),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2859,Z7198,Z2859,Z2859⟩,Z3826⟩,⟨⟨(R u79 Z751 79),(R (R Z5262 u84 84) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1930 38),(R Z6588 u99 99),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z3151 127),(R Z7575 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1086 22),Z5890,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2384,(R Z6859 u68 68),Z2384,Z2384⟩,Z3397⟩,⟨⟨(R Z374 u24 24),(R (R Z4782 u84 84) u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u94 Z1332 94),(R Z6131 u98 98),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R Z2671 u36 36),Z7038,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3641⟩,⟨⟨Z643,(R Z5062 u84 84),Z643,Z643⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z6314 u99 99),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2932 49),(R Z7249 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3866⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5310 u84 84) u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1998 u40 40),(R Z6663 u116 116),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3202 u30 30),(R (R Z7649 u98 98) u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z153,(R Z4548 u124 124),Z153,Z153⟩,⟨(R u88 Z1218 88),(R (R Z5995 u68 68) u99 99),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2511 49),(R Z6908 u99 99),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3456⟩,⟨⟨(R u65 Z437 65),(R Z4907 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,Z6182,Z1390,Z1390⟩,⟨Z2753,Z7105,Z2753,Z2753⟩,Z3699⟩,⟨⟨(R Z694 u30 30),Z5145,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6460 u99 99),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2980,Z7295,Z2980,Z2980⟩,(R Z3898 u76 76)⟩,⟨⟨Z888,Z5534,Z888,Z888⟩,⟨(R Z2107 u42 42),Z6711,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3235 63),(R Z7746 u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4696 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1282,(R Z6028 u68 68),Z1282,Z1282⟩,⟨(R u113 Z2536 113),(R Z6943 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R Z482 u42 42),(R Z4955 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1409,Z6220,Z1409,Z1409⟩,⟨(R u63 Z2808 63),(R Z7170 u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3760⟩,⟨⟨(R u15 Z730 15),(R Z5223 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1787 u36 36),(R Z6555 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z3073,(R Z7424 u98 98),Z3073,Z3073⟩,Z4002⟩,⟨⟨Z961,(R Z5647 u112 112),Z961,Z961⟩,⟨Z2295,(R Z6747 u68 68),Z2295,Z2295⟩,(R u63 Z3265 63),(R (R Z4248 u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20816 ok20816)
