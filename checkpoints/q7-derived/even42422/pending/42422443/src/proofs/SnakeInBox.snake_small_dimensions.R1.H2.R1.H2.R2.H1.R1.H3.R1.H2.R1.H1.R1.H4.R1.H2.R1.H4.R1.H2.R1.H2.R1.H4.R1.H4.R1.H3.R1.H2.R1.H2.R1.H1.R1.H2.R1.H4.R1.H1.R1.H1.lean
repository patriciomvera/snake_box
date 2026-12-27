import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s29359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 6936804531906789441586) (lf 90117)) (node (lf 1867944) (lf 100061195714584) (lf 1867944) (lf 1867944)) (node (lf 7047159889) (lf 1117010363385823316) (lf 7047159889) (lf 7047159889)) (node (lf 16175194343) (lf 7748515291257270468616) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 3342709) (lf 7748524331441874059332) (lf 9597722763)) (node (lf 59927477723179) (lf 8043708243428550230044) (lf 59927477723179) (lf 59927477723179)) (node (lf 1089988771729391762) (lf 105013292957716) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 7305757406889440149516) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1080943082922508304) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 105565330522156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 1044940129259290680) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419804) (lf 7969876226739257507860) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8043618171440365453450) (lf 927847086018904080) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 1116992771199516724) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8560118005998136262698) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3440975) (lf 7231970454783723536440) (lf 872488965)) (node (lf 100616656707719) (lf 131948912214040) (lf 100616656707719) (lf 100616656707719)) (node (lf 14698504331) (lf 107764958093380) (lf 14698504331) (lf 14698504331)) (node (lf 111225898279995991999184944) (lf 1098953083654373384) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 86321394720907) (lf 3539325) (lf 9002956971651933814852) (lf 86321394720907)) (node (lf 855780147877691534) (lf 981877083783659560) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327403610181) (lf 860290894061338662) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 1098955282677628940) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801155093) (lf 756683905188560912) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772813337) (lf 1117005965339246636) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 1062957277017636932) (lf 778327) (lf 778327)) (node (lf 139104127525053) (lf 8117513229723985657876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914654638229) (lf 8043744265628499492880) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564859) (lf 136347495596084) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 747672310303211528) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490073) (lf 8707908131370195288106) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 8560181064089500958776) (lf 2617319431)) (node (lf 57727649128457) (lf 783712100156801052) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970471896088716) (lf 891787499385962504) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892722831) (lf 85764860043292) (lf 9003056051943247773766) (lf 13892722831)) (node (lf 11216124826914795126824) (lf 8855256902879259574312) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 118211661586583) (lf 1044928579018416170) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 882786895388868628) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 79170474704912) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261814) (lf 1116988373152989230) (lf 136352328261814) (lf 136352328261814)) (node (lf 1925349) (lf 129755190755408) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 846767993437683750) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 783718697226534936) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 1135012671696896058) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 828737101985349640) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 909830483788398640) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2751602697) (lf 3342691) (lf 882808886426894396) (lf 2751602697)) (node (lf 1044936279962468488) (lf 8855220867485170778140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 5436465169) (lf 860278797688422412) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 1062926485121531916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072136) (lf 131954281152547) (lf 9003002018643323879512) (lf 82209907429036952849072136)) (node (lf 64325255864371) (lf 95661001654316) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885015) (lf 129749620613168) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 828743700665794580) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107194376) (lf 927820693310439440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 1135012670891589678) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 6124949611188743929864) (lf 16443580645) (lf 16443580645)) (node (lf 2105597) (lf 8560199068592405823526) (lf 2105597) (lf 2105597))) (node (node (lf 1564815) (lf 136347495268376) (lf 1564815) (lf 1564815)) (node (lf 5436399685) (lf 1135039060378615920) (lf 5436399685) (lf 5436399685)) (node (lf 13429734148749317144620) (lf 7231952413996934955016) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3244337) (lf 1044943972181000240) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 8707709977384637136946) (lf 155659)) (node (lf 1368103) (lf 102260219002904) (lf 1368103) (lf 1368103)) (node (lf 12101460473105837752328) (lf 1117024657037197396) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 16040943791) (lf 8707745983091911983112) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 3424633) (lf 8707755023276515573828) (lf 11476787339)) (node (lf 59926672416781) (lf 8855419025868775440412) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933972369477) (lf 882786897200971796) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130743) (lf 7305793435686459179020) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 702640709660016656) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669491) (lf 1116992771199516716) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567303803656110108) (lf 945860937725395004) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792886373586534460) (lf 9002893894868871446548) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51131384569877) (lf 1080969473349779472) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 1135009369000722484) (lf 139101174472861) (lf 139101174472861)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3440913) (lf 846770193803214890) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630618117) (lf 3293521) (lf 8560136028093227171896) (lf 4630618117)) (node (lf 1035927981531660455) (lf 1080981565829988376) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13624713357) (lf 860264503768612872) (lf 13624713357) (lf 13624713357)) (node (lf 132507192107241) (lf 8560262102494514708488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3441023) (lf 9002983993249698086980) (lf 10537279629)) (node (lf 8781505959233624260750) (lf 783718697629237288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 1098983323579875366) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445145505848) (lf 6936723450620822208532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980840616371454885892) (lf 756683907872915472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136281) (lf 981902372551442476) (lf 66524279136281) (lf 66524279136281)) (node (lf 17248788641) (lf 108864469598278) (lf 17248788641) (lf 17248788641)) (node (lf 9445872513899808129212) (lf 8560262109091584475156) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506572181645) (lf 9298140877041540218896) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 1117024657037197364) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789388457) (lf 8707610875103090622472) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391773) (lf 97861903990832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 1044936275599687736) (lf 10134560903)) (node (lf 89464347826477860678582280) (lf 105563585609756) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 100949364644900102929465358) (lf 945830694914506760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 765688905688498188) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 4496719916) (lf 1098993765584617552) (lf 13892968591)) (node (lf 32439284441139) (lf 1080969474960392232) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108004270018969750) (lf 105015977410608) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141303956054201) (lf 972858889278455828) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 963870385950048390) (lf 783705503489703952) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 819750795330633774) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1044950569250971730) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 972868784883105830) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1080956277062172696) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 981897981350068302) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 909801896485978120) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 1044938474622779440) (lf 3162411) (lf 3162411)))) (node (node (node (lf 92918464454789) (lf 3244397) (lf 9002893916859104002108) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 837755296490618908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 882810539720867852) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 8560090967907697573900) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 1080983764853276739) (lf 9003074085033454960744) (lf 720655664502898824)) (node (lf 33538930286613) (lf 95663149137964) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 882803389875388466) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315739) (lf 8560117993903508357140) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 1134986279256490000) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150619963546) (lf 981880382318870574) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676933) (lf 6936606350433440595976) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 8560235097389424853030) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214797329) (lf 95663149137944) (lf 2214797329) (lf 2214797329)) (node (lf 5973352519) (lf 1080977167783460942) (lf 5973352519) (lf 5973352519)) (node (lf 139104396091627) (lf 7969822176946659196936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375413) (lf 127550328799280) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 9002920932959310135346) (lf 1204357)) (node (lf 56628540137479) (lf 131954281152536) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175256455500754599946) (lf 9298140915524447191126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 7969885227341442498568) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624500363) (lf 3187075) (lf 990899676335702084) (lf 13624500363)) (node (lf 11068532865974057410572) (lf 783718697226567720) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327672045651) (lf 1044916484390510612) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 891789697402585100) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 6862891436130552741904) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 1116994970222805036) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 891820484734795844) (lf 14832853149) (lf 14832853149)) (node (lf 139105067180221) (lf 8560181044298291658772) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127663781805736280084) (lf 8043708236831480463376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898730652) (lf 119859653066804) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1908841) (lf 9002677715489687502856) (lf 1908841) (lf 1908841)) (node (lf 3178773) (lf 882798990822244394) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122437) (lf 3277139) (lf 882806687403638840) (lf 1122437)) (node (lf 1384489) (lf 1117024657037197336) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 860278797419986952) (lf 15906611397) (lf 15906611397)) (node (lf 132507124990184) (lf 9003074032256896827400) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5301739535) (lf 878294295977984016) (lf 9003056050843736145988) (lf 5301739535)) (node (lf 26941189333009) (lf 9150368779262130241576) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632852) (lf 860290894329774122) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775554745) (lf 6936741465019331723284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10000416900) (lf 9150341744470226436112) (lf 10000416900) (lf 10000416900)) (node (lf 66524279021593) (lf 1135026961187029036) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671584) (lf 1044943978019749958) (lf 17181671584) (lf 17181671584)) (node (lf 1056887) (lf 9003001981259928535060) (lf 1056887) (lf 1056887))) (node (node (lf 8117288054694580748428) (lf 85764859985944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 1080969475899916342) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9150666052579048063144) (lf 6936741458422261956616) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522845) (lf 1098976173398310960) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 9002956965054864048184) (lf 13355835527)) (node (lf 15637749927) (lf 981870486713892892) (lf 15637749927) (lf 15637749927)) (node (lf 131405532717199) (lf 1044940126038065160) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846315699) (lf 765688907835981836) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854089) (lf 113262784528428) (lf 1099005860212703312) (lf 26939175854089)) (node (lf 133603213631667) (lf 1116985074618368040) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106603545) (lf 108858027065392) (lf 48934106603545) (lf 48934106603545)) (node (lf 9445854497302812229816) (lf 1098959680723877908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 48929945329673) (lf 783705505637187600) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 864793394713935918) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876069) (lf 1044953867785855064) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 9002812839971183280166) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 100059182366744) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 119859653066836) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250187) (lf 1044909887320358920) (lf 16846250187) (lf 16846250187)) (node (lf 3391789) (lf 107757508788272) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92368171745412) (lf 3408241) (lf 1044938474622943292) (lf 92368171745412)) (node (lf 102266259726474) (lf 1116978477548339228) (lf 102266259726474) (lf 102266259726474)) (node (lf 102158438002440724053245970) (lf 909832137485139980) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136355885498596) (lf 7305739392490930634764) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 87970662170760) (lf 783705503086870544) (lf 87970662170760) (lf 87970662170760)) (node (lf 11363464596172608782356) (lf 100059182432300) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 138003542139091) (lf 1062954527366152242) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 846758099175309332) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 8043600150440423374864) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 9150666020136072118318) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876165) (lf 7969624018563054534664) (lf 1876165) (lf 1876165)) (node (lf 3162371) (lf 828755793683021866) (lf 3162371) (lf 3162371))) (node (node (lf 12953329809) (lf 1135002771930857496) (lf 12953329809) (lf 12953329809)) (node (lf 5973270537) (lf 9298122896727891165262) (lf 5973270537) (lf 5973270537)) (node (lf 16980517101) (lf 7231970428395444469768) (lf 16980517101) (lf 16980517101)) (node (lf 3408183) (lf 1044950569250865200) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3244363) (lf 9002983983354093436978) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 981897974504865816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 9298276037806919712880) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186161) (lf 945830694042075144) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 7969939303522319876164) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 105564390916136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 860280998456541222) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 972854491232206860) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46730922074131) (lf 8043483056850111528976) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 131954281152556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810589) (lf 972885278027612228) (lf 1810589) (lf 1810589)) (node (lf 141304224653501) (lf 1044916484390387732) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86322065875085) (lf 981863889644453904) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 1080977167783411764) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 6789149491433807593480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375385) (lf 891806190077001770) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1220741) (lf 3490133) (lf 8560172056890246201400) (lf 1220741)) (node (lf 31338833174537) (lf 864783497901178908) (lf 31338833174537) (lf 31338833174537)) (node (lf 129757137682628) (lf 860288693024784392) (lf 129757137682628) (lf 129757137682628)) (node (lf 1990771) (lf 7231790286609372577804) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 1135014318145765392) (lf 1044943972181082182) (lf 5301985295)) (node (lf 62125695672361) (lf 92364614303784) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 909832139498405930) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283625) (lf 9002776801278559600660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 819734300642869264) (lf 3691192343) (lf 3691192343)) (node (lf 136901614297257) (lf 819750793317351470) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 972888583004946506) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 765703199339659302) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615890572) (lf 981870486713761816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 8855419040162426601526) (lf 614467) (lf 614467)) (node (lf 1117024664621449384) (lf 7969759126551875895304) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3490079) (lf 101160438923312) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 12416524425) (lf 783712100559470620) (lf 12416524425) (lf 12416524425)) (node (lf 130855776895118) (lf 1098983321566609416) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727597867093) (lf 846753699786522636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940249612297) (lf 131948911886371) (lf 9002984000946279481426) (lf 26940249612297)) (node (lf 133053390676114) (lf 9150566937645734903848) (lf 133053390676114) (lf 133053390676114)) (node (lf 8120901717) (lf 118760074313776) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 8560090972305744085012) (lf 2056315) (lf 2056315))) (node (node (lf 84628054144109948558278664) (lf 9297942718657935556624) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399583387) (lf 105564793897006) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852630117) (lf 1062977068226936936) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 882796791798988838) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 5637505048) (lf 1269903) (lf 1269903)) (node (lf 963883583311200390) (lf 981902379396579414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930667) (lf 8560090965708674318344) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 1044942872669356080) (lf 3440943) (lf 3440943)))) (node (node (node (lf 5033271307) (lf 3539313) (lf 8707908141265799938108) (lf 5033271307)) (node (lf 1053944579064422538) (lf 105563585937436) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 1044912086343999500) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 8560117989505461846028) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422724115) (lf 105562780139536) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 5637570604) (lf 1499191) (lf 1499191)) (node (lf 1126020867820175514) (lf 891817741928415288) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727329366109) (lf 9002857866071852417044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 864793392700669968) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 105565330522164) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 6124985639985762959368) (lf 7986798631) (lf 7986798631)) (node (lf 3318163) (lf 9002812842170206535722) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 119852807651352) (lf 352291) (lf 352291)) (node (lf 5436383241) (lf 9298239990318203011150) (lf 5436383241) (lf 5436383241)) (node (lf 7584211023) (lf 8560136001704948105224) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 1098999263142838320) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 8707691962986127622194) (lf 155653)) (node (lf 15302197380) (lf 981884780365135896) (lf 15302197380) (lf 15302197380)) (node (lf 5973352457) (lf 1080983764853276756) (lf 5973352457) (lf 5973352457)) (node (lf 16175194319) (lf 7969876220142187741192) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 3252619) (lf 7969885260326791331908) (lf 10403029131)) (node (lf 59926403964941) (lf 1080949679992766492) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 860285395295158292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 846753701128798220) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 1116971880478343184) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 927841584031383596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1062954527768805432) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658419772) (lf 8117450179329202356244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1286173) (lf 105562780631056) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 1135007169977434164) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (node (lf 3326221) (lf 8707691958588081111082) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 7305757431078695960632) (lf 1409359877)) (node (lf 127005875314855) (lf 136347495596056) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 115461539487826) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111225344864161882050265136) (lf 8117513223126915891208) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9731940491) (lf 3359103) (lf 8117540277710028996676) (lf 9731940491)) (node (lf 1071961176664260774) (lf 1080956277062205480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 882796792805621798) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950943288) (lf 8707908114877520871436) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 6420223621556246741008) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136309) (lf 131948912214060) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1062957271447494724) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 8707809040083765051412) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 9298122862643030704144) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 981902372551442484) (lf 1564855) (lf 1564855)) (node (lf 132506789404841) (lf 7748380183268449107976) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522841) (lf 9003056036550084984874) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3473751) (lf 8707755016679445807160) (lf 2617368583)) (node (lf 57728185999369) (lf 85765396987932) (lf 57728185999369) (lf 57728185999369)) (node (lf 129757137633420) (lf 909832137216704520) (lf 129757137633420) (lf 129757137633420)) (node (lf 16577896691) (lf 747674507178983436) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222795) (lf 85766403620892) (lf 1044946171204337738) (lf 11745222795)) (node (lf 91882494582086001678942224) (lf 864793394311282728) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270019068102) (lf 1062954526829281322) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905641107641) (lf 891794094777827348) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282159239) (lf 1080943082922672144) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 1135002771930906670) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 134153237332048) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 882796790993518630) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 92362466721816) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 846751500763267080) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 103359462211632) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2751668233) (lf 3178857) (lf 7969876248729490063420) (lf 2751668233)) (node (lf 1400875) (lf 9150368772665060474908) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 860280996711710732) (lf 62127843434513) (lf 62127843434513)) (node (lf 112434528969722038816768052) (lf 1098955282677366796) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 82209907429036952849055752) (lf 131954281152579) (lf 9003056061838852423768) (lf 82209907429036952849055752)) (node (lf 33538661834773) (lf 819750793317302316) (lf 33538661834773) (lf 33538661834773)) (node (lf 16644776150) (lf 134153237332016) (lf 16644776150) (lf 16644776150)) (node (lf 16980599019) (lf 7748461254658811691028) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 79170474770448) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 927837186387722286) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638241477) (lf 6272523563778688778248) (lf 15638241477) (lf 15638241477)) (node (lf 17249050817) (lf 1044926379995037734) (lf 17249050817) (lf 17249050817))) (node (node (lf 855771900466610318) (lf 138546786959384) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973270597) (lf 1135043458425127032) (lf 5973270597) (lf 5973270597)) (node (lf 13429788193594314407980) (lf 7305739390291907379208) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162419) (lf 115454224498736) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 9002857882564526833714) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1080966172666970136) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098593280008) (lf 1135039055815114836) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16040911055) (lf 9002893888271801679880) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624270987) (lf 3449251) (lf 9002902928456405270596) (lf 13624270987)) (node (lf 59927477723149) (lf 9150566931048665137180) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327403610195) (lf 945837291984273428) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880279) (lf 882782498147827724) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 1135007169977434156) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043740) (lf 972882535489667132) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067245805) (lf 891794095449096212) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 1116998270368808976) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 113262583201844) (lf 105565801365660) (lf 105565801365660)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927)) (node (lf 3457297) (lf 8560136020396645777450) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 8707709980683172020280) (lf 4630683653)) (node (lf 1035923583082487942) (lf 1117010363385823256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15906611403) (lf 630578720997998600) (lf 15906611403) (lf 15906611403)) (node (lf 141303419347177) (lf 9003001974662858768392) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 702640716170477700) (lf 3506559) (lf 8560280149878373056580) (lf 702640716170477700)) (node (lf 26941189365801) (lf 864786797241417768) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327672045589) (lf 105014769352746) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955257345633878072) (lf 8560036929110215540756) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771907383428) (lf 7895963147455695224848) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339638497305) (lf 1080981565829988396) (lf 31339638497305) (lf 31339638497305)) (node (lf 17181671640) (lf 945864779774967878) (lf 17181671640) (lf 17181671640)) (node (lf 9335178535360133824700) (lf 8707836061681529323540) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719730837) (lf 9150666003643397701648) (lf 121508719730837) (lf 121508719730837)) (node (lf 869299194305118368) (lf 1135039055815114804) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136904835899561) (lf 9002758780282980319240) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440925) (lf 990889780730806320) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 1062950674377605176) (lf 11208302727)) (node (lf 10920940896786848227336) (lf 927827290380140572) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 100949364644900102929432590) (lf 972882532000006152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 6789167508031340363788) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 13086654508) (lf 1044953867785797712) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 1116998271979421736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108003719927611542) (lf 107764957872176) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136904835801273) (lf 990873288056373268) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 13745439023113) (lf 6715398548333900709904) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 8855256906177794457646) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 990910678095855704) (lf 1990891) (lf 1990891)) (node (lf 2056431) (lf 1044926379994775590) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 1116985074618007576) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 1080977173152399438) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 74772159791112) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 1062952873400696880) (lf 3195179) (lf 3195179)))) (node (node (node (lf 756683911430455428) (lf 3309933) (lf 7969885255928744820796) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 105563585675292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 882782499154460684) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 9002812825677532119052) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 720655664502898824) (lf 702640708586242064) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64325524332597) (lf 1080959575597105196) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357961242) (lf 972882534818578482) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8707691946493453205524) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107389979) (lf 6863008529720864587792) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 1080959575597416494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1941733) (lf 7231754255613330292744) (lf 1941733) (lf 1941733)) (node (lf 2105585) (lf 8560262118987189125158) (lf 2105585) (lf 2105585))) (node (node (lf 10805813393) (lf 981880382318559256) (lf 10805813393) (lf 10805813393)) (node (lf 7047094343) (lf 1117005965339295822) (lf 7047094343) (lf 7047094343)) (node (lf 16175177963) (lf 8560117987306438590472) (lf 16175177963) (lf 16175177963)) (node (lf 3391797) (lf 129749620490288) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1062947375842721842) (lf 1597573)) (node (lf 88859811120685952419553314) (lf 136352327729176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12175328513094792527882) (lf 9150666044325327929434) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 8560181037701221892104) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3219847) (lf 1044942872669454404) (lf 1155085)) (node (lf 1433647) (lf 92362466754600) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1062930883168428052) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 8560181039900245147660) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 864776900026007568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 113262583201836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 909834883244310596) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 9002920916466635718676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280076) (lf 8855364976076177129488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551150198940) (lf 131954281152564) (lf 138551150198940) (lf 138551150198940)) (node (lf 8121032807) (lf 6272640657369000624136) (lf 8121032807) (lf 8121032807)) (node (lf 3277077) (lf 8560172049193664806954) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 7748515317645549535288) (lf 13221568645)) (node (lf 31339370061863) (lf 1135039055815114776) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832672909) (lf 860280996443275272) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541484) (lf 6124985642184786214924) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3154239499) (lf 79167790276624) (lf 9003074065242245660740) (lf 3154239499)) (node (lf 62125695688745) (lf 9297942731852075089960) (lf 62125695688745) (lf 62125695688745)) (node (lf 103366625961301253300994070) (lf 882810541734133802) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905775456473) (lf 7231889370199221420052) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85771907383428) (lf 9297915697060171284496) (lf 85771907383428) (lf 85771907383428)) (node (lf 94300641405253634983526424) (lf 1117024657037197356) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 17181638816) (lf 1044943972181205062) (lf 17181638816) (lf 17181638816)) (node (lf 1056879) (lf 8707908119275567382548) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939732) (lf 783712100156669976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 1116998272918945846) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1080992019110461608) (lf 7231889363602151653384) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359007) (lf 846777889042399280) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 8560262128882793775160) (lf 11208417415)) (node (lf 101716168335497) (lf 1080949679992438812) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405532684431) (lf 1044909887320743944) (lf 131405532684431) (lf 131405532684431)) (node (lf 16309182643) (lf 8560054939110678544396) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175837705) (lf 13086916652) (lf 1099008059235991632) (lf 26939175837705)) (node (lf 102266796662930) (lf 1134999473396285480) (lf 102266796662930) (lf 102266796662930)) (node (lf 8120901719) (lf 111057050353712) (lf 8120901719) (lf 8120901719)) (node (lf 9187586568371679461560) (lf 6789203541226405904404) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 48932092846101) (lf 8043564121643404345360) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399648939) (lf 837765193840148526) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315726437) (lf 1062968272133914712) (lf 7315726437) (lf 7315726437)) (node (lf 1958079) (lf 8560118003799113007142) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 102258474057752) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 131954281152596) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 1062924286098276360) (lf 16846250155) (lf 16846250155)) (node (lf 3440941) (lf 945863679390810160) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92368641532038) (lf 3441009) (lf 1062952873400860732) (lf 92368641532038)) (node (lf 128655344124075) (lf 864791194482688028) (lf 128655344124075) (lf 128655344124075)) (node (lf 102158438020455122562727954) (lf 105012756348940) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138554908754148) (lf 828739302619283468) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 87970662154376) (lf 79168327057424) (lf 87970662154376) (lf 87970662154376)) (node (lf 11363716799950966136882) (lf 102258474123308) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510733439131) (lf 860290895269298232) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 7969840197942238478356) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 8855256889685120040976) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 9298239972726016966702) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 8559919828922833928200) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 990885382684278826) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 102258474123288) (lf 1319057) (lf 1319057)) (node (lf 7047012361) (lf 9150566958536455831630) (lf 7047012361) (lf 7047012361)) (node (lf 16980484325) (lf 7305757404690416893960) (lf 16980484325) (lf 16980484325)) (node (lf 3424567) (lf 1098993765584617520) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597587) (lf 3260747) (lf 8707908135768241799218) (lf 1597587)) (node (lf 100617059377319) (lf 1080977167783411736) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772278987) (lf 105013293342740) (lf 15772278987) (lf 15772278987)) (node (lf 62129722499121) (lf 972852292208951304) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9887652997286160605194) (lf 3441021) (lf 8117513256112264724548) (lf 9887652997286160605194)) (node (lf 96218744414351) (lf 927833887449907240) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 105014500917286) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077753) (lf 990868890010124300) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004497941) (lf 8855139796094808195088) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 136352327729196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353181) (lf 990899676537126980) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527069) (lf 1062930883168305172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 1080943082922999824) (lf 121506572230805) (lf 121506572230805)) (node (lf 516151) (lf 1117005965339246644) (lf 516151) (lf 516151)) (node (lf 7584161833) (lf 6936723444023752441864) (lf 7584161833) (lf 7584161833)) (node (lf 3408153) (lf 8560181056392919564330) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 57727112241161) (lf 756690504942682140) (lf 57727112241161) (lf 57727112241161)) (node (lf 120959836651660) (lf 882810539452432392) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679251) (lf 666609716033650700) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956875) (lf 13086588952) (lf 1098987168514834502) (lf 9731956875)) (node (lf 62125695672337) (lf 1080956277062271016) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 105014769614890) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 801722100888240148) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838675991) (lf 837748699420786704) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184553) (lf 105564793634862) (lf 136902151184553) (lf 136902151184553)) (node (lf 942187) (lf 1044946177043005514) (lf 942187) (lf 942187)) (node (lf 974959) (lf 8560054953404329705510) (lf 974959) (lf 974959))) (node (node (lf 270363) (lf 1080949679992307736) (lf 270363) (lf 270363)) (node (lf 680003) (lf 9150666024534118629430) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 8560054936911655288840) (lf 7449976939) (lf 7449976939)) (node (lf 3162407) (lf 1044936275599491120) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122313) (lf 3162467) (lf 9003056044246666379320) (lf 1122313)) (node (lf 15637881001) (lf 6715398554930970476572) (lf 15637881001) (lf 15637881001)) (node (lf 130855776862350) (lf 1098953083654496264) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727597867061) (lf 882782497342357516) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398537) (lf 131948912074796) (lf 8560280157574954451026) (lf 44533509398537)) (node (lf 1089973376620322962) (lf 9150666016837537234984) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 5973385241) (lf 120952655151152) (lf 5973385241) (lf 5973385241)) (node (lf 8389615707) (lf 9002812830075578630164) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054252200188107210772) (lf 819734300642934800) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 981890283560714286) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693637) (lf 1062977062656868447) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 8560172046994641551398) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564827) (lf 117653515894808) (lf 1564827) (lf 1564827)) (node (lf 1035941177349128326) (lf 1080981571198910550) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 8707664918298619166728) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457327) (lf 1098986069003108400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2885804043) (lf 3178869) (lf 9003056046445689634876) (lf 2885804043)) (node (lf 33538393350187) (lf 1080969474155085852) (lf 33538393350187) (lf 33538393350187)) (node (lf 133605092909203) (lf 1062954524816015372) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 8707691942095406694412) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570207763) (lf 927820693310210064) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 131948911951916) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020317460381850) (lf 891813887665029176) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 68727329366077) (lf 7305793440084505690132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 837748701165731856) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 100061195714612) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 6272559592575707807752) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 7231952432688632627242) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 131948911951896) (lf 417827) (lf 417827)) (node (lf 7047159877) (lf 9298276019115222040654) (lf 7047159877) (lf 7047159877)) (node (lf 7584210991) (lf 8707709954294892953608) (lf 7584210991) (lf 7584210991)) (node (lf 3178809) (lf 1062977062656868400) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 9002839868166017318962) (lf 286725)) (node (lf 15302197380) (lf 1080963973643681816) (lf 15302197380) (lf 15302197380)) (node (lf 7047094281) (lf 1117012562409111636) (lf 7047094281) (lf 7047094281)) (node (lf 16175194287) (lf 8117450172732132589576) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 3375481) (lf 8117459212916736180292) (lf 11476770955)) (node (lf 33538393350157) (lf 1116978477548601372) (lf 33538393350157) (lf 33538393350157)) (node (lf 8929206034056095482002) (lf 860288693830090772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 8560136003903971360780) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 1134986279256260624) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 100061195714604) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718556701) (lf 1098983324787834936) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 8560172037099036901396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 963875883037933584) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 105565598990388) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 9002839863767970807850) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 846777890384609336) (lf 4630585349)) (node (lf 100617059360903) (lf 138546787287064) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832722117) (lf 118760074371160) (lf 14832722117) (lf 14832722117)) (node (lf 111225898279995991730552880) (lf 8560235080896750436360) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10537246859) (lf 3383707) (lf 8560262135479863541828) (lf 10537246859)) (node (lf 1071961176664260750) (lf 1116985074618040360) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1044940128051331110) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643749955258445950812216) (lf 9003056020057410568204) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83418980732527781374738436) (lf 756683905725431824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 136347495596076) (lf 31339772715033) (lf 31339772715033)) (node (lf 17248788697) (lf 1098986074036666436) (lf 17248788697) (lf 17248788697)) (node (lf 9445872513900345131196) (lf 9002956945263654748180) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 103914654638221) (lf 8855419019271705673744) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564847) (lf 1117012562409111604) (lf 1564847) (lf 1564847)) (node (lf 136904835915945) (lf 7969741112153366380552) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244315) (lf 828760191729549360) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4765048839) (lf 3490135) (lf 9002902921859335503928) (lf 4765048839)) (node (lf 10920724719606218145800) (lf 819740897712635932) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695823) (lf 909801897895477256) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 747674509326467084) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 107212853051420) (lf 8707908148962381332554) (lf 11745222791)) (node (lf 11216124826914660876304) (lf 8855274917277769089064) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 105015306240048) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 141303956185305) (lf 81369229557780) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642887) (lf 1116971880478507024) (lf 14429642887) (lf 14429642887)) (node (lf 136352328261800) (lf 864791195690647598) (lf 136352328261800) (lf 136352328261800)) (node (lf 1876163) (lf 972892981051457618) (lf 1876163) (lf 1876163)) (node (lf 2105583) (lf 91264834207782) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 105564390883352) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 113262583251022) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 882780298319101960) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 945859281344233520) (lf 3457321) (lf 3457321)))) (node (node (node (lf 79790579942186610048679940) (lf 3309929) (lf 8560172059089269456956) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 9297942725255005323292) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965201) (lf 105012756086796) (lf 7583965201) (lf 7583965201)) (node (lf 112434676543674628493180980) (lf 6789203536828359393292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 79724190736521) (lf 131954483134576) (lf 8707908158857985982556) (lf 79724190736521)) (node (lf 64325524299827) (lf 837765192095219756) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278219) (lf 860288695843356722) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7969822183543728963604) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1080943082922737680) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 9298086850338686091310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1908965) (lf 630578717843881992) (lf 1908965) (lf 1908965)) (node (lf 17249018097) (lf 1062940778772955174) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830105) (lf 95661001654296) (lf 2214830105) (lf 2214830105)) (node (lf 7047012421) (lf 963883575726997582) (lf 7047012421) (lf 7047012421)) (node (lf 13429788191944845590572) (lf 828737103596027912) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277107) (lf 118753162035248) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 9002893911361545863218) (lf 1106053)) (node (lf 56628540203047) (lf 113262583201816) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 891787498379329544) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3473785) (lf 945863679390908484) (lf 11476885643)) (node (lf 11068532865974057410602) (lf 9150666010240467468316) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48933972369429) (lf 972882532805312532) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880247) (lf 8560172032700990390284) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 702640710196887568) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 105565598990380) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810651) (lf 1098983325056270396) (lf 1810651) (lf 1810651)) (node (lf 139105067245789) (lf 7748524305053594992660) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85835946946058649289785356) (lf 1135012668878323728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 12885590068) (lf 138551351550138) (lf 138551351550138)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (node (lf 3490065) (lf 8707709972986590625834) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 9002857885863061717048) (lf 9463472261)) (node (lf 1035927981128999046) (lf 1080983764853276696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14832722061) (lf 860268901815189512) (lf 14832722061) (lf 14832722061)) (node (lf 1153054011731837160) (lf 8707908112678497615880) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1171471) (lf 3539327) (lf 9003002007648207601732) (lf 1171471)) (node (lf 26941189365777) (lf 783718699776720936) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 860285396771553322) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554793) (lf 9002758786880050085908) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85771907383428) (lf 8043537100045640073232) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524279119913) (lf 1080983764853276716) (lf 66524279119913) (lf 66524279119913)) (node (lf 14765719712) (lf 972886383981690950) (lf 14765719712) (lf 14765719712)) (node (lf 9445872510601273245884) (lf 9002983966861419020308) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121508719730829) (lf 9298239956233342550032) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 1135043453861691444) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803241) (lf 765686706665242632) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473693) (lf 1044932977064558640) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 1098979471933440056) (lf 13355786375)) (node (lf 12416524455) (lf 85767544471580) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 972852292678778888) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 6936741460621285212172) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 107214597963820) (lf 1098999263142838352) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 1135012670488936488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 107758515421232) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812360920) (lf 1044916484390125588) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 18143619751945) (lf 6862972500923845558288) (lf 18143619751945) (lf 18143619751945)) (node (lf 67623924949019) (lf 9150404811357684154414) (lf 67623924949019) (lf 67623924949019)) (node (lf 1990851) (lf 990910671653404760) (lf 1990851) (lf 1990851)) (node (lf 2056383) (lf 1098969576328527910) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 95660598984728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5839118407) (lf 1117005970171428942) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 945830694041813000) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 1098981670956531760) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79174032212100) (lf 3285391) (lf 8560181066288524214332) (lf 79174032212100)) (node (lf 102816082649227) (lf 85767544537116) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 891817738975625228) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 6936804511016068513804) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 79724123619464) (lf 756683904919994384) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 1116988373152940076) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 1044940128856637490) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 85232590957988797898440714) (lf 864791193677381648) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1548349) (lf 1116988373153251374) (lf 1548349) (lf 1548349)) (node (lf 16443547845) (lf 7305541231908302716936) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 8707908129171172032550) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329821) (lf 1080959575597105176) (lf 12953329821) (lf 12953329821)) (node (lf 5436399625) (lf 8043744299713359953998) (lf 5436399625) (lf 5436399625)) (node (lf 16980484331) (lf 8707691939896383438856) (lf 16980484331) (lf 16980484331)) (node (lf 3424565) (lf 134148203872304) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1098976173398556722) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 138551351017496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175328519691862294538) (lf 9298239996915272777818) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 8707754990291166740488) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 24740152582149) (lf 3375485) (lf 1062957271447371844) (lf 24740152582149)) (node (lf 26941189349415) (lf 819747494782402600) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158341) (lf 1098959680724000788) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1220629) (lf 7600761199080276983824) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 12885590060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 945863686705791044) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 972858889278717972) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663780156267462668) (lf 9150512881256066826256) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138551351550108) (lf 136352327729204) (lf 138551351550108) (lf 138551351550108)) (node (lf 8121032805) (lf 747672308155727880) (lf 8121032805) (lf 8121032805)) (node (lf 3293461) (lf 8707746001783609655338) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 7969876246530466807864) (lf 10000375941)) (node (lf 26940786663433) (lf 756690502258327580) (lf 26940786663433) (lf 26940786663433)) (node (lf 15906414733) (lf 105012487651336) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541480) (lf 666609713886167052) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723147) (lf 79169333854224) (lf 945864778902536262) (lf 5301723147)) (node (lf 62125695688721) (lf 819747494782468136) (lf 62125695688721) (lf 62125695688721)) (node (lf 103367511432038939215151126) (lf 882798991828877354) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 7969759133148945661972) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10470203524) (lf 783705503087034384) (lf 10470203524) (lf 10470203524)) (node (lf 106115288719529) (lf 1135039055815114796) (lf 106115288719529) (lf 106115288719529)) (node (lf 876645) (lf 1062958376529264710) (lf 876645) (lf 876645)) (node (lf 1056863) (lf 9003056024455457079316) (lf 1056863) (lf 1056863))) (node (node (lf 8117414157133615939724) (lf 105563585478680) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 1135012671428460598) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 7305676339897124077576) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3408159) (lf 882806686598234160) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 8707854095871248138296) (lf 13355901063)) (node (lf 128105521160359) (lf 1116978477548273692) (lf 128105521160359) (lf 128105521160359)) (node (lf 130855776895174) (lf 1062954524547579912) (lf 130855776895174) (lf 130855776895174)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 117660831105068) (lf 8117540285406610391122) (lf 44531361882121)) (node (lf 133053390700723) (lf 8855401018067335692328) (lf 133053390700723) (lf 133053390700723)) (node (lf 5973401625) (lf 12818448432) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302006923448) (lf 6936777493816350752788) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 48932092846089) (lf 8855220860888101011472) (lf 48932092846089) (lf 48932092846089)) (node (lf 103916399648923) (lf 8855274920576303972398) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 1098997069152944216) (lf 7852597349) (lf 7852597349)) (node (lf 1153058960071049406) (lf 846767994779959334) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1564833) (lf 12885262360) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 136352327729236) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 972885277557686320) (lf 3457325) (lf 3457325)))) (node (node (node (lf 92368641532036) (lf 3482023) (lf 1098981670956695612) (lf 92368641532036)) (node (lf 128654538793098) (lf 819740899725983772) (lf 128654538793098) (lf 128654538793098)) (node (lf 102158438020456222074355730) (lf 972882532268441612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138555110105316) (lf 7969822179145682452492) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1204243) (lf 819734300642705424) (lf 1204243) (lf 1204243)) (node (lf 93091568025198314593337364) (lf 12885327916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 882810542673657912) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 8560136008302017871892) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 9150404794865009737744) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 9298276001523035996206) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 1044928579018031146) (lf 3227907) (lf 3227907))) (node (node (lf 1581217) (lf 12885327896) (lf 1581217) (lf 1581217)) (node (lf 5973352517) (lf 9298140911126400680014) (lf 5973352517) (lf 5973352517)) (node (lf 1135039063399416036) (lf 846751502105542664) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473719) (lf 1044953867785797680) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 873778601320824964) (lf 3293515) (lf 9003056040948131495986) (lf 873778601320824964)) (node (lf 96218610196615) (lf 117653516222488) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197963) (lf 105015306608690) (lf 13893197963) (lf 13893197963)) (node (lf 62129454063665) (lf 1044909887320621064) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9887652997285959254020) (lf 3473789) (lf 8560235113882099269700) (lf 9887652997285959254020)) (node (lf 131403384971431) (lf 92364614238248) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 860285396503117862) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 1044912086343876620) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 46731190542357) (lf 9150287701274697891856) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 138551351017516) (lf 1515577) (lf 1515577)) (node (lf 16980353181) (lf 1044942878508122180) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 1098959680724140052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386186381) (lf 1116971880478834704) (lf 103914386186381) (lf 103914386186381)) (node (lf 516143) (lf 119852807913524) (lf 516143) (lf 516143)) (node (lf 8121032745) (lf 7231871349203642138632) (lf 8121032745) (lf 8121032745)) (node (lf 3424537) (lf 1044928579018293290) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1613957) (lf 3359063) (lf 9002893914660080746552) (lf 1613957)) (node (lf 31339370061833) (lf 8855193845887406506012) (lf 31339370061833) (lf 31339370061833)) (node (lf 129755929673868) (lf 882780300131205128) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679219) (lf 7969660049559096819724) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956871) (lf 13086916632) (lf 8560262136579375169606) (lf 9731956871)) (node (lf 62125695639569) (lf 1116985074618105896) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 972882534281707562) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283577) (lf 828743699055116308) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838921751) (lf 105562780303376) (lf 5838921751) (lf 5838921751)) (node (lf 105565532897448) (lf 95663149187118) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 1044946171204460618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974943) (lf 801731996492890150) (lf 974943) (lf 974943))) (node (node (lf 270359) (lf 1116978477548142616) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 105565599203386) (lf 1614019) (lf 1614019)) (node (lf 8255283307) (lf 9002776794681489833992) (lf 8255283307) (lf 8255283307)) (node (lf 3211559) (lf 1098979471933243440) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541666230281) (lf 3260771) (lf 9003074058645175894072) (lf 22541666230281)) (node (lf 15637749897) (lf 864786796436111388) (lf 15637749897) (lf 15637749897)) (node (lf 1071970524325265550) (lf 860268902083624972) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 66528305913909) (lf 76971183046668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82208726765350394861289480) (lf 131954482479148) (lf 9003002015344788996178) (lf 82208726765350394861289480)) (node (lf 33538930286643) (lf 9298239969427482083368) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865689) (lf 127556167467056) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 6936804515414115024916) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252196339615170568) (lf 837748699420852240) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 102816351084699) (lf 1080969475363045422) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 1099005860212703327) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 9002893904764476096550) (lf 17249050873) (lf 17249050873))) (node (node (lf 1237135) (lf 119852807585816) (lf 1237135) (lf 1237135)) (node (lf 1035945575395639430) (lf 1117012567241195610) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 9002812823478508863496) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178801) (lf 108857020432432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 5033385995) (lf 3277173) (lf 9003074060844199149628) (lf 5033385995)) (node (lf 26941055131661) (lf 1116998271174115356) (lf 26941055131661) (lf 26941055131661)) (node (lf 1089990970954113218) (lf 1098983321835044876) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 9002839847275296391180) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422773267) (lf 79170474541072) (lf 3422773267) (lf 3422773267)) (node (lf 93694038668630720082395158) (lf 136347495333932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 105015709139000) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 882786896194338836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 8855274904083629555728) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810925) (lf 981884780365135924) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 666607514862911496) (lf 16040927463) (lf 16040927463)) (node (lf 3227913) (lf 7305739408983605051434) (lf 3227913) (lf 3227913))) (node (node (lf 15369314437) (lf 136347495333912) (lf 15369314437) (lf 15369314437)) (node (lf 5973254153) (lf 981902372551442516) (lf 5973254153) (lf 5973254153)) (node (lf 7449731119) (lf 7305793433487435923464) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 1099005860212703280) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 7231970451485188653106) (lf 90119)) (node (lf 1867908) (lf 105565598990360) (lf 1867908) (lf 1867908)) (node (lf 7047159817) (lf 1135026961187029076) (lf 7047159817) (lf 7047159817)) (node (lf 16040943823) (lf 8560172030501967134728) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 3408249) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 59927477755949) (lf 8043744272225569259548) (lf 59927477755949) (lf 59927477755949)) (node (lf 51133264076883) (lf 882810540257738772) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130775) (lf 8707709956493916209164) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 6198808649475800924176) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 1080963973643681836) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846287716436) (lf 882810542942093372) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672121417788) (lf 8707745989688981749780) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51129237020685) (lf 981890281547448336) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 1080966172666970164) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 666607517010395144) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 7231970447087142141994) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3211601) (lf 8117414170323392626744) (lf 1409392645)) (node (lf 819750800968704134) (lf 981902372551442456) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15906463941) (lf 127556167467103) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279994892218925104) (lf 9002956938666584981512) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 9731940485) (lf 3408255) (lf 8707836088069808390212) (lf 9731940485)) (node (lf 1071961176664227982) (lf 1134999473395957800) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045637) (lf 1062954526560845862) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643491687329514818043960) (lf 747678905225494548) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980840614172431630340) (lf 864783497095872528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279136297) (lf 138546787287084) (lf 66524279136297) (lf 66524279136297)) (node (lf 14832836769) (lf 1098986069003329604) (lf 14832836769) (lf 14832836769)) (node (lf 9445872513900345000124) (lf 8117540251321749930004) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914386137229) (lf 9150566924451595370512) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 1135026961187029044) (lf 106115557171361) (lf 106115557171361)) (node (lf 136905372803301) (lf 8560036922513145774088) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 846774590507466800) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597689991) (lf 3539287) (lf 972878680488017976) (lf 9597689991)) (node (lf 10920940896786848227366) (lf 837755296490553372) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 44535523139655) (lf 105012487913480) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 8560036924712169029644) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3490021411) (lf 990907372917112912) (lf 13892706439)) (node (lf 1466419) (lf 105564391243816) (lf 1466419) (lf 1466419)) (node (lf 1108004270019068054) (lf 105015708942384) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 141303956185273) (lf 945837291111579668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 1134986279256424464) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7600878309163263246382) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 972892974609006674) (lf 1925351) (lf 1925351)) (node (lf 2105535) (lf 945847186716229670) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 92364614205464) (lf 778267) (lf 778267)) (node (lf 11953940565910645915652) (lf 963883582840553550) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 891787497708060680) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 990895278289027120) (lf 3522857) (lf 3522857)))) (node (node (node (lf 92918464454791) (lf 3178861) (lf 8707746011679214305340) (lf 92918464454791)) (node (lf 90067113590792198824411146) (lf 819740897712701468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1513271052884099088) (lf 860288693293219852) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104933028083) (lf 801717704855011340) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88520417976457) (lf 1080983764853276707) (lf 9003056064037875679324) (lf 88520417976457)) (node (lf 64324987412501) (lf 105564793585708) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 882810542271004722) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1116971880478572560) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 963865983540953134) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 6789032397843495747592) (lf 16443613413) (lf 16443613413)) (node (lf 2105593) (lf 1098969576328790054) (lf 2105593) (lf 2105593))) (node (node (lf 2214830097) (lf 105564793585688) (lf 2214830097) (lf 2214830097)) (node (lf 4765294601) (lf 981897974504915022) (lf 4765294601) (lf 4765294601)) (node (lf 13429788193594314358828) (lf 7748461248061741924360) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326259) (lf 120952453726256) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 9002902918560800620594) (lf 1138821)) (node (lf 56628003266567) (lf 12885590040) (lf 56628003266567) (lf 56628003266567)) (node (lf 12175328519692063694914) (lf 9150566962934502342742) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 7748524298456525225992) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624369291) (lf 3506553) (lf 972885277557784644) (lf 13624369291)) (node (lf 11068532865973856059404) (lf 9298239962830412316700) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51132995625029) (lf 972858889748545556) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 8707745985290935238668) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 6715317483540607893520) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1080966172666970156) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 891820491177246788) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245757) (lf 8117459186528457113620) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127537679366701088780) (lf 927820693713305616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 117660629778484) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 9076870068535266164902) (lf 8707529810309797806088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522833) (lf 7305793452179133595690) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 7305793459875714990136) (lf 10000343173)) (node (lf 1035927981531652230) (lf 1117012562409111576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906463885) (lf 666607518017028104) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837160) (lf 9003056017858387312648) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3154255887) (lf 878287698908119056) (lf 8707908145663846449220) (lf 3154255887)) (node (lf 62125695688749) (lf 8855220874082240544808) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 860288695306485802) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775554777) (lf 6789167512429386874900) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10470203538) (lf 8855193839290336739344) (lf 10470203538) (lf 10470203538)) (node (lf 66524279119897) (lf 1117012562409111596) (lf 66524279119897) (lf 66524279119897)) (node (lf 140752254075040) (lf 972886377539240006) (lf 140752254075040) (lf 140752254075040)) (node (lf 1056891) (lf 8560280123490093989908) (lf 1056891) (lf 1056891))) (node (node (lf 6936696433977169445004) (lf 9298275985030361579536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 105565330767926) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1117024664621465828) (lf 6789167505832317108232) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 1062947375842476080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8560235107285029503032) (lf 11208351879)) (node (lf 11342766217) (lf 963856087935975452) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 990866691188293640) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 7231889365801174908940) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854093) (lf 13087801388) (lf 1062977062656868432) (lf 26939175854093)) (node (lf 102816619585683) (lf 1080956277062533160) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401685) (lf 108864469516336) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360888) (lf 1062930883168043028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759285257) (lf 864786795630805008) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665770) (lf 9297978763947629002798) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1089999768121016514) (lf 1044953873624399960) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2023663) (lf 8560090982201348735014) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 3490021400) (lf 1319067) (lf 1319067)) (node (lf 5302181895) (lf 1135020368680943694) (lf 5302181895) (lf 5302181895)) (node (lf 16040943787) (lf 972852292208689160) (lf 16040943787) (lf 16040943787)) (node (lf 3375405) (lf 891820483057057840) (lf 3375405) (lf 3375405)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 8707755018878469062716) (lf 756683911430455428)) (node (lf 129205167055019) (lf 1080949679992504348) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 891789698409218060) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555110105330) (lf 7231952416195958210572) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 87970662170764) (lf 79167790186512) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524299797) (lf 1135002771930857516) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 1044932977064927282) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 7231970434992514236436) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 819734302656217104) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504365) (lf 1135002771931168814) (lf 33539064504365) (lf 33539064504365)) (node (lf 2007269) (lf 630578719991365640) (lf 2007269) (lf 2007269)) (node (lf 2105537) (lf 9003056034351061729318) (lf 2105537) (lf 2105537))) (node (node (lf 1319069) (lf 1116988373152940056) (lf 1319069) (lf 1319069)) (node (lf 7047159879) (lf 9150548944137946316878) (lf 7047159879) (lf 7047159879)) (node (lf 16175177957) (lf 9002839845076273135624) (lf 16175177957) (lf 16175177957)) (node (lf 3359031) (lf 990907372917112880) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 8560262125584258891826) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 113255335444504) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 9298276025712291807322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722695729) (lf 9002902895471056437256) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 24740957921293) (lf 3391869) (lf 1098986069003206724) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 837761893560320040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1098959680724262932) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 945832893065330700) (lf 2039929) (lf 2039929))) (node (node (lf 29138736029715) (lf 702640712344371216) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925142) (lf 117660629778476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072797) (lf 945863680263340100) (lf 2072797) (lf 2072797)) (node (lf 141304224719037) (lf 990873288056635412) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663781805736230924) (lf 9298086833846011674640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 138551351017524) (lf 1564735) (lf 1564735)) (node (lf 8121098345) (lf 6567788562548890320904) (lf 8121098345) (lf 8121098345)) (node (lf 3326229) (lf 9002893906963499352106) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3424597) (lf 8117450199120411656248) (lf 1155205)) (node (lf 57727649128487) (lf 6420223628153316507676) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906611341) (lf 860285394489851912) (lf 15906611341) (lf 15906611341)) (node (lf 140753663525096) (lf 6789068428839538032652) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5301723143) (lf 107215269789712) (lf 972886377069412422) (lf 5301723143)) (node (lf 26941055115281) (lf 105564390981672) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215052822) (lf 891817740988891178) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775325369) (lf 8560054943508725055508) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 79168327221264) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 1135043453861691436) (lf 136902151184567) (lf 136902151184567)) (node (lf 876647) (lf 1098987168514957382) (lf 876647) (lf 876647)) (node (lf 1007735) (lf 9003074038853966594068) (lf 1007735) (lf 1007735))) (node (node (lf 8117414155484147122316) (lf 85767544340504) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 1080963973643927606) (lf 581699) (lf 581699)) (node (lf 1117024664621465768) (lf 765686708812726280) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3440927) (lf 891813885987192880) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 9003002001051137835064) (lf 13356032135)) (node (lf 128104447402121) (lf 1134992876326191132) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813011087502) (lf 1062924286098661384) (lf 113813011087502) (lf 113813011087502)) (node (lf 2007157) (lf 828739301008605196) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 119859854393388) (lf 8707836095766389784658) (lf 44533509398541)) (node (lf 133053122240658) (lf 8855419032465845207080) (lf 133053122240658) (lf 133053122240658)) (node (lf 66526426882073) (lf 115461539381296) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445854496202495295672) (lf 7969795161945964691476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84626873552489231146975240) (lf 9150368766067990708240) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 138001394393267) (lf 927847088032170030) (lf 138001394393267) (lf 138001394393267)) (node (lf 7047258181) (lf 1044956066809110620) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 8560136018197622521894) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 113254932512792) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442498) (lf 138551351017556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1941613) (lf 6789203534629336137736) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 990899676335603760) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2885787659) (lf 3506545) (lf 8560262131081817030716) (lf 2885787659)) (node (lf 128655344099466) (lf 864793393505976348) (lf 128655344099466) (lf 128655344099466)) (node (lf 133605361377491) (lf 1044940126306500620) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 8117396131735627300876) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 837748699420622864) (lf 1812111379) (lf 1812111379)) (node (lf 11363716799950966136852) (lf 113254932578348) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1126020867820241050) (lf 882806688410271800) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 70926889558125) (lf 8707709960891962720276) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 9297978747454954586128) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 837769590141796404) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927719) (lf 9002641686692668473352) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 1098971775351783466) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 5637570584) (lf 319523) (lf 319523)) (node (lf 7047094341) (lf 9150666037728258162766) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 7969840191345168711688) (lf 1957999) (lf 1957999)) (node (lf 3506487) (lf 1062970465587003440) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1089541) (lf 3359055) (lf 9003074055346641010738) (lf 1089541)) (node (lf 127005338443943) (lf 119852807913496) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772377291) (lf 105015709261880) (lf 15772377291) (lf 15772377291)) (node (lf 111225898279995991999184976) (lf 1062924286098538504) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997286160605188) (lf 3506557) (lf 8707809066472044118084) (lf 9887652997286160605188)) (node (lf 131403384971407) (lf 963862685005742120) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 860288695038050342) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 1062926485121794060) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 46730922074117) (lf 9297861653864642740240) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772813353) (lf 1080977167783411756) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 1044942872669577284) (lf 778331) (lf 778331)) (node (lf 139104664395965) (lf 7969939277134040809492) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521223348365) (lf 1134986279256752144) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 131948912214068) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 7453232278088559411208) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473689) (lf 1062942977796210730) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1105927) (lf 3408215) (lf 891813886658396216) (lf 1105927)) (node (lf 57728186064937) (lf 9150341751067296202780) (lf 57728186064937) (lf 57728186064937)) (node (lf 129757137682572) (lf 891817738707189768) (lf 129757137682572) (lf 129757137682572)) (node (lf 8255332403) (lf 8559955859918876213260) (lf 8255332403) (lf 8255332403))) (node (node (lf 11745239183) (lf 131954482479128) (lf 8707908146763358076998) (lf 11745239183)) (node (lf 11215841098488869093392) (lf 864791195287994408) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441649815) (lf 1044940128319766570) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905641238745) (lf 846758097833033748) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12282159251) (lf 927820693310373904) (lf 12282159251) (lf 12282159251)) (node (lf 1116998273120780456) (lf 1080959575597154350) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1892581) (lf 127556167467088) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 828753594659766310) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 92361929850904) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 1080969476168351802) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 801715503818473480) (lf 7315742795) (lf 7315742795)) (node (lf 3227943) (lf 882808885621522480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1677860873) (lf 3309923) (lf 7305793462074738245692) (lf 1677860873)) (node (lf 128105521160329) (lf 783712102706954268) (lf 128105521160329) (lf 128105521160329)) (node (lf 7583965263) (lf 666609717040283660) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 1044912086343614476) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907356971112272592904) (lf 138551552344108) (lf 9003056058540317540434) (lf 82209907356971112272592904)) (node (lf 31339638579221) (lf 9298275998224501112872) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901657) (lf 129755190755376) (lf 8120901657) (lf 8120901657)) (node (lf 8255135803) (lf 7231952420594004721684) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252200188107210760) (lf 105562780368912) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 1116998272382074926) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 5460866824533992112136) (lf 15906709733) (lf 15906709733)) (node (lf 17249050865) (lf 891803991053746214) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564823) (lf 131948911886360) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1117024661869101168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 6936804508817045258248) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211569) (lf 972886377069330480) (lf 3211569) (lf 3211569)))) (node (node (node (lf 5033517067) (lf 3309941) (lf 891820483728162884) (lf 5033517067)) (node (lf 59926672416811) (lf 1135012669683630108) (lf 59926672416811) (lf 59926672416811)) (node (lf 981902380672499858) (lf 860278798225293332) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 7231970430594467725324) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 981863889643962384) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 138546787024940) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 972882535221231672) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 7748515297854340235284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 9150422809263519252496) (lf 14698373275) (lf 14698373275)) (node (lf 68723570810909) (lf 1080963973643681844) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 6789068426640514777096) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 7969822195638356869162) (lf 3178765) (lf 3178765))) (node (node (lf 1376388) (lf 105565330522136) (lf 1376388) (lf 1376388)) (node (lf 7046995977) (lf 1080981565829988436) (lf 7046995977) (lf 7046995977)) (node (lf 16175194347) (lf 882780299124572168) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 1099008059235991600) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p29359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe841b5436587420d921b1c3a106c512161e1848488ff0f0c23f43dd877e0f72189c3a306250c5e1d18316a2070e8488143df877e0f7a1edc3bf07b50f5e1df83d687b30efc1ec44838786120a1d6c39f07590ebe1cf83ae87570e7c1d5521d8ad6463290dc56f233146860f691a0a2970e8c8a552198152468a3cec88b0f390a96113822d0b0e0a9290bc0bf00d51ed63da81cca42b152433647c391161f0a422c85910891fce44587f2a42718143175211901e21fa907c1ed07611e563ca887e8b17162c2c186cea41b0314061801ca4170adc15c89889e033c0424584a509423bfa780d20b09321254780520b9e3e12b484c448187861202904c4992135481e2568499213948162af85b48f63201c3d852038dce0d921e4c033079148062c185b4a3ff18042ff854e9113222c4444327864e27141948abe864f0cc419389fea3fb37e46b981851b1947ee2c185b0a3f33c24854848d214147de79890ad092e43728fac7430e921c8a240c65309012ece5d98a12a3e73f6c76884971fe512060888480a3e30f042ea854e86cf0e841b34bb395960c945d951ef805e04b48f6c01700d547ae025822ca3d3162c2c38754859707ec16551e7856a2d7a8f2c3c3020e12028f1c6e706cd45be3af916ea3c31d8c1d751df878612028eec3bf0b020f6a40ac58304511f5e31288150fad43ae057829886d30e841b44e8787421b9c1b441b582e606d2730c5d5012209da72cc7570cb61c12153c3a5054d39561cf81ed075539362b782069c93392472a8e4d04fe3a1a72ad0eb04f63952724ce491cb20a047304f8d850a3e32133c1f900ee099a8edc2a323b31834304854ea3af07e403b826aa3ab475485283f321051f2614187c8a3ab0ffc1f390bca3a72cbc5458097134d47468e8815502a238da8e8ce75029e38f21d9c76f0765473e1268317045d395e8e78dc101aa395a8e7c0d701b6359a8e6cdaf1d5e05447bf51cba1fa472c5bc83291729472e87e89f4a39300e40954e47848208d472351c79b52374c11b8e2ca38b1d643824f439e8608ec7ec51c387421914324836aa37f00a48df51c183f201fc13551bf8ab60f1a3e4c55b0b820ed40fc8077005209ac3e483c6901f215c40751b58ae246d28dec56f0cd91e5642b8794a37700dc0ff51b9806e081a8dbc71f0cdd1e5e4028796a36b00f410151b383de1d04711c5190a6138167118e2b092a38128d8c5470a921bc2883c58d220d46be0918190a35b030422c51ab873e1dbc0fa83aea3531dbc29851a78ede07d41d851a58bf60e7415a80af052d21c644b889910e1468e05f80eea3430e248cfc763076146760f883b0a2431564890479181e61e428cdd1850eba1d528c0c1f3230146563b791948d8f1ad436387548fc701fc13440f391221f8a076c0f303a603b28ccc0390409465e159894ea32b07d42995193818203aa180c39b060146462b28202a31f0efc02880c907bd463601b8202a317443c00e816f03c5462645287d6a30f07540f080ea8f5322643d451858dc61b842a7518383e2460605f80f0a2ff1734308517d873e1da419b83b2a2f70e7c1d951798bf6082c14c5125819244928bbc39b041617ec14c81c9060545d601a9129003945ce36f816b06a145c61d086ed22df17fc3aa516d87421bbc3aa516b83ea0eca8b4c65302220b5a0dcc0bf03e203a20dbc1b7039e06e28acc53d22b217928b3c2e7095a03e409451658c0a18ca8b1c1a702551b5e37387548da71b5c3a186d2a2c3060c095515f907a22943cc515d87fe40d28adc6f90bc9451e2b89146a2b3219c448885aa2af033403651558df614d28a9c03100d945460558199033e078a8a7c35903c545364058869910621a28a1c1a501ce02aa3e4d1430f91451e8a39034a2971a4c0a38316a293150c1a982d8a28f1594823914587ee414a8a1c8911011450600a800f00d944fe2ae802b095a0f1a89ec693028e131a3c9c86d0f2544ee35686b90ea944e609d867d02be44de35491358f42216444751338c0618ca898c1d303a20a9c3a78318a25f1814153512d873604e433f83030d521fbc4528884a2571b9427b41358aca0802097c135002204ba03ac085015501ce03a800d00e5179e35986c50ea9178e029822c8a6b179c29a85e28c6f44a409546318c621d1431b5129820604040f151278fc6224443d51258c1e1162396c3a505491cae39587410e5944762b2856f2161445688a87c8902b2294437400591222052001c00500060b9488e512391221f22890c6fb0bc9447e0558831803204aa3bbc777106144761a4863d05991f963bb87e4a23715c410351199032220c4175117902a445644888668f7b224c3de481d8aca15c42b590ae85430e9415047798ef220723ddc8910f75444e1de83c88f9b220c3e65111820e04ca3c5c8750f15443e0a08145003944360a1813f00390ec61cf83b0a21705d427b51098c66157c31a510780ae08b2882c41908b1440e1c181ed0761440608282d6a1ff019c034801c8ceb025c06e466f8cea150c33750fda1fa0cbc19189fea1fb2ecc1908a129f1b0a2413e8f8c977b0dbc5de50fb8c3a186c82c50f98c920b5a87bc3e507fe0fec70850f58a920b4411750f38e8e1d040b98366a1e343c430d86151f9143c67e5861d20f143be027805303c543b601a8132a1d70a2c14382811c91) (ReplayFast.packedGroup 6 0x4a36017928b820a04c2944c56f04014a1e2a08274a50b04bc76252838aca46e2940c03124ff15ac103527d886e14c293dc46b09d12e562a091b88f6b1ed45ca41b58a3206d23dac7b5234d49e62b585f4a33b159412d919882e31db48ce416f82de05c400e519f8272057a3c7c1f1233d188e39d84b681c7166c03086230f1e038a93bc59b00c23b2293acba101c149ce3378654a4e31d843738728a4df1a2c3aa526d8dd60d9c326c64d0ea949ae0f692698eda0ec2933c0391c99499601c8206a4c71d1415352618ef21eca92fc04d00d94976372850f0e51496e3218670a4b31dac29852578b9609ca929c56d222549063b68634a47f1dac9215239900a13aa8edc841096d45963b091da8f6b2e543da8bad8a3207bc8d44ba980be03825d2c2a1054e182413b4ba18f3a1e223dacb950f6a2e0628b876103ea14c257ec76103e6491255ed10d063129c605c844a93fb1bbc27d4851827a12da3daca71157a0db43da8ba90ed60e541cf81f508e24654298831d066a133427e89fd17022e840f288508f6b1ed45d6836d0eb22bf41ca85dd14e227f40f281f5235204bc91f8ba1023a3c6a5a0c01105ad259e2a182d68f6b29c455e836d0f6a259c0f38b4117521dac1ca839f03ea46542388531099a0c7419a84fd13fa2e045d0885190a204e408e8b9b8f561e740ad4b41a4721ed65388abd06da07cc9298ba90ed6489492484fd0a1a2e6c5d2852302ce0e541cf847122ca0cd49208b4113fa2e04428839d017204e43d487b4a4ab108c21e525383e62eb4538836d0eb22bf41ca85dd235213f428689fd174a079436d885124a31c1c450c7b11141493e12f80f0a49b07cc910c0c101e145963b69221086e4592925c04b0455492630180c1226603bc2178458a48f04ec0af52458a2e14c2921c1ef1c4549060f289fca47f14345d286db0a3229c427e85d70e0e227c3d7885113f948f62b58200957b2af43b78b94a477076407544ed8db613b291cc46512cd48de06080a901dd48d60bf86ef09f121462868ba51742059c399c11d0321189e0ac87a310a1188e31387330c45476e28e91daa46702fc396523180620812917c0bf22dd48b62f98200a45715842da52298bf20f34225522789fa48960f98530a44700c48c8520382ce05840c891f98f521e6a8edc1ef0a612af655e81ef1c462af28e7c1670db6465e23584eaa2f31e3c0704abd957a2e528bbc5f9079a0384225881f0f0945be302872ca2cf183c3964abda2622af41a242998bfa0a6243cc58323d51f1e3e38878957b0e9c18e8343157a13f42984ec981c21e3c3124abda36a2af44fe806314e207948b38ec9099a04bc5d0811d02c23b043cf8ec50f8a0fdc1254ec993fa29c40978ba1023a136c7645167957a27f403181e5073e0db48b389670a6613342718ba1028e04740b0879b0f5206440cb81630126078c07680bd22d700c40385167957a0adc57e515b8db613aa8a8c0392321450e05780e08093011c02481e28b63157c2d85139839a217a3c7c78f10f101ae00a806aa2630e7c1d9512d81620382875c03103fd2ece24a8ec0915b397c7fd82831ee922ae30282a29153044432982d88267003400b8132914f00d48a848a5a39e08aa451c3a523b522661599176912f135c89c48939e0247e2448c3292259222e2ac915a91070acc8bc467583ce19d243ac1ed24312166371916e90af0e748754327864e2eca427c2bd232d1f8e2e187e2900f075489844718ed645aa20bc02d2285104e0159166852f0e7414b426b83f209aa134c1f904d10ee61dc841686070e6c181421783ee085a109c1f7042508560fb8214843307dc10c4299873a0a621a7c3b908250bfe1cd82fe85fb0e6c17e42cd87320d3a0fdc1fb05990f1e1da83c687770eec238446f877611ba23ac3bb08e913b628f84ec8893148c22444e98a3e13a23fcc8070ff11f1e40387c68f47201c3d1478f900e1e3a0e6c859039920e642c88388f5f21643d7482590b22092402c859109d1e3642c878c8f4321643d0400b900a002a3c1c8050f051f9e40287e69053215c414482390ea208a3edc8750fb51f5643a87d48f8b21d43e24837911620da3f6c88b0fd9210644588409027222c409487d9132225a425c899109520d644c88348fff22643ff47eb91321faa3e8c8990fa1216e452885a8ef722943bd4849914a212241ec8a51079207e452881e8ffb22943fe47ef914a1fba436c86d10f92156436885482db220c0b648539106214a40cc88310311f8644187e08f03220c3c048279126209a3efc8930fbd1ee644887b88ee322443b8482b912220aa39fc8ad0e7d2186453873e90bf22ac39f485d91521cfa42dc8a30e7d14f642e853c8f73216c29e47b790c214f23d9c85f0a7907363dc81cc8f4b1edc0e6477b8f6607320b6c7a502d9002e3bd800a8eeb1dd400547738ee6002a3b8c77100150d461cc835089d7147c27544b58a4212d2259c521096512de29084b68897148c22544118772104220ac3b90829103e1dc840e88e70eec23943c98742480a1dec3bd079147861cf91e0876707d41d951e38742478a8e0c5c3238148860f891a2a27f0ed489f5173873245ca897c3a5225d487e2b19112a23b15c488e42a3874a0a8a154c3a50551108e1e08422862b0e8c18a431987460c6218dc3a3063511f61e1847c86d7)) (q (ReplayFast.packedGroup 6 0x31dc6368c7118ca4d1e223861d13254cc61d183a5265f163402b822ea65b151c00a822e995312e4653c04d07b93296323866a99430e841d18c9f8222194c16d4c9d8076487a437c86f0c49326e1d083a52659326601e911a98ff00f48894c6187420e9492b4795824e1e543314c31834e0e2a19fcc9b193231fc6308ca119520cfc12d825d193e32746184c9b9936326463f8c61194232a49978ca70ea61d1c1cf9330993b0e7c0a789f498c33264997934318c21d341d08747073e46e41c5856f035a1c8a630cc9b265e329c63f833f0ea607843a381d518c20a249a38c9d193e096412d8c3101d2329431780d30c2e250a9a3cc6119364cbc653833f0ea61d1c1cf934701a64d246185347a65e326c653833f0ea61d1c1cf934726930974998cca50c5e4cc29a3d32f268e327c63f81e103aa30c4074814f11e54d1e6308c9b194e0cfc3a981e10e8e075412c825b186203a4652862f01a6185c4b2534387420e7c1c64c9d87420e8c16f82ed19394cbe1d0839f265e0e3499f8c6118fe07540ed839f194206bc0c28a6b19530e841d18ca8a65f31fc1d083a3265e32849a18ca985de0b8c64ecca9193a4d1632482d4a6874cfc6308c7f265e32840c281d503b606bc1cf8a6aa65f4cfc1d081d503b60e7c390932ea67f15ac8dc4c998072326493f8ca69933499c65483a307424ad464e874d0e8e0e7c2eb933f24ce175c64c83a10e9a1d1c1cf838f2683145c3914c99a4ce0e8c1d092b5193a00e43a68747074a0e7c10385410ad609cc6538c99268206ac391838ca683175c654874d07421d1c650872505ca1bec1a48b88a67f1c9465082e50df62e5a99ec25b0c5d4cee03b809ca6730d242e091d6a66f0e8c1cf86c306814cd62b08670a66706a487653318c2e2e4a997c1b107154cb60428270a65712e48f2531f89724c762c083dca637041c09853198de6060c1c7433fa6320e8c1cf931b26320e8c1cf8ca9067e31fc5bc931305ce327219fcca907420e8c1cf92b500724c7c64e820505c2159464f931d067d4ca601d9112a6374c6c5bc531987460e7c19e9318a64f15b41de53258c7a198a98cd319073e327c991cab7064a27d2990c3a3073e0cf298fcca907460e7c01c82050aca329498e87b5067e1a6c64f531d8e8e0e8c3a8839f067a1b3a98cc3a3073e4c4c64e931b19520b8498c531ba62632741d1839f243631fc16f9319867a327a98bc031262b15bc102531387420e8c16a82d30a860044102531187460e940258226a5db135c976439987321b7442d530f8a920f6c23dc47b09954c363b285ad0c5d1936328864ca6171b7438353098ed64892983c5fb08ca0ad4312530583e64c0e3b58532a6031d0c3a7862ea5ff022c040843ca5fb05fc37784f6a5f71d9c36852f9817602f400e52f78ece4bca922c76124894bd60fa91a8a5e707bc29752f183e24ba619d92e8a5df0e041bc8b0ea5db04ec33e84b490c31ffc43052eb9fc20f9c7ec52e98ed245ea8bac08522e94b9e19481390cfe0c0a972d2e520b21a7487452e58d321a7c82e52e38bba1c22970c14709954b7e33e86a4821f043c08581e2a5bb00bc09652db8b5218c296cc6db09fe471296bc3a3066a11c296ac3a102e6078a969c17306d14b46968846108ca2fda968c9ab08be2652967c76d2265467e02f919ea51f09d4303928ea59b183c064845aa4a304f492841a1834244a2965c0852593172c13a52c784ea022404280ee8b73192433845b78b6e14fc2dc40cf82ca0e640f392c7031a033c06987a50f3a055a963c7ab0f4e1e743bd80d102ad4b162b3866c842f010410b52af8c1e4aba961c05f02bd4b062e982769c47046c0f28190979b1b6c38347f782be1e843fb4b9b9736065a1d9c6f30f6a0ecc711898b17be19bc5ea865f0a322c6c15d8ff909fe2f745e68feca57f00bc0364bcd88c614c49548bcca57b04fc18952bb854209b488652b9809201b295bc2cf241945ce16491728e7f04f439f4e238ede388a95ac10505a54ace0a384c88ff30af415d8aa48e7f14841cc868105920c043fc873e8c47207c41e862308950896153821d044a0d0a958d20d054d3ebe91e8faea55f032415352518d020c028d7d1251cc2459a1d9c6f30f6a0ecc546891d150a19bc32f8a850f6a26f409781211da20aec52a43b38de61ed41d989ab0cde2674282865f024646bc95789a6a35f49440f2890287671bcc3da81e7076646bc3378bd50a0a197c091925117ba4abe286812f255949460b386db24a11086210817d09f14aa620c92a8a55b197c0918f30a557197c26d8f2ca3f347e40c651dba3b620828d7d1af09fa46a2954c7410e8a13e40ec8458a35f1ed423291a70ede14c48db812f0a1a4aa46028b250db646ba954c65f02463c72953c33522f61d0c3a2929ea35f025c2ee875903ce46bc3838167113e30143d78123032d46be3ac81e70bba025c8d752a59142064a928c191114247128d7d25103250ece0f383b317bd2e860b08ba101bd0ece1cf83b3063a1dbc3da853109fa14346098c0902ce197c09191af0f561fb417b52a391421c12950c03501554a7610d82a305421d3c94e529f84360a9c94ec1dd06314a6e2c6805707b9459e0649166a5331e0c4085297885618ca92cc1ef24b14a560488274a4db0e849365293805e012400e529183b203c2947c5d508b1) (ReplayFast.packedGroup 6 0x488e9d7922327560fcc9d45223a75e488c6ff83eb1c0d4ebe9d793b0a767096403953afa7564ebc9d453b1a44637f29d7d3ab080a41fa9d4d3a921254eae1fc93aaa75b4eb41f283e121a14eb686083f721754eae1ff83e721714ea620283ed210d488e9118e1d07ca3832911c3f707c2384a542c25d2445142e32682d889cb03040f1447389ca11cc285885390a620ba4dec9bd02422a129d3d3a727522e3408d8a0ea753048c08e89f4a74f26d4535812114f10bd616482f4a74b46ec12d93a3a67e18c29d0c6070a9d4e7e2868419273b4aa429881cf03a613e49cdc74b08b14e6605884630bf2112a9cbc1f50ede14ba9cac08504ed4e4e3a2874b0e454e460f980ee875f07b41d7538f849a48f29c6c63d05954e2e324866ca71309640384b838ade2e0a9b0c2ed26c14e1e24c8662a70b093c98b4d59806235628f5c25323d54d3e0428274a29b06ac097455383f2154c9a74967820a259c9324429876a129c214914d237d4e0e32e8c0aa3db00bc8f68130a703190417d82caa6ff172c13b446d88da0f443b8537d80764dee2b49112a6ef172c2fa447389ca11ca9bac10505b14db612c9230a6bb15bc9acc031040d4d2e35093499112217244bc331112d4d1e2a0827688530a0c2145313802a2292988c0910baa108a05bc015015502d605a80b70ee14b8669f933f036148ee2b791b8a3af09dc8acc00f040d218600a84228dbf1b7c43091729ab3012c0384d41820a472269fc56b24c934ee02683d88a371d8428d92f2940f0de45034d358b7e17862ad85e09a6318fc36e81fa9a531d9436a46d78ebe1b5a687c1cf2475333e3b3922499770d1c13b4045808a085265cc6cb0b6932de1168da88fff1ffc1a84c7d80f2026263dc0790b7e0d3a639c5c10506475a3dec30504591dce3de877298e31a4c9704c6d842a0b0c3f087be98c70a5466c4c5d8d8646da62ac2fb1a0511ce07f864108e531462b38672988f326c6594c3f801207ea2f2c5c10bc92e0e36186708f6f1b0c337420d804207dc3a6874707460e9432b86fb0e4a2d0c8ac820d17051e4e0fd87e70f6d01ee0948793101a0f1a021c1f700f6010c0054c2987460e7c5bc479181f200ac0938791059514e629c82ca90d730fc43585e484f30e841d18c3b05aa150c13c91b918f909e61d083a305a60b542a1854b074a006413c8993004230a462391b918c6319414a82ed074a0e7c59d4c47a3723172614c3a107460b542a19313185246e46344c29a372319c12c825b18520ffc63b4c43901a44fa2f0c3c7229a178261fc80f227d30ee1d083a326890196020814f00c9264e1d083a32569222e24a8662888f1a6c33144298b82222a19fc01905b500869ba833f088e10a44c98c77262200846284993867e4c442238429067e4cc44c9802118d9264e2148c291876175c9ba875303c21d1c0ea80e90c5e30d430b8c468853111c9ba833f266230fc214802526b910a661f8c3b13264dd40f081d501e210a466e4c3fa6220cfa61dc447067e4c446388c55187e30ec012802118d130ee61d8029185130fe19f931126ea4cc43a98747084e461c31a8c4318a230fc6144c43a6ea0cfc99880211885315663d802118a931c69ba833f266231c421a8d411ab20fac69a4c71867e4c449ba8c71004a00ac62a8c2d0ad64d2c9ac4c71867e4c449ba9331196d111e9ba833f26ee31c42238c731972343c68e4cb9867e4c449ba875303c21d1c0ea84350c5a35040788d5918aa187406d8cb898e7332c21a8cde888f4dd419f9331088e4c446398cdc888f31c49bb833f03c2075498880f1088d32de9b68d1c888f0cfc988899308534dd468e8447085234ea4c9c037067e446c687445d855a2d72223c753067e4cc40f0840d08ba1d1c9ba85d70c5e34c46288d3f0c36111c06d899298e34ddc9ba833f0ea607843a381d518e24c44074862f196e314466e8d5918ee034c65c861b1a7d311e19f93111972034c06b8c4699730e7c4c44cb7867e32646874c73999e0fcc61a4c71a6ee31c49ba833f26621d4c0f0874703aa4c446308cab01d232cc65f8c33196e318c069842708b632ec31a9347197131c69bb9375067e4cc49888c711a3a34c46288cdd18ee109c9a4827d00ee34fc69d9357088e170c3bf8005069d31c619f931103c20754074937526621d4c3a38c71084e18d46368c3f07e610146944c6d98520fcc6364c719a1e0cfa621cc6518e6036c6384c3f83c21d4c22d8c3f186a311c621861d01ae111c4c95377867e4c449ba833f26624ddc9ae5379856a279a9bbd375067e4cc41ff83e71a614dd619f83a3074a094440a536b8d7e16ba687d3311a1e4c449b5537186522c029acd31118724dc42b79359040d4dce1a48b0ca6b34c4461a936f18660e7c01c8037185a30a49ac827d186e0b7c57a5371a62230e43a383a30ea20e7c36791caa6df0e841d183a5265b09cc9968270a6db343c9b5c3f318754c461279310a6d306ac096536782764b7c9b2d13502b54d8e2b3871b0cd54c8e277847c956b4c8c55a53618d361ed29afc54b0cd94a6694c933aa6bb31441f28c3ea6b7003400b8130a6b30e841d183a505aa0b4c2a48017045d4d5e03b8098a6ab0e841d293538baa024413c5351908a217a9a7c5c10f714d362e1834ea69709348cc534981a6035466a4c718ea61d1c31a81e108b6))) (q (q (ReplayFast.packedGroup 6 0x26e33f86a88003027c000809aa7e701348ee53d7856e2b229b9c93d057a2a62182c74b0e8a1c942b88565060a09649b9828720ca37e49d4c3f920e13d9e1438f66a6e71d2c3a2872526e64f5c9d486fb234e2c729f1c1eb015203a29d4c5650c3643429b9c56520f641f459a93e3164541f62b28f66951f07cc07443058aca0c14144828723763a12182c305151d3d9e30d9070860b15943a283b103e241f47b39373060a07fc0188f6f0df63a7c59a4f6f9ede08d4717507d8aca41ec2b2857120ca1d141d881f120fa3e2c9ed8f5703fe46ec0188e851bf208d49f9507da7be3bd489f88110f0600ac0ff91bb00623a146fc80d326ad3a7e55382bd128d2a3e2b28b19163a186c83886fb21a10da65f18e9f0ade0da43a283ad0e961c942a287530aca43a482c82eb27522bd45478b97050a09ec15d82af06ee0e047518fa112be41f45c28a6b010a0a740f5829f02e64f0c0f18367021243fa9d4d0590e8a0eb43a5872527ea0a1413d8ea31f424f6c7b6823327524f9a9fad0590e9e1d14367900996362a6419889d486d32f8c74f836920114f4e33f861f0d52222443951bf817e0a821b4c74b0e8a1c942b281fd21d20da4142827b151e3a8c7d082bb237e0ec490781f100e946fe8df8b97131a0dec0548a7ea37f0e041be8a6b0152257a1b4c56504b238b40fe824d0a8646fc3a283b1241e07c41b480751d46034c4a3890906fe24da1b4c1d3039e3db43a5874505423e841b4829527ea2b941b98aeea37f2c7457a82ef05ca196c799901b16360ce4880500997c63a7c80482850aca46ec751500997c63a7c3a587450e4a15947b390091eda08d48758e2ca0133d9c2b2874527b60c147d093d326e62c341a4901a9d3f159483c4be38ade2f8c74f90090b221d3c3a286cf0c2e0eb48df940597be2e4c1978a10a37f15c48df53ff97c22f7c32d8b92a37f0a1c81083f72049402630b8745075a2c625f1c56f27fe3a7c2c8874f0e8a1b3c3a58725075a4024547940506fa165c5f1507d96760df45b050098b221d3c3a286cf075a15142a1874b20fa40ac34d823f159607f43da82e105da402477b810526ea0b5c8df801d02f60da4136940b97be50261578b5ea7ff3a7c2c8874f0e8a15bc36783ad27fe4f5c2cb8b1aa80f0a7430854058b2e1ed2a01d3f528032c341b98b1ca7ff41f4815869b16354ff69f28aa2a7f7197c32e8b36a7f3042416b53f595fe2bcc1bc8af5241e290a9f9c0d312414f861f28e809ecf1d145538a9306fe2a649078a349d3f3a7c7b393e10ae209649fa828727e54fd612c85710c3a4f5c9f9c3f7080a37c29f0c61d27c14fa602683daa7c7197c57d53e18e961d142b8856f04b21c949f48a8f27ad3d9e74f93e10c3a1d2c3a2856f0e4a4fcc1438aa31ece2cd411b8241060a4f8a9f9d3f5051215c48dd90eb27e54fd630e8aa3048246ec87580ed1ad2035c4a153e18c3a1d2c3a2856f0e4a4fd4547874b0e8a15bc3928aa31ece08dc120830527c14fde31e93d981f207ea182c5430a821d2c9ed93d906d20c1408682d6a7eb15c41fb9066a7e739fc1ff8d68a7e33a3c9f7c3ff1ae92a3e547837d070229bc9078b92951f2eac1bd8a8f241e2f829f6c60f27614f5e3a587450ade1c949eb53eb87fe39fa9f4d06707fe37ea9edc5410a7e4f6a9f3cacd070228e29f2c59715494f8e37d90eb1b554f868758da8a7bf00e40ff53dd87fe3a3a977c1eb01d13d5607c938c9d3f3a7c7aa92ef050e3d929ebcb351ece2bec1bf8b192206294a977cf5527ae3d9430b8b350df615c42b782591f3f425c1ff8e209ecf4bbc9078b189ecb15c412c909507fe387a7aac57104b241841ff8df49d3f46ec7aa8f65050e0a1474f4f659d060a248394f559f3e1d2c3a293dd046e3d947aa86170ade1c947b353dd9546185c839856f21a607fc549803905de3c6a7cfc5410a7e3e7c9e893db853a08ac9eac01504e93e7e2a0853f0e961d149ed93d927aa3e7a9edc7bd001a07fa9ecc74b06ca0d9c14e93c9811a09d27cfc5410e8a4f4c9e493d926e63e7c14e8272a6e70ec490792ef057a07c4484893b06f2251a7cfcf9f2027185c58c4f9fa0263e7c1a49373161d4f6612090eb1be94f269e4920f15313d9e59a86fb1ecd4f5e3a5874527ab15bc39252ef94a64bbc59a53738c2e4dcc80953d38a8614fc18287bd002e0b6a9e8d3d1050e09ec7cf53d1a0e609fc7c453c9946a2a8c5538a970c2e0de483953a98152483c564892705762a629b3c4d726cd0896062822481c70af407144478aaa111a239c48f08e5019611c8064a5c71d64971519f83d2467a956c50525591b5e1d086d6a6730a0499c522988be48a28e7c501239d220e1ce888284d30a0c134425784ae4f228dfc143275111ee345847aa3530ed48df47e383e246a20fcc1f90fc511c61cf84709ec73e7414a8f62a79f004c8ff53cd8ae246e2134c0770b8209a29b4c03926d14f2e0178130a5671a4c95953c98ac21afc90053c78afa15fc3aa53c58cfe0c029e1c56504c14f0604280810e594efe0f7852ca77b1d3c3a5865523fd1ba63748514a77701541ec53b9a7720fe41f69082a77338441f08e028a2b05d423b851509ed4c3e00b8141261d4ede2e68422a76b097c03953b18b0a0f6a9d7c7530e9e051426493ab80a2078a9d4c22106313cbe25384ad1e5d) (ReplayFast.packedGroup 6 0x7344478885110e1e843f787eb022e0bdc32e865b029603640f289090712251a0a5c4cd02b604e458241178296046c08b80d31272242415f93c4822f04547528dbd0cb60b9c16a93c5070a2c2a05ac5650ade150c88f9429029a02d410a84df022d08562a0934f0c3215942b784cd039a223c44287a10fde085415a8939027222449e2815b052a0b9c7d1421580be24d205ac565029a15bc2b885f70526183c10a80b5022d053606c814d03ca24e476c8909057f0b241c1893a842b05441fe8f04822f438c79482e7202d02d630c861b099a073444787a1104a017c45a88b312720afc49f813911221f740ad80410f76008c08b8215016a15ec22541cd899a1aa433f805f1271034630c85f71192231c49b8af1283a034406c860f15ee073426e8af8839b148c09c867f07361aa4448888f110a1e8441281cd0fde216c0ad939901ee4f142de863f0af60d343c94b9b860a04ac0fc87bd04b2186c2b28e1d13aa3a7c182856f03f21ef412c8b9b15ea0c74076836d0e961d1404980a9072a292439181e5023613f40cb87ab0fda4fe417b4b9b8f7a3a7c57a8b1b13aa096418e85650ade1d143a786cd067213345808139283e0db43a58745012602a41ca8a490e46079408d84fd17353d761e684b69d3f275440ec05f12791ef62b2856f0a864f7c0ff91bb001a0044018881d0f7a0e9c7ae809f1f2e38bc6c6865b05ce3a7c6ec838505b13e5e8dd81ff0062027c40e80110aca15bc2a18f9711de150c2b78565237607fc0088031103a3e5c04f806312413e5e15e80d31d4a36f432d82d9070a2a9a7aec81d0a860e9c04f87f9066e39a616b8e691bb238bc1738d8c8ff31fe44a24e698a8614fc11682d71b7a034c49082351ede3aac1738f4e9b7b3a9471f82e71cd11ef60ff8031002200348dd874f26e60cf4687809f03a207ac1c587bd063645248df8be395320acc573481d95260acc15e8af515c206e449b41f9825607e430b942686d3167455141f98256185c2b78571060a2bec0fc8231049a09640fe881d074e0cec19a8b3317c6033404f83691b1e382c1fb8e2086d3185c57d8d8f0c2e15041ff836897c7185c57d856f12862f8c6368dbd01ae363c6bb4dbd8c2e363c7104c6d960e277c57d85431b1e447ca148d911bba046c1648a5307062c3a5f1c6171286017c4ef481da02604aa1b4cf5d0aea01046368293052a4d3c7cb41f98c2e2bec2b7857127be2a8c0ff91bb046e09040068011003e00c40fc83691666277c6c785511aee36ac7058d9127b6048408d83c7253236f21b4c337163107e62a1853f045a0b5c6bc8dab05ce365a095c5650ade0c143a2874f06d22f8c367905902562ccc57d832f13bd04ae2b28be320b215bc3a290e90a8a50ac0fe81f9284a2bd417082ed20363ccc08292f922c604ac0f580ee83f315442b2881d0ade43a43a787450d9e50ac0fe90590a8607e475193ff22f607448628319049e508410d8e2d283a034c19788eea18b431417082ed2036440479950c58f6a273c1948af083f341643a290e9285a45ec0f6911f015601d479980871f420bb401584ad078e431449b8809056a448c0fc542d9eca183c589893d08c6433aa15d05903fe00e40188f331c5a0bb411e8a9297c715945f182591c5a20741fc90cea8530b5416b8383282d42cea0d87b50c1e42ca5f1c5650ade43a429f93df03fe46ec799800d00623a8c71680d3283e2f8a3dec53f0e964f6c3de836a97c7248449b823505ce3db43de901a86d32f8c1b49427a2622c62a0fc1f3013f027c0ee80e8a11303043084e3187e60ffc844436997c60da265bd24d0a8214fc8c0861086d332dc599853f0ade0da412c8afb0ade15c46ed8d8f8cba2c8a1b4cafb27be2a8c0ff8237048200340188e311b520da46c74cb78a7e2c6419d8337154607fc11b8241001a00c465b4be397c6507aa12c1f122f5507e898941ea84740ec1ff8deca84325143da941b13c2086c58483211bda034c73d541f8ade15943a787450d9e187458d904b0d36434aa0dc945056a2bb2859c36d128a27845848b21283604e42918389070a29548598b10a83b2b8415a8936a8370ecc59b5221a3064884308541995f22c9c32d8b24a23f069c88f5417803202aa9ffcaf516364fe632e8b14a7cb07945cd51c79b1e0ffc783507d8a8615043a9874b071a0e540b981a509ca028413a93f906d53d9657382b512792f8e1828f6517c53d9e05483949ecb18747b24be38aca15bc29f93df237607fc006803117c60e9c7b3822b20f641f27b3cf670a7e15bc2b293df237607fc006803117c606e49f282bd0b3225127b3c53f06da15bc2b293df237607fc006803117c60e9c18e8571066e08b483d8a93152a26fc09c907d0c1e06e47b38a9b12423a7c2918389070a28d454b90b38236033a83ec5410a7e184454882b5232624827b3cf671bb541ee12091c69ecf2a4c32f8a9c9bb742cc1ff8e3097c72a6457a82411c62363c8e3836985ce1ef46ed430597c60da4182907d050e1d141d6874b0e9e15bc2b287250d9e41ec7b393fea0fb2f8c1b4830520f950560a3941384360c6283ec745075a1d2c2b7872516321d141d68b1d0e8a15bc3a785650d9e41f41d686fb20b6504658d940f95ea0cbc4ea43058ade0c12a06c12114994fd615e8908813f150429f87531a1e03a427280bf0c21)) (q (ReplayFast.packedGroup 6 0x36bc15f9146a7f34fe473dce7b17254fe615d819d20fb25b4191895e822f4b9404f80d1022e0c12557c2bb1305067615d898a822f00b42a285410a7e15bc2b2824f155e019c07280e727f2184408b819d01060e2c30cc17721fd045e2a2853f0ea6078c08b8147221a0f740438456822f15049a785430e961d1483e81170c314fe607280e7005a1d3c3a286cf0a8a1d4c09591bf03c6021488793db89c614ca9e9c1ad07294b96875809e9b5f4f5c9728699051239e204fc0d1016a0c146d7809e96e32dc415689aaa6274c4c9e988f3064623d29e9c329065e256a989c9750f6a0c84481409fa262027a87dc93105762b6a725c3311201027e9e985652786150429f87530e8a1d3c2b786cf27b6027c0e881eb07164fe487d8e4b06a64c4c13a53f984360a748e58e4aa7b7117410d829d27b62e4c7258e7b97be0c8c5d84e4b9c9639ec13e8f82a7b70aec4b6895f13160c8c9eb865d13054f5e73e828920b94f4ea0f8f1aa75f4adc14493999ace39e41ff8e6e9c970a2413f8e4a9b5f03448988daea707242c478811b12914aee95d87b516fe0ca44fd52bba5760cbc1918a04a5772eec1908a308f2312b417d863d0f2136be06880b5237615946d7445d88ba0aec157894ea1f7501415790fa9b5f1d3c3a2856f0d9e15c49e1854125764e0c10d934f172636bc508832f17bd4e0e3a787450d9e15048e59383269e36ba9c1c74f0e8a1b3c8e5829d1b5d4aee1578f532396086c87dd40913ce0cbc59d4f53a1f6412c30b9048943b28746f582371b31287612082351ea5134e26984d9143936be95b827f1f0236bc1ff8f7aa56f508c82c40d1a4420342844d08901dd4a665b982ad135920960418824955f4504016882522821d4c01684172571248e55782bb055e0ae44914f1b9e36482c15d8926a443096487551638a261c8a7cbcf97055e0ae4555514982fe0daa7cbcf97159144e602b822aa26f19fc89b919ea1ef11845e5501b8cba048426e8f2ca02f196c9c14cb79e6e0e261448e40857f07bc29382be81a30c140688cb707113a7e71490f71c0504ae0ec812b05411dd670b8e2f07ca382a1d9c3b3183105b60b6877482eb05fc0ba8392955f2abc49782ab12a92abe15682b7155d0e261d385650ae214fc8ca8389202e09340fe8e9f2446114c226901aa23f240415689eca23b25941568b3ea1d3015425f83dca03746541d387530e8a490c922839309c612fc0f1843d02f6209274fc5410a7e3a7c30850178aca15c42a1853f0ea61d3c0ff800d0022488c1ed83dd097e114c30781e30456405c18d8342a02f0d5416c4389a32a0cec27081ff001a0f7491140d181a20c1405a8cb70aca15c478d845d049a0e249114fa39f46077495d4fa38ea61d3c0f192b706350e2630785650ade14fc3a587450e9e0e241ed81d103a607bc00b82a1072a4524391831b0a4e1b341a0461986d61c8c0d6838a8b7b1fb43d5445d88ba26221c4c3890b7a18627cbc2ab16b93c6e9eb920b125d1866307875307be463c00a86189cd3185c84a4ddb9f463c6a068c305016a39a4126831d1f2e405c1d3833501a20abc15d85650ade15c480d895711e225244a5875b0b2e137c6ed81390cfe1aa44ac8885070a1fbc4a690e385924f12862c74b0e8a4d0280dc53f0ae2159474fc60f232a488c2de83d69bb7177432d8ddb1d3d0e2630783888b7b183c3a984bf2762005406285bca02f3e5c05a82bb0aca15bc65b874b0e8a257c4c585971d3e4d044c64f97860a02d473482af057615942b785710a7e0cec65b8f96a0273c147978f349f47187430d8f329e373c6c30b8f189f2f1d3c3a286cd129e183c27083d724453b6632f82f69cd30ae415782bb1cd13a96090865d1e6a185c79b4e6983fe00348dd85650ae214fc73483a7013e248c30783db24453a7e2ee865b21d139a68dd941f124d36f633f87990f421fbc447830105922c3c1c28b351b1f1d5c32d86a498db1d5c33f8139227102de00680b697370dac1c54af7827e0b6206cc0d9163523261978a92918f3d9457a89d5116b086c1908b0091670af44a04825833a02aa1a6c34d05660af449a47bd939a0acc4df4793952618fe1598ae08c3301542decba5229e0a821c4d3b107ae005406293af174a0d64150434d92420ad454842bfa7260e5210ac8ef056a27320fccae3056a24e20e6c75b27a505360f9853282570d640468ba4816b0c140fc80b5039a44c42b7856515f6150429f83a7042a2ccc0a6825903fa0cd49108afb128604ac4ef894300be31b20a6c56f0aca2bec1d3821516662a8c0ff91bb0062027c4a1814d00ba277a10ac5650ade150c19d833727be07fc8dd800d002200c404f8e68839b02d458c414d9b1e38ba095cd8f1d4a034c71740b5816a44c4095414b91de0af44df412b816a04ac0fc85650296275430d8af5065e41220a5c5650ade1d3c3a286cf163503661918b00816b04ac0fc83051736036405a41178ea60b5c16a83550212078a06cc7bd04b20e9c068c5410a7e488205ac7bd04b2159405a861b1c3902d618e83a70f7a0cec19a90b30c3202d44e788ef13a20ad433f89cd0c1e275c06889cf01b20ff488e40d18d52223c412939901a2036632e89d881a30f9c88e40b5863a0e9c3de833b066a42cc0fe82310c32186c2b2856f0a86154406880b501b2137c86540d986da) (ReplayFast.packedGroup 6 0x29c2718f5d00362314469812d023a376a7aec60f0e9e476498790fe89b313644f084db1649136626f84d8903b04e433f81e5291d026e04d89d50136207458d409b8136494430292a7226207d48d3831d21663d7426cc4d913b13d7630291a703ea49449539131063a42cc40ec4df0137026c40e89d4879f02c41e78b16827b04f47ae481d81362c6c58a8af5281e1d6c2cb881d0e61026e302860d013e16bc307893f24a21d14953913103ea469c18e90b30b2e1d6ca4989d713a2148c33f809b110a52543a285f7220646844e9839913c552564ec89cf136204bc0918f18a927469c1b69131063a524c49c894102725242a49c05f226e2bc43988b04a92319fc49b948f024219740f286a51212221c88187eb05ea24ea25ac889096a195c96f48cb9196153aa47c1210cba4d92a46c21b028e44f4a45c6530635004e0098206a907086ca45814727d20c6ca418c70a91702fc10d91b9040e03a400781d1174a0b4418d548984360ce41305487919e153a0a2c4c7098605141ed548587860efc2615371a6e22c6aa41c3c30ca6153a953c335254e086c4035481801a081aa3fc8bb0a9d2346468854ea82b0cd4a0a547d91a6153aa3dc50d0a6112d6340813d0e961d3c42087f3096951e632e86a6a8cf191c366473182421cc21b4c59706d1494604f82008e6319740b046aba81a273c4ec8123136112d625a925108d20b1c32a46a78d561cc435347f98ff22cca397d46716c1032e06581e28d470b2433f82f30d461fa40e18ab08d470bcc3f487eb0ffa221c1a8872f0d452ac63f793c4926324c415b82ab12ad24c655882ad12612b4e32e865b15a551de32e9418a89b513451a547592820ac454e49c193822a9a411c4c91046130aa39c08904e951c6865908f07ca42da1e7c13d079d51be32c865b13ed51b636d816728d71c14a34c8a10321519e5af865916b15196a2a8b6d28c7197c3da54618cbe3cda5d0cba1112950c63ab94310d55515632d865916790f3e1e68681079d480e27e923f0a1a29545928b2f03ca0474901503fa09240fc1f29030a75b4eb485883eb2115252632d865915f1027e4a49455013d517e08e8194a2bf017c8af5431a8621c229b2d3650d4951761a98272974319fc1cc41c597420dec08d81c5039247e2a2dc19511421c225d0c1e9012e046c5d042fd8bde18c2166c7ef0ffa0bf414a82cca8b30cec2385457a8ae516449e82ab129d51664939457a8ae0adc1588ae6a8af2a641568aaaa8ab159431854539f3a0ffc7c84aa9828e0c6a4a4c5ef013d249649282b705562522492c925055a2aa2a28cab3055a24caa27caa5128a0ac4576544d92120ac452049c1928e0ac457747bd8f7a0ae415789c0a8971c8497a414b82960ae415d88ec9237246c51e544995ba0adc4d65447a892511c5375449823604745cf544782422a0aa06d447281a290aa23c11b023a2be236fc39b0dbd51165b88b32a8875074a20c2af05762522a1fc3370d9d246e52982b7123543ee3fc82b921f5299e533811d16f51e4e3c982b9055e2aa2871d43f055a2d2c8718b54a87f25cc4be90e38272438aa1ec65b0eae1e6c3d0887d111e1c0c39b86a495b72b6c15b89aa9f473e8c6d7541b9d3a1a6c7504a6192360ab45304dbd95f62ccc5838a53027236f40f2941a839b165c0e6543b9ade3a741ff8e8aa837046c0ad53498e8a1d3c19d86cea453506c8edc2af0576255a0fcc1f9137b0abc15d894a91c71b6c9a448e1823626f23fbc13923f11dce286852a879f476c22540fd89be136c6044095931202c429181e911c623845d887f7073604e48cf87990f3e1fbc40f877b0f164f14224844b01fa01f406f83cf008a02543b9515f827650d4423d15f02bd210e22e8f649047050424144b782720f3434084b71086211c41187a3245206fc0af5439a72210dc912527d83e61d14060927d01dd3e667cc83e51f2150de9d69096a86b137c09d9434a5cf04e49e247f793122ec4508805f02724b9c0f487f6a86b0f34a19c67d096d50c643e8886a3f307948fc815aa3ab143c27c4e9fa3aa3a7a448c59709be22427cbc45d1eca2c625f1cf9717c62c62a17c37b14f5027e2b5809ea85b284415789e6a85719fc19486a8a85304340f1542181825082a11d13502bd5086041808709ca43a422b541f8dfe1bec82b540982be4ffe89a86a48fef137c3fb53f9828e0c629fac4e10da94fb689182689d2b0f9c74a48918eb622429eecd7527ba3a8a95ccea325723a3a5ccc96508c22e6285fce2d215e0f9c85f40458af601129b9c1d10a6524fe232845f127d4b968188de507ce40fa95dc42d08ad05d60ba84f883772bf459a419795fa0e520cac1950376065a844c65b0eb21eac3d78889113e3964384873721110586355888f0f4205760b081bd02b94ae61f28e94a38f070c0c84daf9b5e2aea8d1d1c71e65422630b86a29f472bec15b89649b5f2a4c15d892495ef2bdc15c93f495ef241c15d8a34869b248c1a68aa312860ac457543059e364dcc58c42bf87b6031415040d1a272015c9f6409f81a244c404f411787ee39ba05ad31305764aea04fd2e5013e034405a8305022e0afc0f985410a7e468c84442bf8aca1d3c3a2856f0d9e093c018845d02562bdc9fc82be95ef15142a1874f100e0c647d18af706290afe3a98f5325721d3c3a286cf17be)))) (q (q (q (ReplayFast.packedGroup 6 0x99c12982951d59047e8d3839311b219bca06812f1b7a44c418e8045013e047c19a88351212295c52281e90f6120d664a8c970c0617fc3a5874f03ca20ec466894715de2c9c58580af0272056c3cc879b0fde1dec41a93c502c6059c163836b1662195413a809109f211a427e84b0919b07943ab87a312722c0c42ec4611e3920ee30085ff0fc223343d8c7570f4704e433f9364823f469c1c988d90cde50346de836d22620c74022874b0e9e0d0ca26811f138207943ab850526ce3b6477982d10caa11a4258883b0f621e8c42e4ef3813e47fa6dec09b2262469c59184dd24a20c7419a8dbc9dcb07442634ed987860efc63888d49a63463410189dd806203b24edc36d06e225245864143862e0c540a1822a92930b441b2c36527920d9a4a0c12f281a3bb246fc17b04e923760ee80f0919b23348ff48db83ba03ba463c1f924a11f8646f854e819f0dc4067451b8be21c8a0ddc50528d5047ea3a8ae88137047c4ea809b0e8a3b5c04d8afd008a026c08f81bb0c26027c45d89d9136227844e7812f0cde1974091844a83774bc43de411f81362bf43a2809b1dae06ec3f084e1008a047c04d861317c6231c589845f0a35231e0f987450c16030429880f101de019c1ee92ba8a37047c58a8b1d1492047428d8af48fc31d140a6809a8f7f07cc3c9c93f006a4e4228dc37f025e0e54778411f8376026c022874525e2047c76b87e0823f50949788793066e231c08f84db0236079409c81f107620db4a12831d02b61e6c3f58ed915fa1efa0ddc09b0c26011404f87530e8a146c2a4854b0a9a184406081bb17c607cc29980f101de019c03485af284249f487f91291bb6236c8c584e291b7292408e8b148377011428d85490c26152c308809b03e248dc46d87450136509402281bb0f6a07c428d85490c26152c30880c114aa046c078812f04be49f46ed48db8136011428d85490c26152c30881f1246e026c57e809b03e21d1429883b1284a14cc62e88da8a37026c57e87450136237404f866d166e184c45d87b5164a197c090851b089523763a2809b1dae026c57e88dc842b196408e821491bb027c33688db813e184c45d940d025e112c46cc94928ee2bfa225c6131e6e185c22548c795c60acc54a48bb8b8a17d242ed1c702b51f8651a82b314811efe55382b315dd1e9626e92ed096220d441f451b9dae04ba25ad3b118e1112e79a839b8afa16ba10ac6130b6e165c79a41f9866a50920ddcaed05662a9208fcae905662a7208cc60b2741026e0228613069a210c469804501361d14309834d10860854914875b09ba44c48d3831d066a0db40fc9443027219fca4881e9291d026e57482b512810116928809b008a181408c92f11631046602281190e8a07cc9ed41198c0a026c4ef860501362ccc5919251008a027c46e91d90c12183430787450e9e1374a418b07023e04640f28ed714a5047e5998757023d0466302809b24a2011407b8b2304620a4c06682c30fba03cc3078b1f0a4617dc0dd84dd027219fca47839b0582223c44287a10fde216c0ad93c5023234c21e8c4d703d2457a022c6050136250c591809b0c0a4944022807d91a62c62022c6050136277c302809b1666494426e80f7008a01f4595411f823e2cd2022c605013603dc022860f013e23748ec92510c1a1d3ca468b0702720e6c0f484dd163e02c429188c7233e051459a879908ee146c3bd8b2d02ce294a160c7570cb21a92022c60f0c0a026c58f80b10bee13344ef81e9008a1384595846100be0f3409d844b10421e7457d812102b10116302809b166613349288045165603dc03ec07d166a0b0408fc11f163105b628b8726823f03dc8d391a11b7901f609d81e9013e181404d88dd23b249443ab865900fa4b7c06d942281ef0c74a13407d8cb21d5c33e813b03d2183c3028b1f0162148c46d88d90bee1efc583839b065212d49b388210f4a217407b811d023e112c224807d0db61b741e8816c8f7f1814160d2a716310116266860f0c0a026c58f80b124a208c414985f708c222ec58383290cfe04e48cf87990fde207c181844b008a1efc3f082c0917718143a788ba918f1d5c32c88bb160e0ca433f93ff233d22eea0a8b188147051ca458c708137494404d88d313aa494404d88d30146136c58a43cf9e46122478340a3813649443a283cf03e6231c299860d0c1e13844eb89d907ae276c22f860f13ae0f3445d81f3017e1d4c3a2922527221434051918113ba43fc235810f2169231e1e781f30e8a14cc928809b079e1d144638ed78a324892463c60d0c1e13841eb88d3118d24fe3a98636918f04bca068b171626117c1e68f0a879f494404d88d313aa1d1492187451dae145c2958ed70136027c306860924a2234ca4386670a2e1d2c3a287270c1e24fc589874f09c20f3c3658af5025e50341c58ee10642231c58082d106290f3e3a285f70e9e1b3c19c8b01079e24f276bc09f0c1a1824928809b11a6521c7ae930f0d821afc3248af5072a04bca068ed71dca0b74779530fa4a2026c4698b1d162a2bd41ca812f281a197c77c90b386fe29227aec6050c12027c2fa812f281a376a794cf2b0c2e3ca2469c1f525d1026e04f92510136234c0f980bf0e8a4e442999181014622ec7ae84e291a71814306809f24a2026c2d781f3017e1d1491294392722146429991810146) (ReplayFast.packedGroup 6 0x1814307874b0bee22fc5188a1b120227ec5198a0b23b2148c15b87570dba27249538a050cfe1b7c39f8a2d0a2a28a20a5c745039a483c1b69103234203f4307801b0bee0aec0a5890311f6241447b92a70eb6148c2ee946f0dba23d45d08702839b027c0e68745104250920e6c0fd0c0a006c0e68a31137624048d3913103ce0adc04b836d063a27249538a0513f60ecc1c28a0b1442059432e812305ea16f40c643b38c0a073407e801b120226ec04b8a3113f628cc32d809f13762884097866f024646e472041cd81fa183c00d809f0e8a17dc15d814b120623ec953875b234e07d429188f506da19fc47981cd070a23dc36f88ff0a1e14c20e6c605117624142ee890311e6241432d88eb11fa04bc33781231e6d03f6302874501fa07348d381f506da1fdc8d08ed707651fde30280fd039a44c48d381f50c1e2fdc291801b013e2a343fb8821a37248840dc47f7863a0db44d5807d254e2eec3da83b30272046c1c280cf1785073607e8745039a3b5c3a287b5013e18148d088bb2206006c15d90fb135e25fc95385dd12ea0b244ce866f0242197c80f92b51e6d07360e680fd0f6a23840978afd0c0a027c45d839b1bb5073600d82bb01fa181404f90fb123a469c89892a706da0c744ba87b5039a0e144bf82c911420bc608d813903ca056c3cd87eb05e1073648e87b50236181445d89af0bba26bc3da899d025e19bca3040fd81fa1d1492140fd839a231c07e860522620c7492892a715fa20ea07ec8c72262469c30281cd0036208418e836d01fa232c1c28b8712ca29bc5bf944702ca025c3fb48cb863a20ea463c605039a2e041c441c580be025c0e2483b96fe29bc5d58b9f106b1d5c41d4821a54e3e8a1c4c09f1176006ca23812f202e19bc79b91b9071107363a281cd284a20d41a1809f1041231608d812114e9217626e948e9077079426e811d0cb21e8a41ac745118e07363a29243013e18141cd88c522620c748d3836d00360aec30785f710760e1441a895b12c224344ae813909be117c0e68165051247e408e8962906b469c1c29131063a0db43ad82bb025e232c26f8139106a21744888917278a197409087f10fd60bd2465c36d0576243c4b7896b09be165c0f2811b0cba059479a86a70e3a223c79987af0512063241dc8c522620c7400d82bb0c1e17dc41d895b12c225a426f88ca9077027c302839b117620ec00d48cb88be17740e6483b857604bc3378ea5122e046c41d48c5813e4a9c10048a1899a145c9cb485d906a0b24488483b933e04bc33785dd0cb63cda41ac1e5027219fc08d948f02b625ec3cc82c9156120863a2942504b246e40dc4807806e01d23f0cf8d1c911f7614e88068a2711dc28984f6896b027c103411f91ca0aec45b40f79b5e0ae47d140bb95ee246a03ed0fb15b50116a2482b9057624ca00dc09f01ee01f492885ad0e8a1d3c022811f0daa1b3c00d854d0c92191c9848631247e50e421b812f03b2077405d80ed022643fa00dc6010c0617fca3e947f279e23442a7930909c20f0c1df801b11aa0f3491f850d118a04b446b811d08d63c3208fc6030b5a0b3425a860107ae18c412c811e896b180430184b4859b4f3c1034045808a03dc03e925111a616b430086030bee275458a82cd096a2c5c5738b13127a1ec623081e900be102225ac7450e9e1384a338144859b01f430085ff013e521a04dd3d507b501f604d807d059a2c62204c3cd0276136c53888210f3a204c42081590812125c25942cd81ee027c978820080fb026c07b804500fa0d32110d3ad286d047e0768435244503de07b89d501ee026c4ef923f01ee278408f809b13be4c1489891a7261231744d889d9008a27344e7812f02461974110411f81ee26c404d89df03ea469c4ec860313ae27843a288ef139e04bc091865d0a6246dc42e40f781ee047c58d41ab82ce1dea08fc0f7164a026c599804515da1d1489891a7063a0db408f91a122062cdc3378b110f6a197c36e8121059a2c2496b944f261206ac11042cd82720bd416482cd0fd1047e07b8b2514aa047404d8b3309b2469c3018b210a46011457687b5025e047c98491b70442197c5c08b36844307d402285ff258e44c404f8eb9052a08041268eac823f1ed4592811d22620c748d3944f128a4b5c5848139019e2c441c28b370cde141495692d7161204e48d3836d22620c749f280d3240503de08f809b044248fc07b4221823e48fc04d80450e8a088458c42c58a92152c30842219646137489891a1166a236457d875702423b5c1a68943066a07a43d18b06823f047c52487b115fa047c1108341281a04bca0782c50c062c4c49e84611dc108863a7811f0f62503c097809f008a0b1457e9457096a2c54a068745119e2bd449e91ff0cba25041108649236e0c5c0e88530896b50341628b15013e233c57a893d23fe1974110838b248a0b443a781d1049a0c6a110c74b008a17fc04f88cf23fe276c3018b130a462b9c4a48ef904e62c343238eb1019e0a5409d8ea9162e088425a47b1823e0b1430085ff008a027c3a58745281e0e54097940d0cde236477c8eed28060d044a488cb21661f82162c09b1631099e0c888a11cb1047e5c081f51b7a137c2ff91a72262026c022809f025e503433788d90726047c1a380cd26124b1c75c820104620b143ee912323823c4c2168e4101da)) (q (ReplayFast.packedGroup 6 0x4012224d02d1dba0b9c80043d193ea26d41bf8a1487671974a378a248733074446e438991c21ed21aac55f07350c062a0861085e719248de4083810602040f1410d821a0d5416942f180a20f6a160c5cf04e9099e04681e2838b520411741ab839e4a42034c09f00d2080204ac32f156d01a604a809f040e46e403480ec827b0ca441a409b83a2236a04ac0950036026c07e8b81027a026c00d82ad055e240430188fb0a460aac4768903073a025407e85f7120a1d5c89892d7063a23d433f88fd232a4bd4266850d0582238c47f413d812a026c00d80fd13de23c415d89ed170204f491f89b2827b27944f891a706da23c40f389e925ea048c286819113d503f647c82ad13cd026e04a801b01fa026c0e2813d126251143018267073a0ab44ca80b9035648fc48e41aba5ae25d409c91310f6a0c7429181e50236465497a84cd0a1a056c4d381ab0f31099e04a80fd0136071409e9445003624c44ab8b75234e44c496b836d063a2d343da8139247e298c4708b6d232a025c28284cd27c9071600d809f0e961d1422e8215038a0ab44c688b70eae47fc91f8913070207944c1811d0a0a1964a3689870a1a14c40e784f708ee11a43d28984838b253c00d845d042a2d843ab923f14ba0e0404b81c50bae2d843978b59023a1414a2d41c5a47e29743018b57016207a42fb86310b22118402f84df01be1e243c287871026207c3d4840b08920f14206843916b213f4a2f409b812a006c5c0845d042a026c1338b3b0c062d5c3a2832f247e145c52e852b099a0712133c09b012a2e044a7409b803602545c0845d013e0ab445b91ff013648fc489409b830618043a7875310b2180c3a587450a2e17c429593930e52491427186490c8e0e2c0e781d106d6026c265421596be0ab44c5413da2620c7407e809500361d142fb8267055a04f410a911d0c06137c4b4896112b61d5c291867f12c620d4160890d110a440c1cc895c827b006c13382ad073a44c418e809f05e20cd4179860309be0c044cb88b912ee02e48ff813d247e247a09ec1390cfe265c291874b0e9e079408d815b0f321fbc41e877b25ce04f40b382c7134626a423b92728603027c00d8267055a0bcc17884df22620cd418e91a706da48fc1ce87570c0617dc337812f060219fc1a68d8f115e245448b888523fe148c80d87ef10b6138c97386db058e246423b93bc860325bc48788c5255a07940c8850d12e10bce89882f1066a006c13382ad063a03f404a8745135a25cc33f84df069a363c530888522061fbc87142f18036099c15682ab22620c748d38095013e248ca2888b123fe48fc32d875706da0e4c48381e5023606449b3892d1256143423b92fc84cf03f404a8267167e48fc04a913104ce006c10a831d16862ce452c88351679099e07e80950036099c178923f22620c741798a651216296c3ab81e90cfe04e442e8a5e85e7180c898831d09be0bcc180834d823607943ab865b0f450c064ac81c516c90bce4a58b47038b11840e242f1a2620c745b9895516961d5c0f4867f027221745b54267a2620cd49284215866a24920e6d15904e9064636d850302ce099a0bac7e905e5047e0498d0e81fb025407e8afd023d052e13f8e52823f025400d82af0c26027c45d811f16ea17743da809516ea027c5b694650cde04849328f36823f047c00d82af012a1d1407e8b61244a3b5c27e850d16b21cbc52e8b5b03ca0e0408e92d902ce51a208fc4df234e0db43a2809501fa509418e875b013e184c45d801b055e489476b84fd232a31748a6811f03f2052c5b78b4f16862074532414b855e1774a2a90d30c3a50c208fc01b055e0ae45568ab3042a28da07ec01b05760abc309834d108648a48d3913106da0c7419a9443129603f48d0838512162534164811f05e103f600d82af0576184c421834d22620cd44a581390cfe510c18e91a70eb6256432d80fd0d4a047e26e895081fb25642ee836d0e96221444387ef10fa0c049718703058e0b2427e86db129a254c0bf836b02ea173c94a40958c0a03f404a8a11012a03f4302860f0036027c15d8a1311f20e6c57e8a0d08be165c45d8a150bba433a04ac19115fa18140a580fd012a2f7a051c4e30a550256302801b09be1d3c182809f023e47640e6920b0c1a183c14985f71796262487b805f07a202545ed821b028e028c18d83db05a200540628ba4839b0cbc5c941918e8a490c302814b01fa2f7c1c48b928297052c57e80fd00360aec0ce814b03224594489419180360aec4c184dd013e181408f91d90eb60c143a781e5023a073486281910cae19243d1936712da261410d8aa8839b006c15d898309ba06443ad860f130217dc2eb859708be187c439888928f2257a0c8c32f12bd052e3a2814b1dae006c07e82bb0296263404f8605023e476445d82bb130617740ce87450a320e6c979859709c6439437484ff130d052e0a580bf013e181445d80fd032229f40e68bd48323027c07e814b017e181445d819114fe2f5c0e6c11d07361efc6ed4191813e03f430288bb0036177404f8395274e04bc3378ef708960df432c8b8c8297006c15d80fd033a26344898aaf03ca0e0426e811d0cb21414971889b113e20dc3d784b1032211a40b2816712f2261c28692fc81fb07343a28ed7039a03f400d809f02961d140f6917b063a483c1b691032342) (ReplayFast.packedGroup 6 0x141e28f86f90922141a6d7c08301ce21726aec1f300d934de00e80e72251349e040808708b1103e291851f0b7e103a208c0790821316e6d78d2707f20fdc1f08c5b1aba34dc026825d22d536be6d78c5b080a35746d9c56318fd36be019911a8c831dac29542cb8c820b2a6c7c763075936263338669023135b61d186890ea933fe33b874f060608241534c9789be44da44bc1e900ba225a4ebc60513ad325626f942a9787015c5e14c018b4e16842a74bf78d0e1b3a5efd0ef045d2f2e7c78f9307e636ca5e1c58d07b52efe34784c8977b0d6c9604bbb8a8e15042da4bb38c9a0b525d0c3e31b8d2e66151872d018a08b25c3c65928c52dfe327864b0ea92dd634587550c9e132a5b9c6050eda18d45b0913096cb47742c082f100ae44ba5b0c25b02692d7e2c1822c96b71914321875496af079c1c0809703252d3e373836a853302e414c4b4d99fe078a5a3c55f0b5d2d0e34286830a9d2cfe0ee845a9673180c598c76b0c69135e09d84d728652c9e3b49424964307a49614b038eba1c8a57bc72103612bbe260805507b92bb634384c895b7151c2a58483002e0f6a47bc8f715b3373c7fa83ff1fa9249e4938ac891ef23dc20383fb1b892b4e2e4842295870f5c28a8ab38b121d52555d3c70b5d1efe2a0854b0f7d29ee5698a7a887f10fc9bd843a915f22bc822483b9076257a493caab056a249a558d29b054e183c28a4aaf891e129c86f47bf8dc61efa546c01d241a012c15349499292481c8094a7b8f6a2b4432f8ade94eb165c55d49619732119422f89608c4b1d6c3124a718ac216bc2a4933494cf159c9af85f494cb191c23e4a63a2ca19ba52dc8ff0b0216ba52ccb15177a2e3251ccb15155e2f4a4a4c9492161067658d819d17bd28de5c982bb12bd28ce2a482f092f325e47eb8ff9095a3b2a518c4a91fa528ae29f85470be901be0378047009a116a49bc93715f60af45494a2987ba014422c4a1ba8022bd2506c5970b362b62505cfd71fde125c7654a058b8e17d24f8c74b0e8218ba4f7d0f11f8527b62d385a1230927ae2d185a92309276e3b3853293af16b44e0c7650c6926ce2c085b2935715f49b5499f877e267a4baca39159a0de456148e3a07e238c81c83e12081019601180648b9f173c4ba494b8352252a45bc1e9116d268e37291d488f71a4c9fc446d8b1a44e20a0c14108f508362ac820c876f0edc236458788ca49da068c58701a124ae314892a933f16142a74995932a41fc1f79092932b0fec1f190b8931701349d8498587c60fec1fa90b88c2315f4308498191263c0425184891e4925fe017893e92f7012c4aa4949a1be125c79a48dd929223748f9497992f23b442538ec092f312ac2548fda92ef07cc8c942298b0e08a24bac587280d1cbe6e08fbb04763cfa269c72f09a525c66b683e51ae525be1ff83e7218125ae03f934c893f123424f90dc92bb129424e848b1e41256e253848f1c4d255e76f8eed092a3b8a4aac5870455254e4a984ad092e41424a9d03d093240ca4a7c94f1b06362424a8d90929f253c25684971c4d253e70584991c01252e01a9110929347cc24c84ad1fa5250631d866491ff23fc7e889411b8923fe47f894107c2371a47fc8ff1b9525061f683f91f9d24ce7ef8fd507ce373a498c93108060fd46e249319b960ff47e84907920e3f92496cdcf1fea08ec7a4492b8afa24962af85b2923b247448fcdcb1fd20ffc7e8491d923a0fdc2028dc4923b37441fc8fd892370e640d580f109ca0bc248ac9151ba2371c1f28dc4922b4bac1f983ff1f9d24468188de507fe4122487cf0507f2363246bc8d71b6636ec1fb8db691af514c20288d69217242c6fc8df107ee37d2485c90b080a0ffc830490ba7524192483cdcf07f23f52481c44d22fd22c632988b091ff0f9c7ee48fb9f6a3edc1f38dc091ef37441fe8fd891eb173c96348db91ea236c7ec83e11fc123d67e88fdd07ca3fa2472d37113a9238e81f83f707d640ba470c10f08fd18962cb862491bf3c8424a8f0291bb2ecc76348db87d60fdc7e748d987ce3a4a46bc3f91f2523567c38db107f23e22468c3c911be478a467c567271523363f682f486a34f140e183509197137c74f414989760522463c4df233d22e626f88b8918b39cc0698de48fff26341bf895e836b07bc0da47f1866a44c2399c5050e65033e08d813906520b240b280cf25ce1ce43ff87f0820700bc081812c90b321644b648bf86e20dcc53f419186fe064245cc05f02b922de0f289128963048432f84b09163044424148af9bde0f9c81e48a192be262c19788f890fb425c85d83e71c41216642c8bb090bb00b4036485ba0fa262a42cc2b51689210e32d865d133d20ee5c982b5167520860f7853286ab18a41aa481f9316479c5ef481d94224de447c47f7918a299a30cc109285105ee0bd86188fd307cc06080ee84a70c5c129831a8f7f19c439147a5a0e6185c838477b8ef6187430b8e1e8ef7387430d8e2c8e7f2e4c5df837114f51ba6374873f080a0fac708473f9c520fb485e472f8e5e0fec2038df08e5f41941fe8df889a741dc83183ff1bed133e26784d509be136c60044cf89a6288c2678a2a8e074ee470d908f07ce42da374ce1b21960fcc85b46df9c36423c1ff90ca8c3f15841cd45bd80320b6228ac58507ad11de0f9852e860314fc180444b85c6))) (q (q (ReplayFast.packedGroup 6 0x7c62d851f0f261ddc23283c30c06206a1e1c3c316fe116c22c847d07a61552294c51710ca040c038801f18b6147c3a287470ece14a43b587930eee043c22d845908ca11fc1e98c030b5e177a432c10318b6147c0e989db0a661dac3b087930182209e3bb84651037300c609865918291e4e291851f01ea2f9a3bbc999134e19644d445df8eee354421284a11a3d155620d854e8a37352424a84990aa9107e22a84570e9e0774265439b82fe27f20c7d39f17e1040e20f818f0206148c290839b039e074c29381f509f21d2c22c8bc68737107c1cd876728f5107e0c78c5b0a3e14845fe841f0a2e304432f8ba28737063c62d839b0a1a147c2908c0f0a2e2ff432c8c108737063c20f8103273a4bd40c783558a4614845e3418f820601c400f8c5b0a461384413851b06aa063c3bb839b01ea21945fd439b88b211540e983d30a621dac2d7418f86aa316c00f8071099a040c27088270a3613f4286851901ea46b41cd851f038e07040e58a2f1516269c08e805f02b21e6c3d491d3031d0d5662d801f00e2040c27088270a36147c3a2924306aa1ddc293850d01ea180c1cd8c13145e2a2c232811d134e3244060879281d700d4075439b98b6147c32c865d174d03d6291851f01e90d56291851f07360d54309860300d2334c67085590bbe196437c8bf30a1a336a28dc517248a4bd43bb81d30a362e7440d8458973b148c28f8bc8904f209c2708c5b0a3e143428b8c05180e196c5ce4bc5933211946014827a5ea214c291939f1789040e4138419179e040c290852325ea2f1a5e7c8270832040c00f8c5b0a462f3c5ee84e10a362fac5fdcb8717f52f765e788270832040c038801f18b6148c270877717d52f3e4138419020601c400f8c5b0a462f3c97a877717892f3e41384190206148c97a8bc510cb007c34b851b25ea316c2918659179d146e92287610dca075428d8aaa904f040c41392f510a64bd428f8bdd18b6197428f8b9090a7147c5e848319a660f8468f48298182116a413c10309c2107a3bbcd57094e12ac2aacd1f26523242292cb7f08f9107e290851f25ea2f62081c5230a3e1484081842d085614345f68525083e303423287e91341107e28f85210a4644cc5f6416fa3562f62081c425020605bc0388d1f003e13842d785b70b0234441f6825d187905be081842509c205bc0348ccc82df149494b41038a1a107c038801f0a4e05bc0ec808f084613841f0810308b6206c69941038a3e316c28684e1083e149c0b7808f07f214642158423003e12e41e981030eee15542d792cf17a1040e25684951916040c62444bb8e9e1134265416f8a1a107c62d85230a3e05bc25d882708462f9c007808b0a3212b48888c1b03c5209e0b784b9104e07843a9845a904f14340b784bb03c6139422880c7097214945bf8483002201b41f083f9188105be3bb816e9037180c1cd4817897e113c0f147778a3204ba0b7cc5b0aba10b440b849502de1ddc406913f078e00a462f48178aaa007c27083e107f234ac624858104ba16d22cfc5230a3e2f9a2aac07118b63524648849502de1ddc621455187f2314a284c00f1061119e2bf868b0a9d107e20f8466890b1d7c319446798b6148c28f841b09c2145c5f380f597e619645fa40718a12121440d80f507ee01c4635855107ee1854291840f102e10144138c3d08ce0134016915680e3142440d8c5b01ea0fdc30a85550a46101461e804d0ae201c467b869b10a6167c414886490a708fc66648299052214c2334509803e31fa242cc990909141e019925e890b206c2848c5b01ea0fdc30a85551842346c28386f91a2e177c6898405090a30f240dc3f7003e0fac2028d11077a3102284c40107ee346400f881a81eb142407a83f71a45170e01b80aa81eb170c2848c5b07ee101461e83eb01ea3442431c3eb1a2121562028c3c890b013425c8ca91a76152420c844f090a043c0088d5c8b87142420083f71a3114262e184350862109c284481b880a0ef46264509803e14241de8c5b103612ac2028862903710146274509803e0ef42848405185514261de8509082210146224509877a206c42a8405189e0ef428f8509030e218e9948c2e8b87007c1de840518ad11be3b3852a877317242a7407f8a46147c03f85c3077103d60268555199a18742b88cf70d3608fc5ff80710b3e218c079882b1a6e345c65484b90a92163424091e523be328c6748c8901ea0b9c2374d378a3e148431d849908ea322407a93ca80e300c402685751946093c0384bff809a15c467b859117fe345c31d816f105621ec2238d3f19112ffe2908ca9097216145988bfe8ae300c49c4444785da111a00fc571003d177e2df840f222e177a416c6870d9915462168d12803f007c62d44118a46147c208446f85f64e320b7c51f0a4218ec237401f8a8a154429f851f0a4215940b783f907ee0fd41f08c53184e354469993e921d2013465384b91a92125431d846f0eee203441680c1078e44fc00f8029192231e46d78d36905b01b400f83c682df159468f83eb080a344461e804d22a6159468f83eb1a22101461e84011a3214fc65384b91a2e18ec9f4804d21d2148c06680c102de333430e8db7105a209c2334db78a3e148423a80f501f64b74644416f984215140f581e3006205ba429c0d71999141e28f85210c761244283885308dd) (ReplayFast.packedGroup 6 0x145c652841e8283029c03881d30a6213f429984cd0d2e031c06081e103ba007c32b873d0e6a05042c886a1111e20e41dc81d707c2310412b885d276a11ec6378cfb19a245ec06b885a83af158432b84af08d2132c20f87490c861a3c0eb913315550ee61fc83ed1a21050609680a780e2074c29985310d2e031c06081e1003e114c22784bd16b61d549b1870d0cd615b42b0843d10ba029c2a88d1e820719bc00f40a787ee2152038d39f00e101fe28292a30e6501c60a08071003e147c03f810308b2115c3038603077e12e41ea84e107820ee45178c13133e11942b389a70872490c21e851703e6029c49f8a8b182e2cbc08e85dd19250f062b6854e8773007c270861f0a3e0ee41fb84050b2e345c61e8a2d081e490c4bf8a89023a32221dccd1f1a920fe424b848f18a632446ab802f0a4e490c49f4103878201fc0a08071003e0ee408184b908b604642b0812c8207007c03f81410772040a208c5610cd5050630583d308b5040e03884e10282116c1e981028283007c301844d0c3e04b641883f710c5040e038807f09c2007c22d81030746050499a8d1f1a920fe4096414180e2116c25e83a30eaa0f54270801f07ee101468b8c3d081e14c4386866e8207116c1ea807109c2040c1fb84051a2e30f40a0840f8a4e07cc68d806d092600bc644414180e2116c25e83f718421d542e88591097e01fc00f851f0a62205c9b1870d0c5a348c378861525aa0d845168c1315122ee460a840f1069040e038845b097a01fc00f81031842347c0a08754820701c422d84bd00fe138400f83f902061d540a08d49025b314c24b848f1922355c0178527102e44a40cd812c828317441e085610a9d040e0ea8c270a6215842d79363226501fe038807f09c2007c081814108222d6a0a0c51f003e191c2a68603089a12ec30f8c13028207442328531134e1074216842512ee43fc506883082071cd40e581c10a3e1cf400f86470c92133432b810308222d6c301844d0976187c63881d10a62103c9b28a2d0b2e1094418440f881e0ca41978b7c8823191c32486390a3e14841cf83a30042308c60e80ff08ea4cdc4198c1f0fce43f49c04103803e192426681030a3e490c4dc812313f1103e18e914b14060c8c4fc41038a3e04740908103063a0ca48a58b7c8207007c32b873d0a3e07040e587350d4a223c3d0815f1642016c9218919244a10b44bb407f80e2449422c8603003e150c4d581030c72147c20888e711d2138460983f7080a16542c9807f0836103c689441b8c724c9c622840f8b7e4984207407f803e150c4d58103080a0fdc03f84c88207007c32386490c72040a03fc01f0c8e192431c83f7080a106c674806900fd104600f86470c9218e4081861507ee187420284c9083633a403fc07f0821106e3238543264e444c2188c490076313c2498c2e8823147c2908d131a2e31ac07f84752232104203fc51f0a42106c21a8d131a2e32d407f8475223201fa264cd23264e315a20dd2cb19c1040e28f85211a7a33bc6a480ff08ea20bc40c840f00fe10446ad8cc1259631e2038c01f00e2106c3a781030c8e4dcc26341038e9e5214303801f1046040c2b6899e8207007c08181188837007c22c845b031e0f4c1dc8103078215521dcc3c10ada15520ebc3c10ace0ee2038c0712209063e5ad86470c86077c2634071831e007c03886470e9e521408c418f803e15b4081c56101eb03d468c84011a3d03d61fb83f51aa101c63a7841b098e11340eb401f820603d43b980f50a1a007c08180f50a361dac3a08c5b0a4614b40e781f309f213bc5f48465131d007e08180f5031e1d0c28d801f22261434006852d03a2132403883da831f03d42918521031e13ec3b3939f17dd13ee081877301e9063e07a810318b6148c29084fb0a5219640c7852b0a66143c0e9910517e1063e62d85290cb203d429185210ec2063a294c5230a422f9428dd39f01e913ee07a81030e8a1dca0bcc179003913be27d84a1093a122c68d84ef1a2d13ee68c8495094e351c2778d4c80e3040c038801f0b0235442948403077a314a262c4c51a320f8469744c587d20fd468844c3898634641fc8c4c8987100c1fa8c3c83af075c0ee939b09f5106e26284c303ba1d3c22d43c38652325a07ac1030a3e14848ca8bd910360f0c0818071003e316c34585df077e1e4c07a83d310ca146c2d793030c06074422c84c70836119a3c9c9db0d0e3b92345c68b02060f0c26381d10a661dac3a289db0a5a0774261881b003e316c3c983d308b216bc21285288d17040c291851f0e861d3c29981d30d1611645f3468b82060f0c3a1853303a213141df868f0d0e1a2c40d801f18b615543c9481b82061dde3b085170a55177e8ca85230a3e177c0e881d309921d3c22d8bc88bbf276c29987430e8a1d842648b3f0f2514a608180710a510f0e432810300e2007c62d83c3029a4c1457e81f30e8a1d1c3b3852d021e1e4c24191ad0a9210942d785299aa20fd468f43c38206316c28f83c30a561d9c3b58761104d0f0e4328103003e148c28f85190a5214cc0ea85df07862864540899117ce136c08e805f191e313401791108787180c1e145df8bbe040c294851f0a422f1440d8c0d145a1ddc34384db189a4bec9da86cc9037040c8ca851f08ca261a3bbc9a500be28b22efc1030a5214cc0ea851710ca)) (q (ReplayFast.packedGroup 6 0x276408f826303e227a41328a09070a3a1c1e491e102ee0cdc16b85430401012e4ec89f725e2271c3b4811f04c607c40258a21284a48bc155917d063a27a4500820b02fe285c14c87d90f86091c2c882fd040105fe0f8924880974bc44e389f706e626dc1bf811f04c607c41cf85dd05722c9c18e8337140205fc44e87d50522024c11489e9017e46fc0dc804b054908a6105822882ff280418e89c7057217743ac89f706e626dc1bf828d023e098c0f8839f26161c1c5e68a090e6e1b6450f817f06d60b1c8b484c3073627a410582ff0fea1f6c14c8419142d08a615c85dd1136225444e87c323121f5412282990522016c50b80932325047e898811f066a06f691091bb01d9064e8bd818fa44246ec0dc41378bee01a414b411f823e2bf4512411f93b20a340c78a210eb228040f88373136e0e7c45e83810bba08a415c82af138e27a497880bf144601a44fb867f064604b432d82a714120824844870911361fcc18181bd038604dc0c9817b023d0a363b79226845327dc500818f1442132c4e385dd06e626dc1c08759063e0a343e987cf0faa1fb43f99189113a08a43b492270e0e1cdc44c89e923061da40f8922122f508a61148a2289974bc451185dd06e626dc1c0828d0fa61f543f6889d13ee08a62ee83810de60c8c32d82f70cde4b8c7ff8187267e398a0c7c6f30eda50944ec818f04524bc44fb8a230cde196c9108b61193213266ea8ffd07fe3f6a114c9c713b2063c3b68a0103e213244f4820b04523ce447a923d0c6508a611488150c69063e4fb82ab017e18140c784c98c0a02fc153876d0c6a21e48c142ab8eda509418e817106da27a415589c725e201a4511865b26120534319863509fa13342eb85912861063e3b6818f0c6904de09b81e286e70dcc51184c58ed2490a261c0bf237e1cb40f1860d0bc512ee29f85490ce512be28c939686e7276434b91a1144a07b44fb866f28de0df41b98a01025a28241c1926b14423f3415d82af11fa48644f44373a26227648d08a2513ee0df4a3786970cde0cd44e3837307060ea42578a2109760adc15588fd10ea27a225dd23d16c207fc8dd8fff2426003c731828304e23dda257c2b90bba48f47ff4373a4d63f3415c8a20825b0dcc096448d84e2022413344758d121b52229c4f108f9107e4a98956883b166412442cb81fe0b2a20dc5a50b56153a207c43b15a6110a1e7c5470a8216ba1e0c519277d0efe3448316877347fc317435587460e9457082c915c50d4616e8b76867f0b8c0c28a6883af009c0c2809c81d30d446908ccb01d20a2413f8c4718d103a666580e919ea00841d083a3074a0e7c5738b0103ae0bec139827119ce152c19f40e98772332c1a88d2106aa326c6348289004207840ea83a3074a0e7c580820b15320efc30b8f651a3a097c07443bf873e332c1a88d2106aa326c634828900420ee41d18b0104162a643a98747267a2c621dcc3a519960d446908355193631a414483a315c60e84139854b04e2006416d8ce707722b921aac3511a42332c1d083a3074a32cc0eb827f15ca2b8c1aa8ae1256a0b24673435587460e9457183a115ca321c1aa8ce707730b24570435587420e8c1d28c9f18763454692849915d10d4666583a5073e0d446308cb303ae09ec57343519a0e095e1d081d503b60e7c69f838d07164cfc57b41d780420a5465941cb8eca18ca0e3c6bf245507060e08f2b214e125c86b41c1879e128c246909e831f07c4927942482eb0c8442c412d86460b2436e865b025a05d20bec76d0c5d04b63f787fd06a1040e466880081eb07448bd40a7909620fa03fc3a50c1a1d52037d1ff0c69007e2908735039607040e3851f0a461ce439e801f0cae01bc05384cd02062fb42cf84e114322fcc0968a8101ea0c745e492f500fe46ac38f8bf4825b148c081806f0a3e029c2908bed09c2298c00f410382fa04b405384e1020504b6053817d09c2007c3729245039e144c0b784b90ce24cd42b6812c82fb143497a806f06a905e62c083d6814f007c053818f0a1a05f42b6852d0a56073c3b38ca502f1063e291806f0a3e46545e4417d8ec2143c295417989ee1d04295416f8a1e44aa0a0c17d02f103d608e84dd26c9029e03784c301ea4fcc26240a3a54a1c12038c1f1075501be03787610ece040a037c0a3014e01c400f851f02de033403784e1273e145c5e28853073e0502037d39f014e05bc29981d1019a01c400f851f178a180c28b818f03ae01bc335416f80e2147c12b814d02dd095e0538071003e149c270939f10a646dc1d8416fa73e2662053d2f500e2147c9cf8bd0814701c428f8521273e2ff2038c0a700e21a5c0518517003e029c34b866e80ff047403f936506da0c748d541418c062d6c0eb866a814f4e7c038851f0a42303c51384db028220840a68a8713420474232805f014e323c6068c4d0b5a47ba0a0c51f00e21484513801f0cae1ce40e381c10e6a1b0c35f80a71342490c57e8a87182201fc1b6816e814f01c400f86570e72147c0e381c10e6a14842328c0d2486180c3168a870be2304403f8381165101c600f851f00e2074c0f080c1273e029c29984e10a62269c23285171826180c5ad9363028219aa037c687003e131c241801124a6180c07a84c30b5a01ba0ebc5670283158431640a78d2e01c40e9801f0a62029c0a0856d084a) (ReplayFast.packedGroup 6 0x45e498340df8f0a037a30dc401210d181e2ae863d05961f9c440888a8bc71a2418a45df82e60d8a2cfd06b07ca41da2cad47107c20fdc85e45938ed20eb22c5cf2d092e43622bdc7490e4915e61f38e908aef13344c0456d8a3a1102296c3830a5915563ad80b108c617e415e85991d9115460f692e88a8b1d6c2cc88968027151400941bb8246197c0dd454da1aa428c24a90e08a7b097490d452da1e6483a294c3370759148e19b8689062e07448be43b98a7e15242d083b88a431a2418a858b0285147e32c84dd0f45146e31986350b024812289c5890d26329a27dc743284913e62c48687194d13c60f989da89df0c8455f44e98b8a171c3aa44e789ce2f8a065c0830195139e18280690505135e40284e88987130c5c944cb95720af44b144c392be0af455b407d80fa1fe2214d4471376048c4fd44158a824d7a209cbbd07521d521e4c6810276211c4284111822244f21ddc71f08850ede3b3882087672ec4508832117250e6e3a787450da90e5e33386690a9d0e3e0e9872c86e70dcc30e8e6886e7424c30d90ae86970dfc5e0433fa1e21e92181c6870d260d0a17fc5890d0e0f7a163c259262d05d60ba881c85870a1c8aa40d781ae061400042ab854e44bc152c09f117502262e58088853307741534297909e2d7415889888523012c507426b869230fc1354089a6fe09cc04482a6851b22a48a54283817e0a9a108c5cb2729083e3b384e1029908362f8875f242507ee38088710c41077e0ef892100c623ba0efc06100be26fa0b4c693155105963e587df0585049e2d38b42820f15242a185ae81ff1f5c8d240438a82152c339403f852a09a2001c003193203a2005ca6b117e29da001c03f191a002c04980031aa60f140ea81db01fe342c0d78043030a33ac61d8ca11aaa3c041778a6c8087000c6a9800b012600fc07f8d0b18c232f41a4804281ff0e840ea81db073e0e2c57b838c808700fc646800b01260e840ea81db1a1606bc19f403f800634fc6a9400b8006354c99f8c7480070e841d180031aaa002c9a28cea8017002c001923b1aa9002e63a8029001632f40018d550ab600fc0c180431a1606149338c8c80870a0c01083a1073e0e3c37985e519b2219c14a93ec807f0a0c010933b0efe448c63182688017002c0148c9b18e9002e0058d0b0006355401081df03c207540ed803f2436010c5a682fb05ba30a2021c25904b6312c1ff8d4e807f002c68583a507424d4c69c8c8d01f2326c1da802103ee078463a828b00f2061404e877f0ee200fc0208c4b00624e44036400b874a0e849a98c9b000635542eb83c508821c7c28c83a1073e0e3a001c003092a35142568c8d020e129c6a5800b266631d2005c003095a32342538d4b092a351408393691a161bec6508ceb0ab60a2c0058d3926aa32f42f291152671002e00184ad191a129c6a584951a8a041c9b48d0b0516175c6508ceb001618f41da85bf0419002e172828c8007156c1da83a107460e940018cbd26a634e42df8c9b18ea00a48d480791012204440680050f2e21b420a8c7b088a002c646804305ce0bbc6758d0b05aa152ca2e4043905616fc01081f7184a0e5c0218ceb1942351431d80fb0776250427383b70f72198c093867d09ae1bdc2bb9350808703cc0fb863d01f21ee43b882112719002e01081f7184a0e5c01c899319d618f43dc857b0aea15e42bb8d2d1a9e4fcc6258041001603fc0b480430cc619943ab86f50df248e442f40438aca077c0f081d503b60b84102825b1699000e0218003041e3512021c5c10ab630940108397191a05948d48043052233aa0b2cc8d0b82156c1e28c2500420e5c13c8ceb227e010e17380f90c7a00ac1da81f71012204440680f30f721e5c021886d271a07ec2bb8413024e198c3328165069607946364003994233ac31e85c10ab60ed401081f707420e7c14b8c752506353c2ba85530a7a20243f283c7000630c46854297820e328467584290f92352c1a4828da6d2342a107c29119d618f423480ff051a083c8d491b918e9083e2e0855b076a00840fb880922461ee48dc8c7500ee09a410780290ee10a462e0855b078a0ed401081f71326328413c8c8d1a8a00a403b91a901f618ec404877122461ee41078268851b077c3a884c70a7e0a342b28d4e851b0ffc62583e5194e34b2123c5490a8616d2122c12f12f108a63b592128327051c349914b0636086c1a2418f8c7603ec3ca4171a25204c2071cf711f4a0d247d940a383e6021c8d687450ea6182ca10814c8097028c51181f500964ba44e3404b809623f40718a2100c20dcc4db8b7313d20ac405789d9031e19d2071c9d9009623f41b989b7012e028c51181e7170228942ee817103ea4ba407189c6831f1e1c3d4804b11fa0dcc4db81f525ea491427e850d144a287c0b38b5681472e0451292f50146143450f40a3a5ea13f41b989b713b20e043ab804b11fa025c0f381670db651bc05141718096119447e411f8eda0eb2025c9d903e2012c08f8263017e1cb43a2917b237e09340c7404b83261e3c1b989b713ee0dec4f4819302e22884157804b144619bc1d98fcc8327047c4f482651412012c5118385144a19bca37828d0ede50940c9876f284a48849d280ec8327289451085dd055e3ffc7fc8437244203b20bfca2b0b61012e978876903e2064c978804b144a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cfc96d82872372027c03881770da7093c44c417780e246e404f93c1006e02ac0bb8e550aca4cfc64c93c30436264495b4177a372027c2b2853f267e32641268259255e0a9c1788a0080e346e404f856519320a0c127890b006e46e404f93c10506087400e824d0436093c14391b90a82027c919939502ee01c405f93c1074a159491d933f006e32645008ab10ee2078c0f589f9085a1cac3bd86d30e0204bc49393a708251dee8e5877b20760fe482549bba0de0a2474049aba0ce0a2473f48d5935626ec46a83f904fa3a0a507cddf20420f9c8114a0d9ace39bc1f38e70941307540f080f093d732643f080910879045e08b8e72937739fc13e8f8691d326ec4dc88e907fe27aa503ca0720ca0fbc82f4a0787c60fec8364a039f323e72500d0bf1c6238241f28e148d432f2c50086a11b6928061f283e71b7524364868e8493fb23a414493eb1d0923a6474907892331f64367438f875626941c746f18de2246482f49fba83639ca4fcc459126927b61d583ad03a6498a4f5c27f1f1527665a0820693873e2c13f9078915326240ce88a1065e22a24ddcdfb04fe36c24dccf8704fe419a4dbcdfb051235a2479c8f323c5036e72280db1ac1171630685c4935736c413e8d6893531fcc986451d934e171439689a50a3a34fc0db49a783b2074c69f81ae934b15ac9bb49a18a7e08b24cfc75f0c5e027c03482cd0cce1fca4ccc2bb285e22a24cac7930be926461d98989057625b4190895e931323e415d8a10930f216c19482ad1689260610480210c9a0c44274854e92ff0cbca054957813e46e24a9d05d20aa12ac775477b8c621dec73d8dec836707640e981b2927f1d243a086ce926b2f0c911492797ae0e0453c4053810a014c95048a792260e044c645c58e9e1d1404f80690b8a22ec00986ce8f971d2c398872680a70214453819f00a61f2a48cd06d07fe37ca486d3e11cfd1e4e3ec879291eb1c4c5ad48f386122252475cb5b0a9d23a61ff906681df07c407748df8c52237a473cd290da6159c3ec48df8b46157c315926d0a9d2336082801c85fb34c42b282fc8dff1be437f8fcc918f231c46688f3024623aa466c11d02422432463c8fd12c6046c48b48bd8e224f1a454c2bb1725228e0ea81e101dd22762d18818913744c48e54899854e011c42e48978d020c642bf85ae90a701b400b87e6839709d40e58bba858317fc42941cba59209d41608547039616ca44ac64d05ad224e1d086ed0ea9222e4ca94709103236c4c5891c90f7246c47f486f88be0f3443746d5867616b436a93490d0a1a0c40c930c90f347c42e5843c90eb0d4c45448718ec2143c297446d8ec2145c29742cb85c20b2a209c41308da3c942538efe88db123c2488f088827237c798430b88da4cbc19c914a84cf0e7c186830b04ce104a433c689287d21962cc83310d4d161e05885f90b0d218e0cc863690bf01541ed482d8ece1384416464b8a92192c18d82532495216611e89c2888f18f417d8f55224e111a42acb95269d214e2f5863290a3159c418484f81a624d20b2c2950c2e0592115c00d0455211e2b28251233120e602e800085970bec165483581523e5a419c5830b6520ae407882a9063172c38e85f4905f199429d91209057155c01583c6904f150410343458d960d12411c3a10ec21b9c1cb40df83d2037a40dca07136920662f585ef0a9d205e2f685f30fb101ae007806a900311b49594075834a01d2135c63d0ab21bec2e0866510f6448c079826a831f0bb40a7818e8ffb1b948b147f98d0e1b42281c1670a051fd63b3845908aa074c29984e107b909a62af85f480ab01549d540918122175413a4103820645ca0b2c27d02ca09a23f9c74f0e8a1b3a06fc0b10276017c1e680de8fdb07a402f91790c49174e35c913b16b6174c2a743978b0a2aca009c013072d0ee600983b88fcf004c95841278026049a20dc0130835119e00984668283004c0a0406f802601ba3f2c01315191f8e00989ea8fbf004c4f647d980262d0a3ebc01315791f560098d888fa7004c600417b802605ea08cc01302311f3e00992f88f97004c8ba47a5802647623d1c01325251e5600988a28f27004c8cd477f802646123b9c01322191dc6009910e8e7b004c87f401d802600722a7c0130a9d1ce628893968e6f476c5b847358a1a1f8a27bc4f7081d1cce3a58634896f076c3aa449d89ba12da245c49d09151cc62b089aa8a531da429444538c9e114a38fc4e10f251c260428bbc881317f420440cf86e2033a351c3230d4512de1978730894b135425b434d86460d3224fc4a5093d1c1e19488c68e0b1d8492e45038a06388a311cb4f07150c4e372872681eb0c54189874301e90f361e686228e070cec039470189724a6a37bc6af0d761d522c5c74f0e8a1b322bbcf01112615dc2c544a18e06126e250849b07ea0f8c70646ed80261bac3768c008943126c6fe83e91bfd126e1f8840307fa41fa245c4a10916426a243c49d0936121c85046f586f22e5a14bc297124d1bc63788df107e64192378c3e707ca37e2105c20b1b311b766f08de307c2379236ac7650b5a1b3a303c2e10c0d1a861ff8f9a8d1707ac90c46818d120c621d7c383075d0f0e3ad8597078519ae745866b1d2d19f628b84388cd7125475046638ec65092321c31d2261188619583310f69161e15e85868c3f) (ReplayFast.packedGroup 6 0x340088039006200dc0fe826105320d040a486c30d7a1e9451c86470242070414484db1c7905263698989146e05240d08a38829301c41c6826f06821f641ad835906a60e9406d829f0f4a19540a481ef0361067603a8071071a0d6c1ac835307a21b4c23e827b040e027c3f38017033a454c9e1419d840e027c15381dd0fce005c29f92af131228dc64c826300e20db418e9221043a0d040ce819306361d5c32d83df0cee137c35288870fd60bdc08a811308d209b41448a0084db196c3ab86a5111e221c42287d125da0a3c2ee8bda843b081c04f83a501b60eda0d0c121255501d6038838d07a211f44c48a3704f6093410d821d0536264403a8039006e24340908a3880eb09b40388353146e32641d28207003a15bc0d08075126a4f5a03ac071034201d4087841f147111f613d807107160e541a9826f06b611f401881fd1196098414c83410dae253a14cd4890d1a01a414c831a8293149c0a481e2919711f40fe83d1100e01c41c5826f06a60e541d2821f053a25243b088ea88fb0f44403807107160d6c1ac8353040e15bc04f89490fce005c0368207013e15bc4a482a703ba1f9c2a1853f00e20e544c48c9904f60984097811308fa253c1a0819d0326463c465494f8eba4d0223ec3a501b60d0418d819323ea11f499189a2929328dc13d824d043626449eb812f126b24341739003051239921e8cafd017e24d4018824f07a2081a49ac0bf00e24f8c1ca49278826253c0a7841e921b38dc1448eea8cdb19b425484ab207919b681b84ad20ad17162538ee684f701c42b5928104f623cc44c85c523061cb40e9917b0e3246e433648f38ad645644744899849a0cec03482a28cdb01c42b58207001e23a495388bb0bea0a8c396854b271e074c97480b50cda0a1c44c48e9934a0e149bf4691871e1a448e6815104fa359a46fceb704fa38fa46ace3904fa3aca453ce6f04fa3dea44cce7d04fa3e12429cf8104fa39e23e0ceb504fa38f2348cf7f04fa39d21c7ce3704fa3aba13dd281193209ec8b3838f126a09821c7c27b22ce15ac103800d19324a0469f824d237e0a8c51b93b10f8109ee2b58071250234fc4d288310e42214c2e28261043e0e3c13d8afd0d220672429c071134a1c642b58207001e2ef40068c9925020e9412692af1087203c91147c18f8228e40908988901f0e5c1ed47e195fa26923e0c7c11e0a36341f38f108f831f041ff83e51b091f066c183f31df51dee7878f0307ce362a348cc991472107c4a48413129e1a4434d83ff09264282348c41f12921a6c8fb468d8d221a342a746d78eba1ac403f80128ba317443aa46d3931a0aec5f046c98ece14c235ec6b10d7a1d522b9c28310a5022604482a28a3b172c2a744dd89ba04840ae438f874a172c14e899485271d541b5864d0d290a1e1438293133a0aec604429385260aec80b8b9e8527210c4b14287970e0a1c4d782bb18310a1e32e8b8717560aec4b4427b874a1c642f685f316fe153a0e5c8c70576511c214804a82ef1c4438c875481b71adc364875480e301c406d827b02ee15948c8918d001e072c3f0417780e243ac13d80db00e246d40bb88e905264d3c2a0918c84f701c409a80710a3a0a1c13d80db071d14760388d5904f6036c038838fa36a46ec149427b80e20e3c13d82878062080c04f87e7054e005c90b427b871e4abc14380db00e246d413d8a01231a14fc04f82f1054d0f4604f82a6871f01c46ac817781b601c48da91bb04f5036e91e807181b601c40bb89ea85570abc59d427b850e0a149ee417781b601c464c856b040e003c01892c911aa01c406d856b040e003c9648031193209ec1428d631c9e0fe472840db80e2326406d817713560aac2b28a8504a2081c4db92af001a47741f389ba8557036c0388c9902ee26ac1558031049e081c957853f27d226ec1f2890d051241e2149c9fd136d05de2b58207001e0f44128838f07a215ac103800d04a24abc8ee817713da00c406d8071193203b41498a0e87a315ac10380310557036c64c890a82ef15ac103803101b6326412d890a81b701c464c8287050a05dc74780db0aca2a1412882071aea4abc00691dd1d29036e142828700e205dc75180db19320aac13092af0062081c29f93e925710aae0388177050e0a1464c8e8f049e4fba0bbc56b040e003c0bb825105560e3e455912f0b964dfc0ec88de855705dc2b58207001a094495791dd01b627b4018828500e232640768a0d0527084c15382ab0e8a1d2c034860d0c12004c0b6421383ba225c4c8417781b60a1403881770ad6081c018826119324e6408f821b13ae472a0bbc0db0ad6081c0188261043e01c42e28177042614744cc891306f6257a109c56b13ba081a0bbcd8f071d036e142828700e2326412d825927ba3264038828504b6093412c80ed074a15ac69f8207001a00440bb8605115644bc04481d903a6269c93486d3114e0e94302912f03b21b4c0e99269255e0a4c11889d72446036c31a83db0e8215242b98367258a0b5c17c821307a21f0402f880f1aee35ac89f8d5e8da71d7c47986d682ef15ac103800d04b2093412d8c9902ee4abc9d8922282ef093415382a303a649144d24071a3721504038934f0aca4cfc64c86d3138605dc4dc46d384f60a1c7d08f9502ef0fdc9e84071a372027c03886d3237232642b2890b2372)) (q (ReplayFast.packedGroup 6 0x4a0403743b991c6203c67e8d0107ee03a2114c0670ae1032e07e89870429027e2f985ed0d1901be065806f07a21d941dc862f013e180c64c91b9040e00341ed822887a3032c03782bb80d21dac317406f80de11a40654191823606420e2d14b253501be0658045057617bc3b6806f0c6a1524034833b0daa071432485228577032c2f88071072a48fc065421d843a225215cc75f07290abe3a08732855b0abc4be82ad16a90abe15d82af12990a36197890c84ff09c4139800f104d08b64de841483434a6415d82af12b10526a2384291441032e0d08045045a032c3f88922819708b402289230342032c03891a107060a34130827f19320522146c1a1019601c41d4924284db447c15d82af11e1072ea20911c82970a3489e4149a65e4cb413640cb8296032c022822d039632641558517025e1104048814885570f4415541cb80e206841168045029617b41c282730196326469f81cb0291052e11680450342248c3f8814a8557447488f811b14c1052e02282ab1932032c21e809102950aae11680451246068446980690ede01c41c9839f0ad6269464c82070bea2814006800f0022172444a82b903b2011411689230342234c034876f01960e7c22c82aa84ff28ac0e2414b8196052c64c88d704fe09f49f8441592e60ab45a543d185760abc9c141c584c215ac0e243a7812e29ba116c0cb01d90526116814904fa35ea0a5c3a702963a8a1d3c27d05123e8215cc8e9140a0daa0f6c76910cd032e9e6804500e246e42a0934f0a7e4cfc01b82b9104a06841cf83a703da02940d6826d06221dc40658438874f01148dc8541269e027c29f82b9267e170c00a826d06b7349c1ed40cb80aa078c22780ca862301541ee42b9a37214fc0d081f1073e246c91142b796b619c429f8694844f43bc11342ab901e0ada131c00d002a4a1c10341a183420114076845c845b23541ff88de8453280414483d083434f34022845d035601c4022845d034200dc99f82070a824d3c136853f1412235c48d827f03d60e2c5a78d41274e468a0d0c045034201c210ec311061209820d0c835072905f61558b9280eb0abc5ac404580ea01140be81a1245e01ca0d0c07502fa011433b8073246646fc0f8826300d218348be91ea82fb011403a817d04524944151417d80ea0114116821d034205f210ec2b9045a011403a8305246646fc10e938f045108b611682b9808a459c4558bc300ea08a48da921d056f1a8413e83d0845b011403a822d056e08a415182a100d2074c8be817c845301148b38075178608a215bc075247908b60228075060a48cc8df82a501a208a68da826c83431d8c02283a500e21c4438e886700d20a8c396875503a60c348bd40f78e920d5c18b404f80e203dc3b18711074a0a8c396804f082905f610081ff0a7e027c006822d054503de51582a51731011603a90eb045215b403881a101ee01a40be80710452068407b86d3037215b403a804500f903de3b4852310ce45f41d3835303da1c3c1c9404590861f9c02280bb06b60adc15c80f712010d6e05d804508fa03de9ef80f70402196c08d856f196d068611486d3037215b403a83a500e206848da86eb220e0d6c957812b03da080429f885e8dd71bac1e8c3d112e20ffc46c435b90861da41d29107255e0e4c1ad81ff001a203a0d0c06902fa01f48da8343275e22640d087dc91330adc15c8e4a908b017c49747e787061f9a421c3850fcf07fc100800f268d06868d081a08fbb11f41a180bb01ee02d40ff811b007224320d0c04500fa01c41c180f7016a0d0c0d0865b27ad0e9e3b4917d066e1f746b64267874e099a114c6770ada08a23e8c54923bd0cf619e839a8dd70a248da8a008cef01d41828afd0ced1b5e0ff8201001a2682369c07523750876306821c8cef01d418280bf0cee02a487592ee8cef0e540384609897214522b6c56d00ea48b22b6c9a5096b1814598447d91da0aec4e444698bde080220fc605074a1d943ec8754882b47a411643d19d123a341f98d6a870f12a420942f7882612b48fb429f83a6076497042998dd6153a143d26f0d1e153a13dc01722a507f62a5827680eb01d45b98075041a07f2112c3ff07e6420484584912109087e1ad838c83fb01d403881c1a47e0e5203ac27b00ea087c0fe8c990532089495388990aa246840e0923b016a0a1c147cf8504fe4172112c075043e07f414c827b051e4a7464c8225146e01c491d81ad034e26244c88a390242254c13f8eae8533087c05f923312ae4bba147cc9900ea087c8b3827b049a0a8c15080c5276209b6350827f1401087e018824f096a0a8a0fec07504f601c40fe92a71132098410f826d25d2073c0e9872d013e1fcc3d2821d23860e4a136c263193201a439680c30b860702131d2330e8a50920fecc9900ea09ec038839503fa4a74130821f043a48cc39680c30b8608964c893ae843b01a430480130fe507f6038839500ea09ec12682a300d218343048013218906862b7841523ad01d603a81a12261070605a93ae834301d4038833b00d2093411283a9244232641d292af00e201a415380c3177a210a0ced1d11abe054c6b841499c7e357c1ff8e3880eb326413d807108fa01d41c38e61029246e42b6414980e20e1c7308541272a15b203ac47d07a2262451b8c9904f60e94038838d06a609bc1ad8075033a) (ReplayFast.packedGroup 6 0x152c43c461ba0ea41842568ef0832307940c8438789260e1c85040cb8eca18a406545ab865e2f52263cb7f098d16560108239046630d22c7c021198e08d461c44e7943a1cba234cfbb07ee3ed2144c2891429117637a8b84869722fc1a542f7a3ee0bdc904841288834a041304287850e1d5220fd0b31639105609689d286370e8c31585eb10321a34326831a87730d5c16a40d181a223fa1c7cb5b26690dd63a5872882bf04ec0af83cd0f310bf6311839485734bf42408440855b00848f442ab872e0c42152c80102d1028605082fc853301d4535428f86ea29aa144cacd064a2ed213ec88b04fa165484183eb214909f64c283e90c3508b6310822d065a284a116c22d0f6909be1fa914484db1a3c2c7422d866227d2115c60512f508863ec8892843f00d431b42159222084e109840507f240e2109cde107ee37aa0e5c20103fe14fc115418f8a7e4852011c023031d0676006911282870e8c2a7868d0c9a050a0bfc93f17ee2b0a0a2cfc91b860ffc7df412b9f92370c11d8f40822f00548ee40a18142045c21b9308822f028431880fd8b5246e2050c0ed04ba4a04318407586f60df453f40719fea0fdc7ea404f88023f62022c071008a0ee4050807501fa248c78d817f022e04ac19b892b009d04ae08b80fd077201d40388045014205fc78d89230ed245ec0e9892b0e59045e07e83b900ea01c402280a102fe3c6c3b48923074a157c2e593770fb21aa207ec045150a03f405080711a7e01141288b6100ea157c1dc811705460a8409587950e8a1d2c15281d30e3a1c848bd8989267e06c451c8c99124e194c5cd411781fa02840388d3f008a09445b080750abe0ee41368f97073e0f44974855103a2225c11682b90556072c190838e81fb01c41dc80a1008a157c2e5807526ee1c646308711278e153c12888f308ba4abc4c48721106234fc5b08b47132a11a435984e10a2a28e464c89270ca60c5451b8991115e048420a40f58b921162065c64d0fa501d60228b6100e902d60a281dd08b101d68988c9900ea028402286290c56157c03880b5019645bc45581dd018a160c9008b5f13022d841df40cb8b96032c388821e81970e94315855f083e4f1c90240b5808a168c03a83a5014218a4315855f00e22a141288089225e22ac957826f03a62d942a784a1033a14c203ac0a11a7e0ee4a2b80450b5a0ae4050807100ea03d41d181db03aa0e8406580b5086206c407e40b5808a03a45b080b519f903f62f8839081eb0ee4a2b804501fa16b410a84df022e0284314862b00e203d40ce84e324b2084a0cec5ad0c5218ac28c82210339084e110926e81eb0ee407a9456833b49bc2714117814234fc15c80a10772011408b87c116c22a14348819d029e09f46dc41178c52172c96494730122003c00a914108b247749bd84a081eb028444e8044816b0fe461c40a1808a04d4022825b22620a2407a804504a24abc03880b50b562a1408b83b9040e3264006800f23ba02844c88213253a178c1a98ba4851b143492a40c3874a0a9c15185e701862ef2144c045051202d20d0c43d0886143498840b5808a096c03480f5022e0ee40228a8504a20a9c95780c503424a9c2468c99016a477405041a1808a2a1407a806904a20a9c06292af022e0ee40d091dd1152326405041a1808a2a1427340f5808a2a140d0811707723e5c07a826d25d2074402285ab0676154412892650d0208b40e582ab064224320d0c29901eb011412d8117077209b434a87371f2e0114038856504a2499414691a1070606840e5827f055a196c197812d051e08b417980f4851b0ee413681cb05560a3234ac04504b60114273c2510919045e91f804516c244c402285ad022d08862d485a30e921f8c110839082ff157c0bf91fb0e32139c1cf86948da72d8459346958d2a05fa354c71112561d52350c55f02f91a5645e85b08cef15948c6460d8eb61aa22b8c5610e1e2aaa2b6c6630725148e2b29264891b4f0c8dc447d94fa29ac1918a7288d3172c9bb88310fb21c6436844158ef6129c76f43d18abe2d1c51587190e222aaa1dcc2b900ea03b215cd28300890446088914a85330114144c5ab2371098e2c08bbe84430e843aa91710531045e0348071057218ca050ca0d051240ec6f683e7208501d6542804480df453c246404580de43ac1e8806f008a09640188e4d13520aea022c0a1008a01d47cb92e903a201bc381826d022e093c8a9868104c608b419081ca80eb028427883d101421d9c08b87e908fa4bc4037807109c234ec1278c9901364894471868126b20ecc8a6856f00ea08820bec4e90be9045e050806f00e211a403380e525e211f43b39225035a10cc216811724761fcc36784590e921a241dc93a7025e376c1d94075808a376c1b984ad00e9045e3908f668143011408b873704da01bc050847d22a605f4131c06f009a011464c8263082905f619781ca822f02841e8806900de011423e9131285a05f44bf9359193214fc291806f008a045c471827d05124fa47c180912359148e73c828920b102862348afd014111f6910806e88d301bc016804500e23e5c412914110ba0e7c20b8048814301bc12c913100de096407280e7005a0114038942d26b24d0c0be8395071a326429f897f0142238c653817b0ee2078a220c6ef22911056453885307ca39c413e8f7c87a3))) (q (q (ReplayFast.packedGroup 6 0xc260d1909307fa3872183c30706120d8425b81e280170e7c1d0800a8697382c20290b080170f4c1a5800a87a71174005426d823209b2155cf9f21a109b61e9826c8303114c0c082ab09e623820d1c40307ea1004703419b8346066c0f145a3a78e16c22a6c77f0e4d142e95a91010ca24b4a1b0c1e306c220d2265c4b90a49122e5418465122d122627083d888ef2abc2444323864611da244d09d092242c2243d0e72156125486d447d92b638042488e0a8647121c23e84a7064511f624386d5215111de2a6848b215a122486e43f3a18e433424a90908723124484642c585aa0b145d943278e921d3c3a882868647124484c431f90360c841978b0886371dd44b7908b07e642c217fc39f074a515c66342dd971a2ebc1918bd4830307640f082aa802f183400a801703010a2614482ed05c23b52144cef905be402a110c6fb1639049e16e82fb16f103f6008941680df51cc03740b78d0e4fd2038c0fd247e17c4898839500e203f42f780b70ed617ac48c85f1024e132c2f1412781fa02dc89885f1247e049c13086ef0512242c1c093e7136a0c945394071816e09840388126827f0f6417f93f4824f02dc10a40fd8c6202de09f80fd024e168c2d69131016e08840229410844348fc2af8629014218dc47f90e90636239442d847d012e359472d83f91cb902de91f855f0c521dac0508437016e14c40e8831b11ca011447f413fa262028409f888d0ef624f209fc1270b4603f440c923f0b5a18a43b580a1086e02dc298852b03a207545ba84e2824f03f4110831f226218a42f58127027d0c7e038822181fa0c7c898855f0c521dac050923f0be217ac11080890722515c23b431f81fa1dac314851b014223ec02281df0db9080e10184951c320f84707420386b6388209fc5ad063e0e8c2f18681027e142a07ec0fd0b5a080c07e85ad0ced0b0600d863281fb03f419385a90ed644cc1609159051903f607e83278ec644c41c383270fff11ec27147638ed618cc034876284071594221850d087a1dac101800f0ffe18ca3b2c3e11b091bf68108ddf07fe40a2329d41f20ba1bf482a450b8eca194c28544779f6637044ba806308ed0d6e1f08e16816f170c05b835a903727444f08323139d1ffe89993b68cdb1ffc48945c58cda3b7c2e28eec8ef701143b1cfb51b820fe47dc45e1805217822e0c5c10bc11cbe373838a898f0b941778ed280e344c4038446784c6153c23384c68deb37bc6bf84991bcd13be1fc9046863f0c7c27745d3945205e223bc81b14290e1e2e986f508ea1dec1c391310ece22ac3778763112610c423b46f58ef60e1c37a877704d1174e1c385b7236a1d8a1c3c77b070e22a41c380a10ed61dec455855f0b4224ac89889db03be074c0ea85d30e5a515c6e086ef0e5e050a1c3d131070e0284455900903be370400d8b30870f1dac050877b1156157c90091310a6640240ef81d3070e37023bdd1b5117a1dec3b1d13111561d8c3b384750dde05344494763a26222ac8048867115644c48048762917f166c59948bda36a22f23bdc76b0c6622ac05081df2262006c3bd8dc0917b22f42db913109e20c1431b48bd8ed618cc00d863689df13bc55a48af87820e52456c7610e4214aa43ccbc310f122ae09a8045236a23da454c5eb11cd229e2038dfc913b45b41c946d187ba2ac49ea45d38b961d942d385a1024e174c36848998b020c42449c1df060a3702446ce57118a3ee2445d3c70a9d21e623d83d72776162418c485f8c1e217a36fc6df10f238a41fb8e0290f310141fc90a490cf37a48ae905290bf0324154468d8d1a0c520c0c18100a9155602e81e90aa9210e342884289df13bc4e2431f863e27d41928b788ec71d8c20383fd236a40e23b1cdeb236a0fec6f046218ec618844f0832d139d214e2b189b290871a0c40c48358c320b623bdcaf50ef62a623edc11908a91f163ed879e8d2b152c34a460d906a0f7220ec41d0b321f14446860c906b46c41cb48318ece209e21985308d531aa47f4461581422f8c00d8282882718547674387860a44bca2b42f785ee104c255838688eb1d9c23a48018ea21d1c36744ef865613ba3f8c045126d1f9e2b384e90e1617d23f1cec1091e3b1a3eececd1ffa0b9c7d647c18f6a167453a47b19d7a3ef41738fa48ef70cac4ea431f86560c7c4ff4763954a23244df47298a1a333a348d0130e521a422e8cec107ee3b322e6c5cd0ba1132e3248c50845b132c5cf40959a76329c30591ac80e308b44e280951595013e0388763009e3f423b1c3f507f63fa239bc381172d01c60388fe48e670cac148472f87461a242744729a0263cbc25490e68e071d7448c46ef8dde2a62311c5470a82188a37ac5470a8216ca377cb01064a2752375cec509563fb2366c7490e821b32146c28d08851b5624790d88d530fbc7ee46958a8617d222dc11908b51a4685884ab21550a9689e88b105491a3e05080728ceb290c57f837915e5014e9b780528ca71d94449464b8b5a26a2223c2ed088d008e24c802284d70b9413540df88c2037a2fec5fd0f610a163ab8284883f0114456407580ea107a26ec32f09b916f6329864a8b2b011433a458f8b2a163a1dcc6510771147e1a985430a8216f413b42ad84120ab20fdc75903f50a16194851e83770dfc0dd40d7850a035a31bc931120d006e022801a8c47) (ReplayFast.packedGroup 6 0x4a9c5298a3506d2189419887c70491083e52481e900be1b940708a530f0a2dcc8c484b083f729340b1c4dd1485007e2fb801b041e295400f816314a6028430186051212292c52089b100be07a489687890f0a1e7442091890e0e50d442b8a45149e082423d831d281a22e20b1c9b102c6242400f801b041e29542fb862510ee1e3402f81e90dca44b4057845082c7292400f801b041e29542fb862510e622242cb875b1362325452287c30e8a04de0fc8a3500c602ce198824a803f083c52a801b0ea61d142fb88c31182007c3f68a4b0c06183c5298a4108ca1d6c2cb839d121207cc0a6922515fa138c28684cd149a13f452b8a510cb21b6c9a581fb0cf619fc33c85d90bb629143d981470ef213940b18311111e2214402918909da25ac1a780b3026d0c461078a550e8a1fb4525860314a611944848a4d15fa295c32c875b029a13342cb801f0c1e29041ce85f7244a143452886db269619fc52289b110ca28d40fc8a48841f1d4c3a2861f13621fb452586030c16294c232890903e60534107922501822bf43948419099a293c52684fd14ae294422b813b08d60f2c18884b302c620fc425915a8fdb118422f8792879b02c489683cd0f09187e4d8801b281a4a12258c85714811146520860f149510963f68a568833106497a8a48883326c4228860f1482180c529801b085a145c52b875908321644212890908ca02bc0f4805f0c3d10965428a8e8833145c52b841914a2109427e8a4d1362136c226886704fa21342708837149e11ac2588a4290cf2934212851704fa295c2708a4f0fdb103420c8a510db649ea3c9ca530142242238cc06721d51c2687580ec85ab0e7c978866f010507f616982d5003207f230dc3150c92153a2a6c0a10765132e00d899486eb1d141ba447980e60e1a1fac55f0f262d1a0bac17510750a6e128825d00e1014e14d805286bf0b9c9fb420da47a15ac12d8259049a4abc10693771932081c007801126fe0fd41f183a50ec20d7a1e9c3d31fa10fd6957886707c7006c440420d99324cfc12c825b1a7e0834485435f86be08743aa420d849a096c1068605248244bc184807486e30ff41f18e1286df1d8428b85f30a990d5e1e18b0a844b11f41128476861b0c344644301a0f621aa15cc7ed048208dc6cd408381da02a4097825b01050216042928e850f1c64388828685271614481408d82d2051c04681e2851f1d2c3849232810703b499f808282270dbc1b8828e8107020c8d3808301da2bf464c80a900ea0284089861b21e210a41fa4113918a0512041c3990356044c57e80ed237215049e680371ece07c48c180f100de13943e780a901060e4c21c8423057211e497e411395fa03b49e99183237202840d581f107321394180803701e21f3c0d6854100de0ea419a92e90a7e4f340d1850d0726132c08983570eaa0a4c25e92228997132c91148cb808a275241ac6bf14e10cfe19f89ee8e4b1d84392460785f6181a36fcecd0dbe35f218dceab1ed2125c7ad42218de2245418d8a01008a0882397cb8727f62bfa15bc2b70ea91c8e391872f0e550d7635f85b6811b02341ae81fd106923262e78754917f38b411b8da890d73fec71682351ed91f9e1f38f0a85331564435407580ea0a6228ac5a9263a23da14cc29915e90da69fe8369117d0dc6586837114910aa694d82a910be14523a4c7490e821f9a1b7c36f051d15b62b6838a844f0e7c68781b9044d09ae7e38ff91fee3eac1358f72915f08ec7fe40dd83920372449cfd111263f92456c8ad232a22ba39bc21b255d0a6639b8298850f17b4143489580363e5c1d287548bd717ac44a48c5808a2c52247c4a7091e3fca45ec04514820ac451a48b391662c8a455c23b1e8d22a66b2823b1c85224e2518ec490f7004c3ec807e826300d4098486f9f4a3ecc1718ebc86a30bec1a847ed9bf208d47ab44879fde12547fc447788ee121a140c1db0fd909ae140826a81bf135406f437d86fa500205bc767016d0a4e1d08292843b1d0c10e48638bf221ba38bca0910f5057e26a815e856f1d0c15b417f900205fa2b8c7170ae11f2e3a287ca8fdb073c43146e588ca1fb2210d2350dca10849bf418b9036062c0c48e3690cf0a9c04481d923c50dbe1bd836f14ed0df61b7837d1781216e0228a41056a294a40fc56b13b12076022941d15f5206e76e9027030e39b240cc5cb11a2495a287c01b05463e5a147cb85051e2bd2189c7610a1e0c4a3bdc04515e91d8e10d847a864f1d0c19346eb8ec61baa23ec47d1c0911266f78de1092a379a144c28908911dd67d98fbd05ca3e923b1c7631da20ba47e6476385d60bb475f46ef903e0cbc40e46eb9f663ef41778ebc8dbf08ec75346dd8dd63f9a36ac99b08be263a24ccf2721c2126486a465184be43aa2cfca070b3e418a306c42b08dd17be33f8139281117ae1d082d2896f1b2c25b45b185424cba2d4c9330b520ff45d045a99b8a0fc47e7434b8ece490a155c2ab06960fdc1fc8e2e8543459c15040c59562031406483d8857f3bf478c83ff1b0d0a861508bc30a7e0afa279c1d30a6112de12d85b688bb1c2c3898aaa88a708dc1208daa880f3f4c7ed84911fad066e5058493146104ce0cd813287eb3bbc77a83ff1b010a868b38bc30f2a28cc15043d387fe372a184c1d903a606ba0d1c6df03460c241fd84071bfd)) (q (ReplayFast.packedGroup 6 0xc445428565026a148c1288ddd040e3b6c7a8800f1f62011400d80d300ca0ff43be90190f0202649ab80791ef240442ea82750d1a030c14193128623407464c831081b30bfc802900b01b23ec402283ab0b260eb472a8d8f039e07443a1874106ce0c5c18f867481b3402c17f9005064a3ec4022801b15ea0ba476d85231a7e4f7c80e901f0c2e2c64980930d253e0362192cfb120160bfc802804515ea0ba476d85231a7e499480e901f0a82185c58c89f1133e0d9450d4311a01a0c1e1fb901485ff48846ee82ff203a096c8da900d07ce0ff4807809d20310bfe9108ddd080a4052140c25b232102762b2825b0b0232e2023c047001a0a040cf804880ef01dc3e6878110d231cc04e83790bc90b5612c8082856f1854a2b42a988a63dba105c5610d7e082c20842a78eaa1bdc92d429b80724c6a125c4c708963bb2124c2910b562e32107c7430af5082e38a870d16b6222a0fdd15103f3096c14d41ed814248040dfc07300e105a691f8f9682c7101c247848682bb3e9c7e08fbf1f8a11cc7e341378d8616e2070c7d30d9902e63af85610e1617a431488f5111502b60b39196802f005c4d8408d8d124a7a00fc0f70725005e070890915fa038448480a114a6295c3ac8a49026e02b4520808d149e04ec52684d1003e292c05c801725e228d42cd8862802f19bc00b401f949a038448480a114a629243b78017011a293c00f91ad029a489427184fd081a0e7c32b801f0d861bdc8d586d909ea0db48e28a51113e11ac26b40e19492190c0568a41015e07a45248137002e0234527813b09aa017c59087990f3e20f43c580e10fda4654525939f149a138c5288a650d861afc235904f07d612ca0a1c13b09aa2c8209bca49015a050c0fa876f234e45ec19d81368287290451a88bd05661e4a09bc0170ede0e7c046801f066a19bc38782b6802f0234526801714aa04bc52184e32035005e00b89090142294c3b3808d149e007c09b8163028624fc3678d6d148a05742528a4b105213e40f98977106208520aeca45064a05720a1c01712122a140b181370ece2934056808d028628d40b48521090206fc1958a42837f1bd464e844882d328d45208a45102a0c941054163802e2424031815d946a050e9788a48826f04dc0318163146904de18e801712121d9c0468a4f149a13440568a41003e050c92381370f321fb44249225149613f457e84252359050e18e80a114a606fc52492f1066e28d4a068a4502ba1f144414137863a005c4848767011a293c52684d1015a290400f8409149620a40a683cb0d9629241e481ed1489005e0468a4f149a13440568a41027607a40578137002e0c740a18a5300be2c8423292748287005c0a18767003e18d20a1c6cb015a04dc0468a4f149a13440a18163867629220a1ca3500ba43ac6e74017815a04dc52080af03d203343b3808d149e2934268813b003e017c2fe8a4b002e2c843cf878b01c21194529939f02d229442d6846b00e60bfc2928de6802f29340568a41011a293c2fe8a4b019a1d9c00f816308ca294c9cf81690b5a169c2d08a3500e611e4192858f0bce1acc5248a450efe1bb40fa8143002e173422a41698d9e210c3164163949a02b4520808d149e17f4525805f026e02bc0f4876709a204ec00f80e10f121e74409815902c6102c2c8893f1ada29141928a4911a628d20b1ca4d003e12b424b939f1a861494864413790b622f4a2c8a48817702bc2fd82b50dc902b6524801f03ea1dbc5b98a53015a295405d8909017e469c153872d22f608241338891148902ee5b98a53015a29540468a4f0a8a28d495383c3148902b65b98a530ede07d41d2808d003e4ba451a813714960324056890900ba02ec8d580730b36119496691051c3a491444c801706b20aa205dca351212017405d8a53011a293c0b1807309aa373a0b1ca35121201743658073025e50342cd8d8c815b1dbc1d2814d164e02b406d413783ea4ba451a8b7314a60234527813712122c9c18e833700c612945224137811a293c0f482bd00ba02c42319176815b4bc40f98b27017e469c19b82a721d60a3c113408d811a29542709195149102365249195011a02b45248a530b2e1d6c26f869703ea1dbc8bd83b1025e04dc0b18a350b6e43ac031940d1b19058e1b6831d149a07e45228a43281a50ac24e865d110e016c3f582d505ea0e14523413794a6242405d83c3066a2912056c0a11212017c3b58a4d015a007c3198635149207d497a917b076210c49da8c5d229a37fc71084ad1b0d03be21687e8811b0234056ca490fda292c00f92f5015a294c2328909018246b421680ee815b293497a84df0142242402f851714ae1d5c09b80ad0cfe291496b8a350b3a12745214137863a11c2056c6590eae1a9444787a102c5023605681371212017c0f48a4903ea02345298b73148202bc07087890f3a07ea046c39f1212017c39d84df078617ec2fc8a451482292c95380c9146a0cc420e8209011a217a09bc0a114a6165c2fd8a411492460c5428fe8815b02b448480a114a6189443987c3111229240508a530eb6165c64a8a450ede04da056c05f03d229240568a4507861c1c529879f16e61e2c8a18a40815b29243b781f503d2017c00f83a3041e082423d81690c9a290c18380ad01c21e243ce84dd1499083e524805f0d2e083c0578a4116e6) (ReplayFast.packedGroup 6 0xbc601582f1056f011415b430986922d42178c99300420e841d18cdd19923314187834906a2331a15bc021074a0e7c14a8ae6853b0a74640402b85e200ac185830903f3008410483a5073e0adc0fc8f9686170bc4187802b061603a4049923b04f22a1418b8c8501f6320a18bc39f11960c5c0a780fb186d0c5e1cf8d05095a231207dc39f008a00841d182fb160100ae1858c8105e200840158cc5061e331c16f839c805703a41d0839f194230ec66b83ad19c603ec2ae913f101a21b418b802b2632250218bc2ed198e0c3e12d93208617148c1784309950a461a178c2f101263374022802104120e8c1d2839f056e0c24680826126ba200447243098e9a0e843a981e10e8e1d441cf922104ae0e2c977862f11290bc666e804500420e841d2827918ee33b464d8cbf052a0d5457242d7895a111a169c02118aa33c2162c2e126490afe1458298824b049424f84ab0926436214cc6fb0ab220ba117c22f0a760a6214ec185199109d67fe863d1f59067e15f890f057e10140cf426584ca0fe43f342658eca361a117c5590cca48448d4421d9b1a37641af8e2e821b27cc4f28265139d042605082d3021a0b1408484e4842343ac6be41cd8ec21ff20d9c76b2265064e05087e082d31d3c10e413fa3ba04fa07ec07f0a35029e27580a725d9036e0098b02812321e4959407f863e18d202cc07f00b231842e585f3064e1d84385875510a209ac270808922ca469c338801b10a2192409781b31032064c14e91cb04c221bc117407f8ec217cc13585cb00fe1d2c0e6805910f6138a03fc0590ec217cc1358c610e160a9a02cc0890a2e1d842f9916504d631843f085cb248a4bd40e982d70e4e016438187d9105a036c44a821101220d4c03f87a50da2195407e842711b5016613585f30b96016419384e280b31d8428b826b01120b5c393924503a6074497a85f322ca31843f08755112a138c1088353025e02443d2860f053a064c32a860900b20d048e581690f6208be3e08fba8123172c9658275012208ba16bc51705ad022628b87610be609ac630808909c22aac16bc6e70421022628b87610be645941358c610fc2172c044871d0e220f449e386b30996179c28e821106a6195407e84270122183c0bc88fe81fb108423f801101fa10fa108c2111cc24dfc117c00f087d022692281d30a2e1d842f98c610b961f2c1fa85490b02160c9e3845b0dce0224117426b8eee2692117cc610b96495c30886e7278e0fd2112c5cf04c1083687a854f04460b5a0c5c18b103639dc0c28ee6839b172c13a800f24fd01be2e58c6100dd06ce42885670b9608340e641b1a89646aa0d4ca85009d067e6c683f71b05066677783f71de905ce0d98437061105a68a98260824b127c24c4027804e075c0c28009024905160a28f1c82c7159418b4145828a058c78441459b6605120b1c3f907ee36445428f3482bb179c3638386828b3cd478e83f719323c22098c23121d5040612790ea81c707e4318408189c22bb203dc58b1381015e3a387530c69014e0ec81d30361011e2b380570b1a0f7425e83db26621aec274854f0c8a1924937860f061500d6098933f193201ec40381a924ca15049a780532376011c957800b24ce148c12c80352636067c0d393950a7e041489490f30a5a484c1788915044a28e2023d2650a8201ec9a780532376002c02393c280f70f2c0d391a724ce4cfc1e581a9034e1cac29191bb19320cfc03d824d026204142ef8363028a006c151816880f7499c64c933f0a4649942a183cb0352069c19f91bb2786020403d9375001606640cf90ef0e56060c2a0853f006a4c6c1f5864b127e442c071801d02020efc117916708460574022877b1472286c1bc847d07fe11da0aec16304d629647e586ff02b9038e05283ca8103002c0cc819f21de069c01a85df02e64b4c466830f01020d8203dc07b0e564dd4071804514361bf21f5c1a9282201140b18248867f0f2c052933f2376148c0058631006a4c6c1e58199033e01241278259034e06a464c92670f46233495e85df07d6472c1d987f3067e0a8c52c8f9702c50fae318872b00f6038c0228f5316690f2e07e91c881c71dd40718b888793041c8de437d84b2242a1bcd021200e0b84834400b879610dc1e4837924ce1d34392800b0796252c1be837901d2499c1cf8d0d1a1212544628cc887971d1c0ea8530879307543a381a90a610eb6671849519ad0e7617d8c2886f3024c1be827906f10df63a381d5104d0de664d81db073e069c17e407b8ca640b481386f9205500ae015807a86ef159c05c845c808f09ec42e804721d90d662af8a2b06b216ba1b3c7530e8a1d3c31486a086c70df45cb86f314360ddc5c2417382e6142c1b143598d8a1acc350434fa04a41c434d90748283050424143318aca2a1417f432b8c764e1a056c13b03ca1404056811d0c4d0c9613e93e90345000e001831f993207e2070c3ed1b9d000e0508073236a000c25040b587d2100c6e34003814202d41cf83a50006515c61a840319a902d62c0855f0b6a0e1c35a86c10c5618a436384e901c2193c05a842b0c8102d62c085d3016a119a18bc25110650c462c083078ac24daa17fc5b7240201c206cc567140a22ec35e8a668187144c18a40798c2616da032cc99201a01947359283060e4072032cc99201a036417f90050052)))) (q (q (q (ReplayFast.packedGroup 6 0x2c36340d580161d5204cc00b03c501de23b82f7257e0aac23e840507fe0e441f9404193c2165c4ef403f83d22ea2014c00b02b9009e5e181632445002695f8dee800f002c9e382ad04c1000611890eb0462009c0228077008200a406a80ff000208dc003923d0602185c8d48d35101217046cf80f31b264f7c94482011cc235e4154851f068e0d7c6cb4007804e000411b80770aae03fc06a8041008a08c415c81e1060246a4408880d10161e0c4368869041e0aa490d8d7901ae3682000c0ff01aa010403b8027046200fc000923d117d000615c8da70052024c02282312352202440887bb0f2e1e0c04c82a924364c546c691fd0022075c000800700120ac415e81290bc20b8c29b8dd904320be487c4099a352202c434880d10da20443c188090f7600a4022823105320414161912105ca363415e82b30a6e37648cc80990a86001c88082f9043100fe01380ff1b4e03540208077046248f418091a91012448c079803f1b764f7c944820103fe150428f800f1976087207fc027046203fc94482a881ff009c120823500ee010406a80d303aa3aac022823101fe0ae4082923d1ed9041617786fb045d03fe014923d1eda46a4404881101e61e0c9ab8c7d1e763d84730834706a60d7c7a740d580ee009c11880d5047a090411a84e701fe3aac01c921b0552125498d8f6881ff0f1408a84ad09460c6c15481dd1ed5035603b802701aa369c11984e701fe363425684a3092e0aa471481dd1c4903fe118803924360aa424a931b1c49035603b8027046208fc11b84e701aa35e401c921b0552125498d8da281ab12b42518497055236940ee8da280ef009c1188077048208d48da8f5a80ef009c1188077046e46d46ce4077846246d47034041808208c403b91bb1ae501de0208027046208dc8dd8d608083009c11891bb1c8d009e11881f9004e46ec72f402783f208c4013923d1ff5009e0d3812b03b607e47a58041046246d47a181f7004a156c14591a910122044406880b0f761e5c3c1886d10d201dc01386df0072466490d8543035e1bec15f91210a6a0b9429b853b0b763eb43309101020a1d6c17c8219030a035407f41858f0645840004027804e061441c41a7812607e40ed8231236a3d0c0fb923d1ff646a440480f3034e3dd420f8220834f08c40ff800f040215049ef86df251207e428f8277034e09d43ee834727b108868d488110f0600940309356841f1bec89085350a76166433041f983b608c48da83ff1e8507de0ed81f909ce083c36f84ad0946125c0d7892d03ba07da107c1db046200e490d81af092a4c6c0fb41f9848608e47a541f791563fc20eec6471705076e11881db251237520edc2311ba246d46e281d50dbe12b40ed8011006e22a40f08dd323520774405853b0c7218f431d88691b7e373416c83470f9236b443a812b051644820f0c231247907766e881d50dbe076c01b88a9046236548da8dc5095a155c1da857503ee46a4404880d101603cc2a987b910da21a46d685bf1b923984100834706be36fc28f812b05de0afa0edc23103fd075611893de835f37544578f4c834f3cf46df823b1f590666005855f0d721ab42d284e9002605f20b2c25123f5049e54280ec821b32647788eef07f206645428d8081f711842328be881d3180c3b59133167201fc88480fd0856091c3ed40dd83ce06543d587ad0f3a1e2c06e8158817b28f404b8aa28057002c072923b0056020c8dd402b801648ec01b87cf017a039406080bf03a6076494193cd237200ac29f8bdf01d2452c1ef922281e3002c07280f124ce020c9ef40f1a4ce002c0e980f1075600dc3e78105017a039406080bf03ba076464c91b90a4600ac29f8bdf114a452c10783df044103c600580bf10aa00dc3e78105017a07740ec9265034e00ac29f82fd09f62292074c2cf015215b202bcfe91f723fb49b08ec4805703948dd91b90aca002c16a826080431a6c0a24019a652150c995400b9932002c074801907ee3352005c0190056024c0058021244209e4074839f0ef648ec1ff8c37185a0b9c62c4021803216443a687470ea20e7c010805711290086050802b1936011400c859100420e940788caf052a33f430e8aea8057228c1d2802b18c21d4c3a380190b2218bc1cf8f9681e30e7c1d2804500420e8c07d88e510022b9c61d8295195900ae07880a1005600642c8802107460e7c08683b32396185c4008c3b02ca095c0d782951962049c65641af874a0e7c59d83a3074a0e7c5a2832113cd059601083a3074a0e7c66182d3052a2d12086c0f1019a00ac00c8021046e32bc633810d04ae0594681410d80420a541d083a5073e33cc086899306123392086ccf318ce07540ed83a5073e32140d781e081e300ac078801901d204341f283a3074a0e7c8a98175009a33e2086c0190b221d4c3a3862f00564a04078c0190b22008410483a5073e09840389187052d00ae00c80e924420adc1ff8c3280331d341d087530e8e1d441d2839f021a00640788cbf1936495c31788a311290066086802b00420e840ea81db07460e9466e8cc91956495c64d827304e2337c632854b00320a2c16d8cc503f20bec663919d035e0a7400b41f985160e8c1cf8b00821b00ac17882b719ba3324640830f198e0ba41d083a5150a30d40a7810c83c3061452e40f183c207540fc8a8501e1) (ReplayFast.packedGroup 6 0x3b7a032c06507f235fa03ec58100b901e638980d480cb0fdc5428ee880bb0c1c18f81c6803f19bc53d800b825e0512000c045003609d400f80010ed2095c4df800b03ea44c48d3917d063a0db454a8a93027201748818385002e48f455381e50236056c3cd87a90a062a848b686b70d6a14bc8a68f2880bb09d40008257008a07d4549917d152a469c1b69131063a26fc3b4801b152e0614164805d22ca2a9c54e82430cbe040c0328aa10d861ce202ec27704e9002e13a800104ae011487584cd070e0cdc54a8a9300162a5c4df876903ea469c297836d09fa0174550816b22e6200c3d78e23076e005a02ec51110e20e4a005c2750002095c02290eb099a0e1c54989bf0ed2007c00d9103002e079408d91a7070a2a9c3ac800b154245b43588a9d025e197c0a2400b954e059c36d81bb153900060058079003e017415e8275234e44c4309801b008a16dc00088ef246602fc133834280f31ef400f400b8372007c02e8613001601f4139865d0fe1002e944801f00ba0acc30980450016053403c836903be46d49ef869083bf09d48d3801f229a48f46ed407980f2007a0dcd289003e184c2db90eb236a0aaa0a6d0eb00ba09d48d391310ede007c309801b02420d0c3f8823f249a0a0c0dc9233051e086202ec01f0c260114552805d154e43ac54e8659029a19bc2db836903be38ba121c04502422a4a0a6c045154a01745538a9d0cb243ac13a91a722621dbc00f924d1536184c2db836908be05349128c5d21a101765c08274803f09d4898801f068609d48ca804500ba09d45518b73152244c44df80a112421b2c2708b39153a2a7c2fe8a9a8323440c00b401f808a0174551801f247e005a00fc04500ba09d400f8b81154d007e022805d15261bcc0c18275008a0174551876d003606448be85291ada0cdc0e8801e8323011402e8275154626fc08d86f30306028449081e90eda006c55286210eae196c0c8936715422a7c8d386931139017602282750036095c02e8243166609e41c2838315f62cd400b832d0cb61d5c14383a913be064408d81e5165a4d9c8b68303165509e68d3827480bb090c13a804504f2005c8b282570516250c4ef805d15f62ccc59a875716460da424e428b81521c22143d13104e909e613a818304ef469c5c0839284eb09d487580a123022f8a13ac305048748f43b582c0826b08c409a8231048509ce02288b284e346d40384257a26208c419b8b6104871b5c000423f808a18fc57d420b84160fe41ad413b827607a402f823e818f116406387f484831f7c095423f88c20f3211ec48108f645a211cd0eb1ba108d631b86cb00e1089630782a1131608920f5c3e71d8503ae09781eb01d5089e18f86768417425c84583ed1c1507fe46e82dc80d31dac034407f8ed601fa0f6c25d03d906be0169141104a105c0d741eda64e19442b086bf03d907ee35f8731079e041c10541f183f620d20e5c71d193248ec1dd40b98e161c4c05c81fe835f012442e419b83361f8c5054197838a16c20afc5670e2617b40d7854e82bb078c45d81a714cd04c627087670ff103a674f80e907f60dc2074c0e907e20fbc70340e9914e421a02ac05507b102ce5ac80e901662ab43998b3c8167234c05940e996b203a4098800b12a202c44f481e90166017c0af8b67028713848ca4131801611844a840e996b207d4059876913d2002c4a88b6317024e7c5b7853324864bd45b484e114be13f40b38b6702861e6c3d48b5715d101a6034807e81672db4005895101d22d8c4f481e901662dac3ad8587155a05745ac40b396da27a4005895100be03a45b180b108c22d64098803f0f121e743e1870716924b5c556859d016504c60228ae881d304c45b58b5901d24bd2098c00b12a22d640cb8aad00c20af430985b716da165c0988dd0832f2db40aed1310016254419a8b49078627a2005c00b0142072c0ae85b7039605740cb825b2261072e11e800b16da02842cb8b6a82bb08f40058b6d167a065c0ae81cb0cc61e3c10f833506da0e1432b8b490d462d4a0e5c15d047a2cf4148800b16da0cbc3378b6f043e08e20aec23d155a072c000400b832e4bc4875823d032e4bc43b48b3d01422dac0f8815d15d201148be83b12342440c5a4800b16de2d4c16485dd1f5d057611e819725e22ab40f8815d012645f411380010da6065a0aec23d167a0a4452f811b025e065c9788aad03e245f48dd82271c6a357c11a8e3281d7057401780ea847b065c8c190eb04b243aca128745049e0a0a11dcb9f202e30220cbcb59032e2c5211cc65b20b5065e3458b8d14f204bc9d3837b032e0432092c01b0e5a3e5a084c109024a25740a2423789e6116a07dc0fb0da904260928499028a124478f400b80160422119c00b06b108be00583768443002c153421f80160b5206cc00b01b1082e005820a8173002c05c421d80160a1a041c00b01050866005830c841f002c10f41ff8016168a0c0c00b030104ce005813283f3002c1c741f7801618620bec00b02f9078e005874883c3002c2e640cb8016032a0bbc00b02ed0776005857082d3002c0b441db80160f420ebc00b101d075600590ee80ab002c02a41af80160e5a0d3c00b0ded06160058bb282e3002c274415d801605c2095c00b0bcd04a60058b5a821f002c561410580164f1a07fc00b021d0126005804881af)) (q (ReplayFast.packedGroup 6 0x82c0bf40ad90f2145c05693e9131601342c481770ec245948d588232396061457e92bf0a0e21740f6818b0b8a29b2056cbc3014e098491e40a78b0209ba01fc57f04dd002601f80eb001100fe5d68b1880132cd400b8b1900122cb401f8b228013277c0048b2b019e1cd49cf894302762c7a01fc50513be0024595846b02ce1b6c05680a700c6017c5998aa325e2250a004c9df026a2c643b79165027a138400481c5128500265918b35166619643ab84db019a07a402f824b160e2bec337803f06d204841978145066a4d6c004424b865217ba09ec135095e2c6209acb1901d62cd457d9131026a0cdc599865b0cde002a09ad131160e04f409a8b32827b03ac59a8017027a2c8a09ac33b026a2a8a075cb811631033e00080cf284e0cd458c40cf819e469c58c40cf8496459400b9427160e000458c88d3070a277c5998afb161e033c075894284972cd457d806913bd08f699f843a83db07b414442298ad605f206ec09700be0372113c0a90069087e11393a282130c8c9be8108843b2e043914025804a0f1a104c34b025d04ee26a813a83db0864125410b821607b20b2c56502c902b626880ac840b17cc10e41f18a7e09b209fc767027d07b626087d115dd0476565876f023a490c51f411d8306047456f8b81159504765688a3f13960474379801f0f6907262328018837321144e4403f89b6017c0f681f10372190c26d86a7111e1e843c68b211172072401f846525ea146421441f1865e137489a86a683db017c066866f0f6a04840a2935b257e37540228069166d07160759424837b0e348b2838a837707142f141a989c24bda0c8c94713c62cd41ab8b3682c31dbc0fa914d0a6104b6921812e811f4bfc04780988093005400684170e32209402440f99632028449e40698352000402286f3037a01a489891a7063a0cd407580f9161225148cf879b0fd6015c1b6866f164a002c090838305ea2c4207cc069234e0db489880eb00020cd418e876f037a06a402287570cb604b40f4805f0bde2c1424e84dd0b2e50f458385d701f104b60228939025a0d340c8893a80d306f40d48001008a1bcca0881bb0eae196c034866f162a2c64090859702c2016c02f893d249a020c589845f209906ee0d481ba80171aac00541bd8352011426c41bb808a2c6a0d4c7672486011400b811b06fe000437988d3072a06ea034c069000106260228b0082f703ac898413382f61dc404c40f9863e0aea078c045163903ae91081bd043e48ec076407d845243aa02bc72f2831013e0008018807707b41ae402f8ac2040a00ccc99003206a431b801980ae01f464e80f9009e015c01d802f00322474028d32b0a9243a498f80510265015e64c80568077326401d80579d8a03c401783d31fd20c7c128825b1e8a3ee41398056807700ec01780f1063e32747e88fe70aca46740b181f11f723d147f684a701d608f41398fa905f62dea07cc02f11fd00ee0c4803b2636013a079d1b511fd03c664c804f005e0f4c7f488ff0aca1c0404e8071136503ae01783d31fd246747dc80390aca0b8410288471f520c7c139404f809e3fb47f1802f01f23b1401c8c991fa212541e98fe90412175c0758e5d2352202407980f125163ea2078d19d1f720b2c4238f4481d700d407880ea84133fac07c8d3f1d8903e6027807d193203e20c4c02f123d01f60178fe919320f4a027c189078a00bc48f807d11fd00be9108c991f7200bc7628fd1150a3fa40278fa904123fb416b81011e8908267dc802f1d8a013c2b78031040a4e14104402f950a499c7f68fe9193243ac12c8fb90d363f440808f45005e013c98d8fa90c0e3f8a139c565150a23fc11e85650b0201748b480f924ca3b1211ec63711fe225c118c58121d1013e027928d1d89013e02790ea8413015c7a240f99fa23f8c5428dcb1fda157407c81cb91fe069e2b28581020503e634b86cb00463ee205fcc991239015e7d482df063a03e4118820905f6015c1308dcb27860c7c0a780bf0ff60ccc34b8c9914b5015e12e8fe91f52015c7f682d7031332647e840578b220c74104826100ae3ea417d82df264e3f441f28fdd01862dea02bc56f00ae09740188189264e3f4424b8fe30c8e236c0268ca9097201b42c29323235a34ea0c4c115077a224a02bc2591f7209747f4824f1e8a3ea49ae81151fda1b74223404f84b23ee402b825d04b2045413982591f72069c027405784ba09640188fe700ae393411e4057822a015c17991650396363c7e182e9031229aa0d3c11504ba09640d3827380ae15bc2dc41a784ba326411e856f0c9219cc38681a70faa220211ec25d1fd232647e88557049e3d1434b82591fda0bb416b84ad1f5208f47f1832b105621fa027c25d1fca1aa402784f10a0d01e6385807884df157c0814267800618a41204243825e1aaca08806483ef1cf407281f6847f19bc5c3814484330bac174814483cb0a445c68321175d00ce0f2803320690796823821904dd00ce0f28de90066451c889421983ca37a48a3821784ba48c2105c13102f1079664c84ef2069078e27083b683bf151c2a08102838f082c43e41bb825e04320dcc0cd008a20740008afb139e4a9c1e18af082d704ac082810282bf078c389812902bd056e3b0871b0a5505360a88e3a820716d418f85ae817f1eec0798539042d019677080651932) (ReplayFast.packedGroup 6 0x9a017cd3f005d02ce02d801904a2000202dc0190002016c00c800101264254057c04b0881016e00c8045063e09742b280af2506016c7458623212a17d48b28517002e42440c38d3f1df902be6ff85651eb2006400d8f9105460a548dc8019008a3a2c093884e80b7024c12e8dff0aca4a0c745805b24ca3bf2049c5d70032424c31880fe80b7045400c80d3008a024c02d80ed015e40c401788ee815f00642eb804501c6096c1b9800881571ec417682e11d75026e2a4810b0199021e5c68733158d020e5b091aa80e32174246406b8a961914324836480bb021c2e1403b8076022c18f81fb1932110c21c80870d7e077c035842300ba0774382406b80760c7c0fd86bf020e0c442b082370ec20f2202ec6bf00760c7c1e4403b993200ec35f8561048e2e0c17f402f9bfe053c77e4029805e160c014826704dd00a618f8001005e1d7c01492010ac601743194029863e000401785a70fbe2a14014860512aa067402ec31f04560342017c31f005e01ac02e82410ebe18cc07e90eb086a000447f405d80d600bc18f80a10c52180402e9393086606fc5c0831f068a01ae18f806b048e01c416685630d1e000431b407180061212035c0a10fbe1684001802f063e01cc24285ff01b610cc0008234805f1d7c035804b226618cc2ff8601005e1ff464c843d017a4eda035c5f10ebe18cc2ff860100d600be009802e80d71d7c3199133063e1ff464c80a100e210f403593b680ff12b41324055898a07d4974829100aa231c02f807f091629b400f8a3b00e61ccc2cd91951bca1b2c70e407f803e0a4402a88c70236234c11681c880ab44c419d812f00020cec0308210803f02ac5e98055003e095c0414055801201fc5418b9f06f601544cd809703ce28840a4809b00ee0c845e98bb7254e02cc057805f0b2a1e243c3879d0f5206540c684fd03864e5c26681588137026c19d8bd28137026c60580ab97022f4a04dc6f3010701fc11d866f025e05240a2407f975a2f4a03bc12f0292019202ac17b17a5012e64c923d00960c7c59c83e300fd012e0258afd00ee10c421b8a2b024e1fa402a80ec80ef48f412c804b199e2bf491e8a67010501569f4807c8097015464c85ed1702012c38e9165247a022c2b3815b248a1b0c0e781d1026e138c8f183270682044c129890a80ab0364025cc9900aa2e040259195046648f419d84e30ede490c055812f001612e408e404b9a7e48f402a804b17024654119833506762eb4005804500ee174400c40778292231c3fb83c30711015602a807701361ddc92281d300b204941a086cb1239026e12c923c81130db4091872680ef28ac02a834100ee035c1db882d0b160e5403a808907ae167a044c60d018d01de02a83410ece1adc11440558112051c0a0805500ee050c515823302e6037404d935b257e0f6c378409b8a3206dc0b3809a81bb04bc06e4167a7d2242a0a1c0770ec2459428b8727025e048c06e407780aa0224349923d0672076c03b87610e22081444a888080ef02240a3838d072a07bc28c829f25a901560a08089028e48f419c81670286039c25c83d502fa05d41c6839503de14648d992d500ee015451c81af123905f60448141247a0ce40b38143028e0dbc1be817380ea0d8c0f781b525aa089c0b94175828e1a4c8b285f30bda491438882050716153c0e7860f05a219541b585bd00b1059e2af8233014e041c3b08517046d050e2a4822303e1050604481470d2648f419c92b3227a029c0a0939f1162094c0d141418eee28ac1924089828248f419c84e304aa097c06b80a70112143c2d44141a47a0ce426784e304b209ac126850f15b104d61eb80e68247044c373807482431bcc11f40638dc61b8420d893e80c30484031806111f90486494805f138d015e270846e8017015c00540d7800609a41b385c701ae077a08ec04511b9022e2b0831f01160f2435686b902f903769d3810c81170c7c0cc822e80ab10ec04581d303b2113c02a84b909ed02f60078280803f2b2400f8a3d0a322b2406e80bd159e2aec09a865f0de64e5c3db90eb037200046ea40dd817a272456780dd15822aec190801f147a04d449781e902420a1408e876700ca0ebc8f68ac5256a0b240dc8dd681bb2b240fa917d017a2b3c55d865f13920484379866f27be051205ecac915ba459451e801f9702272400f8b8100122b741c08001026a24bc55d8acf0246141405e93971392133406e40bd95ba2aec567850500120e040c18135125e02f409181950f4e21242868ad7239e050c56a401f9576046c0c1801e826b05ec56440e791b6039c0a0801b00fd039e03e922301ce236c9d980ab00fa20ec911914111c61bbc0ba8689006204043eb40e7a446236c0808031003615ca055c1350c86238a04dc21f00fa488c8a0802d0156236c09a801b04f606bc3f28e551f2d01f646d922321d601f4073809b25d204f6465877b00d22bf4078409b91b6011409a88e32262504203ec07d02fe1fa40d0407da44601f409e8b270136040434088e302ce15320bfd22300fa04f4593809b02021a04471854d0326059e8df88db008a006c4148b1315ce117c7b18a03052a3d641f28f5e828343ac911413d84fa488c08087ff1136238a09ad221244503fe30b80eb808a033a066c09901fe0502056cc99102e02b40bb844d0e4208f2056c0ad0eba))) (q (q (ReplayFast.packedGroup 6 0x3a4112815e8067033c944808b26ba1c7401940cf8cde000c067808b09762492067c04b07361d9c0948c50806732642694013819e004c025847501a2233c01940d1819e1d8406e864901a103763b0804b0056033c009856b070e49fc28b800d002214bc16c81d102d2036602581712826083418c40cf8eee000c34a881e8123012c898403387824654025801308ea033c06891950096004c23a8033012204440a5913d25520b44241403380961204084803281a34654025801308ea14ac41080cf8a1a10c409788b10aee44f401940138096157c06786890ece4bec0b88649002619ca067c26f03be012c2c1803f063207440674033849200ca067c00308da09a2066c003018b159c0ae40c3800617d445d80f480ff01fc017403980aa00c41908038818300ac13040bd8056084a05bc02b123902966ed80a51d9902a6097809502410196230802480433c640108064814b104c00c402d805a2582051c02d01a102860168190813b00b407d4061805a018204dc02d11290266016866c812b00b4463408f805a3e5a042c02d0985020e01688b680fb00b441d4073805a2282038c02d25a101b601688fc80cf00b44b1405d805a25a202ac02d12bd0146016893c809f00b44cb404d805a2412024c02d130500e6016896c806b00b44d6403191f200b664c802d01da02f40168035039600c201ac0bd03e600c401686770b4a1c5a018c0bd005a2472015c02d006201b4026807304ba0332014c02901710076941933f043e007401580451ea6033a015c01d19323ed49418fbb07ee006200ec02b003a01248dd824f00e1007601c804f014a48ec64c802b006e087c01a91bb00a206b44bc848d104a06940ea801d226200ac01b91bb0072123441281bd03ca086c3b982cf10aa03641b54051891a01148988f970ef622d4465404fa2620e5201ccc99267e00ac8b2805d0cf900ae01680ed03560e6401581f3013100b691090eb00ce2a1401680b703e61b2464c80e7027e03bc04a402d817a006464c8a850142014403e804d1a764fa443c854715fa28ac0c7802d088610f41468519011e142425f84c1009e44c401c402d95fa063c542807d009a07cc05e80e5005a02a4107913108d2026c0ff4051818207cc64c8a8500fa013c3f490eb005a028c89881f700a202140cb80c32395014606091af02660312027cc99150a02f423440398aee0b72012c0b9063e013a011c025004603f2012c0dd0106008e2b2802326da35bc06e83fd07ce3a6404e8e908047008c08080511d42008c12880251c7635bc73982ed0072216400c405181ba00ec02840238aca008c7508055042e35ba02ac0dd00760ff474c40238aca03740118055150a35bc1f38e910b0208c4340810280ab0374028ce9907fa0142011ce45004601465428d6e8047037401c8e73004a38ec0288e67004645a474b405185da1e42011ce73004a38ec06e855d00461a5c07f402581ba0f145428d6f00aa3a6401d8ea100a2211c06e8e7300aa3a6401d8ea10aba2a146b78025101a21b41f38e910462069c3408697058a259c7334025950a037402a8e9900763a842ae80251add015654280f71add00e601c80551d32038c74e80f91ce61a740a981551d4238ec29e8d6e81f3038c74e856500aa3a648ce936d1c7605446b740e38072015474c86990d3e3a8473982c701f235bc90d814c80ab015407180f927bd015601c80e30d2e03741e2805524360cc44fd405580721a5c06e83c500aa35bc07e80ff834e15e2071c0e31c75015612e805481c7038c07c80e301fe00ec06e83c51ce6053c02a8d6e81ff00e407c8e7313f6053c12e8d6e81f3037412c825b01f1038e06e90eb1ade053c73983ff1d3a02742bc403980722a1406e803901070f1402ac0e7009a006405e915280a3129c3358e9b00a215e201cc0dd078a50ec5b08d6f1ce6053c71d80fd22a2038c6b78e73029e38ec07e8ea1063e03b402a914d1d060bac01c808301ba0f1498d866b1719015606e8e9b094e017c4ce8055130503f606e80f9878a50ea071c0dd01c63a641e2803b2875038e0718e7302aa35bc06e90eb04ba0fec74e40f787fa0372071c0dd01c60ff46b740e381ba0fec3288e9c81bb326474540db800618ca065c31f0173000c31840af993217b407380138e161c4c0458105002602e2001c003019a0c7c87591b5063e000447f8003a47a0c7c001804b17861102001c0030202000c875831f015d000e64c80030096032c08f831f0be2242c91f80748197000c18f86030be249040e040038c062ce4001804b0abe18ac0b580a70b8e032c0dd910704e1036607b838c8007028402584790006036459c8bc281b3000c05740d788ca007a068c965074e0022066cc9901cd023e1ed81f30a1a151c0478422817b05ec09e407f80fe071a059c2ab095a067a019c4cf0065024e70e869b1bc9016e2b18102808315fc2be8177145500be00c801b0002016c0598093212a093c02089c1017a0064059800100b6093c6ff8093212a15ac06880190002016c12780b3012642540259031008a00bc4774041819a0102068c0d323723a2a066c0190002016c1278dff0166006c02286132482087c74580d301f1010606680190002016c1278dff0166424c02280090082165c02f8944819b0064000805b049e02cc0499095003602f6076842f235a) (ReplayFast.packedGroup 6 0x7a012c3f91d82053c7da4023889a21849d84003800612da007c003001d007e001801e8013000c00440218006028200ec0030291006e0018852802f000c04d401380061cfa006c0031755001600680b7150a001400b80aa800b02dc542800d002e1bac00d8005007e0bb447d40058006004c00e81630aca069c1508231112e0ee40958293087a02b400240178006159412d84b7002e16ca006cc99001a00ac264400d950a375464c800d1fb5006e0158636802f16042d4401581e2232c034877a801b0fe400c40038ed6008c06590eb001a02e40ef876b043e000c06d80010c02016c146811711fd003605c801b002a003400b876b043e000c359921f087a0784146401b802e122406590eb000203ca00bc0cb21d6005c3b5801b001a009c012801b001a00841f680cb0002005c8ee8fde8037032c8758017004a00a400d8179243e4ee2014c1a324a601ea013c2af03ae1ba2010c0cb21d6005c0008dce802f1334320850d019643ac8ca80250ed6100420183e9002e009c15784b50042384c08782a50679009e0658001004a1334875801b02f202d200dc76b0a660744320850d043e000c040871f23ba2b6c0068015243e0a3200bc76b099a14cc0e880cb21d6087c00184cf002e077c131805b0936045c1464017819643ac64c81a280270d4c0fe827f0a3e080495381bc8023015400d8a6b0022025c57a4011802e009c5cb8b8d003601540098b930022118c4fa93a7025e136c06f8f15024213845c74027803601540098b930022118c28b93a7025e3c5a00bc027171a006c5358011088a001c02a80131726118c280850509522e445cb81cd0e0a005c0ee87b50b2e04bc78c4027993200440098b9300aa118c017401b971a01540098b93002227d401385550f6a006c0f18b8e804f2adc00d8b8f13ea004c5c9805522ca2e5c0138b9109fe14640f187b50cde2e1c2cb80bb0786017c8738b3b16f238ac3288762804f006c5c78511035227d40098b93002217e402a80b10f6a1dec372401b80aa27d4008877b0275004600980110036015400b80050ece490c5cb801317262bd41ca80750bba41ca00dcb8b00262e4c3da859700aa27d405d83c300be2cec5bc8737010a16dc11c401380aa004c0328b8a802f005c46585171932459400b802d048a0a4200bc029002e459401685171932006412280d6802f00a400b804500be2bd4000808f0036009c0c4813901d601148b2808300661d7408d8321037a055c373879901361fbc3438cff162e03242528b12802f01148b28016806700b4019804b0a2e1caa019c033005a1d74031816c806732648d38001005a145c87591650e560914025808700c23702016c669040e00dc01e86670cd200b4357803300f2046400340338a2e00f401b8442805b145c0198442804f0ce40464023800644ca010c0030c59004e00181b2800b004c00180c50006004c1198a2b000e012c002802d0b9249e2002c003002608cc0028035004200ac15540218006004c1198005006a009c01780230f6a012c2b58d3f26b2008405982150126053c4fb4035800e15a421a84312652014c06140058006004c11980050047008c2b5935919320aaa011c04b0ad634fc9ac8c99042a0bb40cf40058006004c1198a2b004e001c222804b0f6a022c8d592f503ea10c421b842b005e039c011912521d2028c03785971f3a4344861896b000a202489f8d3f0041009e0259131004d00b63f980c6804f00b401a8013004e00ec64c80e70ace000c025876709c2011c3578043097604b430d8ca7042a067c00781e4806b0d2c016c66f004f004c0018027069608cc001802d1932012c05e402da80a11940394027804e04bc01a8465013202540164035825e000c025807702920864016c3950219009e001801180aa11945c94007804e000c003804b009e00448d58bad02c200e2008c04f0006009c0208071005a001c64c804b00a201cc02c865b002200d202cd03d07c20fe41fb90451bde4fcc82d40518006119487b404f8082001c3374041804e000c0038c9900260d2c2708209007200ec03e4039805a027400781450cbe004401a846117f10046232845f009d003e21484650129001e92281d1039e17cc0258517000e1d840d891651932000c99f923d24fe4d64006800f00220164207831302de0e2c17e9169013e0362003c70b0026159c3b0804b247a49fc9ac8007001a0f6c0204027804e48f493f80110072000c02580192262011400d808f00a223943b385ea80a344c40469410807f35f40f58ec0807302442b59359267e012c00c888d008a0142013c02b267e004c001804b0046009c01d8163003244c464c802f007e13842f1817925ca00e40f280d300fe0a6c101403f804e326402591310056069c01f92e4804f326401580030096006400080270181022e03a8395069d00fe02591cb10f2039c137803f0b060c5203fc02b00fd01f625d8134808302bc0664013809644c4019804b0082022c00181630026157c97d81310d061a1428e879500fa32640458a8524fe003428a40418116000c1378041234e09ac045800302ca004c542855f020e029c3ca807d193216a2009c08b0066004c0258523115a07b2045c02b1932012c1c3801300060304135819701d100ce04880cf0e3a45940098003009632649ae9289011617b4019811311a2)) (q (ReplayFast.packedGroup 4 0x1c007400980520022007c01b000a0052005c66f0015000600289e3001e0ad44658001234e15444e692a707062784006841513a1003e018800f00da001402680070151003e5d68030801b004497a800d00320014003866f0a32004a006c01125ea001c002800f003e1464097800c801f003c3da80070021003e232800500ba1a5c033800f175a0042007c00f025e0482009c005000e0114005400d803a0484006400783ea1dbc8bd833b000743ac0008002800b326428b80050872004c92281cf0eee2e043b09165000e015c3df872300761c3c07384b9097a05bc01180d4800f145c002877722ca009c01684e2800b004c3bb851719322e043b09165000e1c4438e939f025e00ac40b84e1002e00a4012800515f100ae025802e802700cc3bb851717021d848b2812f006a043401583750e5649c40fc80a5002500ae01985f30112044c091802b00d619c201ad16517024e9a017c029048500ae2b380070c1e0882014c0450035009e3b0821c804b066c5328978803700ac001c0bf004a000c01286370032009c12d801a804f02d40708fde804b009464c8636804b148c01d8c9911fe069c362802511ba25e425c8527030100960128019003e119403640258a4600640138c990049009e01d8523003237546be8c991b8a12b4898804908ca) (ReplayFast.packedGroup 1 0x18009000a001c008800f00520cd4009801b001a01a4000800a8027001c014800500410046898800e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29359 : (runProg 6 (evenMask 217) (s29359,get4 s29359 0) p29359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h36 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s29359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7567,(R u1 Z4 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z4984 u76 76) u106 106),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1835 36),(R Z5841 u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u127 Z2837 127),Z6842,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3849,Z7735,(R u65 Z221 65)⟩,⟨Z1085,Z5167,Z1085,Z1085⟩,⟨(R Z2133 u106 106),(R Z6114 u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),Z6983,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4748 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5341 u32 32) u86 86),Z1364,Z1364⟩,⟨Z2355,Z6482,Z2355,Z2355⟩,⟨Z3198,Z7132,Z3198,Z3198⟩⟩,⟨⟨Z669,(R Z4851 u32 32),Z669,Z669⟩,⟨Z1520,(R Z5519 u90 90),Z1520,Z1520⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7431,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,Z7633,(R u1 Z36 1)⟩,⟨Z951,(R (R Z5039 u76 76) u106 106),Z951,Z951⟩,⟨(R u102 Z1906 102),Z5915,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2881,(R Z6868 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z275,Z3879,Z7758,Z275⟩,⟨(R Z1176 u88 88),(R Z5203 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2150,Z6250,Z2150,Z2150⟩,⟨Z3092,(R Z7021 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z475,(R Z4768 u86 86),Z475,Z475⟩,⟨Z1397,(R Z5395 u86 86),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6562,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3223,Z7159,Z3223,Z3223⟩⟩,⟨⟨Z709,Z4889,Z709,Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5570 u90 90) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,(R Z6772 u104 104),Z2678,Z2678⟩,⟨Z3437,Z7486,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,Z7657,(R u1 Z91 1)⟩,⟨Z989,(R Z5073 u86 86),Z989,Z989⟩,⟨(R u102 Z1975 102),Z5995,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4125 u86 86),Z7795,(R u79 Z335 79)⟩,⟨(R Z1204 u32 32),Z5244,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2230,Z6339,Z2230,Z2230⟩,⟨Z3112,(R Z7085 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4792 u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5429 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u113 Z2526 113),(R Z6646 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),(R Z7309 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4922 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5662 u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6794 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R Z7514 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3774,(R Z7690 u104 104),(R u36 Z160 36)⟩,⟨(R Z1021 u88 88),Z5099,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u36 Z2037 36),Z6038,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2986,(R Z6957 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z378,(R Z4541 u32 32),Z7845,Z378⟩,⟨Z1292,(R (R Z5313 u86 86) u90 90),Z1292,Z1292⟩,⟨(R u112 Z2274 112),(R Z6395 u88 88),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3151 127),(R Z7111 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z591,(R Z4818 u90 90),Z591,Z591⟩,⟨Z1492,(R Z5463 u32 32),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6715,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7374,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4950 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1819 36),(R Z5751 u32 32),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2776 u38 38),Z6819,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3547,(R Z7536 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7586,(R u1 Z12 1)⟩,⟨Z917,(R (R Z4995 u76 76) u106 106),Z917,Z917⟩,⟨(R u36 Z1840 36),(R Z5850 u106 106),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u127 Z2847 127),Z6846,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,Z7739,(R u65 Z232 65)⟩,⟨Z1092,Z5184,Z1092,Z1092⟩,⟨Z2138,Z6131,Z2138,Z2138⟩,⟨(R u127 Z3051 127),Z6992,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4752 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1371,(R Z5350 u86 86),Z1371,Z1371⟩,⟨(R (R Z2370 u38 38) u48 48),Z6510,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3203,Z7136,Z3203,Z3203⟩⟩,⟨⟨Z690,(R Z4856 u32 32),Z690,Z690⟩,⟨Z1542,(R Z5531 u90 90),Z1542,Z1542⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3394,(R Z7437 u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,Z7640,(R u1 Z42 1)⟩,⟨(R Z965 u81 81),(R Z5044 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1957 102),Z5954,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2886,Z6875,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z288 102),Z3883,Z7762,(R u102 Z288 102)⟩,⟨Z1181,(R Z5208 u90 90),Z1181,Z1181⟩,⟨Z2154,Z6290,Z2154,Z2154⟩,⟨Z3096,Z7057,Z3096,Z3096⟩⟩,⟨⟨Z484,(R Z4777 u106 106),Z484,Z484⟩,⟨Z1404,(R Z5403 u86 86),Z1404,Z1404⟩,⟨(R u112 Z2496 112),(R Z6574 u104 104),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3227,Z7164,Z3227,Z3227⟩⟩,⟨⟨Z715,Z4897,Z715,Z715⟩,⟨Z1645,(R Z5584 u90 90),Z1645,Z1645⟩,⟨Z2686,Z6777,Z2686,Z2686⟩,⟨Z3452,(R (R Z7494 u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R Z7670 u104 104),(R u65 Z116 65)⟩,⟨Z995,(R (R Z5077 u32 32) u86 86),Z995,Z995⟩,⟨Z2001,Z6007,Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R Z6932 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4259 u86 86) u90 90),(R Z7822 u104 104),(R u79 Z346 79)⟩,⟨Z1236,(R Z5265 u32 32),Z1236,Z1236⟩,⟨(R Z2240 u111 111),(R Z6358 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3116,(R Z7090 u88 88),Z3116,Z3116⟩⟩,⟨⟨(R Z562 u76 76),(R Z4799 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R Z5436 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2531 113),Z6663,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7315 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4934 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5727 u32 32),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2732 113),(R Z6798 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7519 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z179,Z3813,Z7696,Z179⟩,⟨Z1046,(R Z5103 u90 90),Z1046,Z1046⟩,⟨Z2083,Z6062,Z2083,Z2083⟩,⟨Z3002,Z6968,Z3002,Z3002⟩⟩,⟨⟨(R Z400 u88 88),Z4699,Z7852,(R Z400 u88 88)⟩,⟨Z1300,(R (R Z5320 u86 86) u106 106),Z1300,Z1300⟩,⟨Z2316,Z6411,Z2316,Z2316⟩,⟨(R u127 Z3162 127),Z7115,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4825 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1497,(R Z5489 u106 106),Z1497,Z1497⟩,⟨(R u113 Z2573 113),Z6720,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3297 127),Z7385,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4959 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1823 36),(R Z5820 u106 106),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2781,Z6824,Z2781,Z2781⟩,⟨Z3563,(R (R Z7549 u88 88) u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7611,(R u65 Z21 65)⟩,⟨Z937,(R (R Z5009 u32 32) u76 76),Z937,Z937⟩,⟨(R Z1893 u38 38),Z5856,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,Z6851,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7750 u104 104),(R u65 Z239 65)⟩,⟨(R Z1102 u18 18),(R Z5193 u86 86),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2142,Z6159,Z2142,Z2142⟩,⟨(R u127 Z3062 127),(R Z7002 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4756,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,(R Z5361 u86 86),Z1382,Z1382⟩,⟨(R u112 Z2378 112),Z6535,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3212,Z7142,Z3212,Z3212⟩⟩,⟨⟨Z694,Z4878,Z694,Z694⟩,⟨(R Z1550 u86 86),(R (R Z5537 u32 32) u90 90),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2647,Z6747,Z2647,Z2647⟩,⟨Z3412,(R Z7446 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3703,(R Z7645 u104 104),(R u82 (R u65 Z64 65) 82)⟩,⟨Z970,(R Z5054 u76 76),Z970,Z970⟩,⟨(R u102 Z1967 102),Z5966,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6883,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3984,Z7767,(R u15 Z309 15)⟩,⟨Z1188,Z5220,Z1188,Z1188⟩,⟨Z2159,Z6306,Z2159,Z2159⟩,⟨Z3101,Z7071,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4782,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1414,(R Z5411 u86 86),Z1414,Z1414⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6590,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3233 63),Z7169,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z719,(R (R Z4905 u76 76) u86 86),Z719,Z719⟩,⟨(R Z1656 u88 88),(R Z5605 u32 32),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2695,Z6782,Z2695,Z2695⟩,⟨Z3458,(R Z7500 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,Z7677,(R u65 Z127 65)⟩,⟨(R u82 Z1000 82),(R Z5083 u86 86),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2019,Z6018,Z2019,Z2019⟩,⟨(R u113 Z2956 113),(R Z6939 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z359,(R Z4284 u86 86),(R Z7831 u104 104),Z359⟩,⟨Z1274,(R Z5296 u106 106),Z1274,Z1274⟩,⟨Z2246,(R Z6367 u88 88),Z2246,Z2246⟩,⟨Z3120,(R Z7094 u88 88),Z3120,Z3120⟩⟩,⟨⟨Z580,(R Z4806 u106 106),Z580,Z580⟩,⟨Z1470,(R Z5443 u32 32),Z1470,Z1470⟩,⟨Z2541,Z6679,Z2541,Z2541⟩,⟨(R u127 Z3259 127),Z7331,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4939 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,(R (R Z5733 u32 32) u106 106),Z1783,Z1783⟩,⟨(R u113 Z2743 113),(R Z6803 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3528,(R (R Z7524 u88 88) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3827,(R Z7715 u104 104),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5113 u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2107,Z6070,Z2107,Z2107⟩,⟨(R (R Z3015 u90 90) u106 106),Z6973,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4736 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1309 u18 18),(R (R Z5327 u86 86) u90 90),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2327,Z6442,Z2327,Z2327⟩,⟨Z3175,(R Z7121 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),Z4833,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,Z5506,Z1506,Z1506⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6726,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3317,(R Z7399 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z792 79),(R Z4965 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 Z1827 36),Z5827,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u102 Z2793 102),Z6829,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3574,(R Z7554 u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3665,Z7626,(R u65 Z28 65)⟩,⟨Z943,(R Z5031 u76 76),Z943,Z943⟩,⟨(R u102 Z1899 102),Z5872,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2874,(R Z6863 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R Z270 u38 38),Z3875,Z7754,(R Z270 u38 38)⟩,⟨Z1154,(R (R Z5197 u32 32) u86 86),Z1154,Z1154⟩,⟨Z2146,Z6234,Z2146,Z2146⟩,⟨Z3085,(R Z7017 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z463,Z4763,Z463,Z463⟩,⟨Z1392,(R (R Z5370 u32 32) u86 86),Z1392,Z1392⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6551,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨Z3218,(R Z7155 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z702,(R Z4884 u106 106),Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,Z6767,Z2665,Z2665⟩,⟨Z3432,(R Z7454 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3713,Z7649,(R u82 (R u65 Z69 65) 82)⟩,⟨Z978,(R Z5062 u32 32),Z978,Z978⟩,⟨(R (R u102 Z1971 102) u104 104),Z5982,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2912,Z6891,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),Z4048,(R Z7779 u104 104),(R u15 Z320 15)⟩,⟨Z1195,(R (R Z5228 u90 90) u106 106),Z1195,Z1195⟩,⟨Z2217,Z6318,Z2217,Z2217⟩,⟨Z3108,Z7081,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),(R Z4786 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1429,(R Z5418 u90 90),Z1429,Z1429⟩,⟨(R u49 Z2515 49),Z6610,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),(R Z7293 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z723,(R Z4916 u76 76),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5644,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2699 u100 100),Z6788,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3465,(R (R Z7505 u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7685,Z139⟩,⟨(R u82 Z1010 82),(R Z5088 u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6026,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2977,(R Z6948 u88 88),Z2977,Z2977⟩⟩,⟨⟨Z370,(R Z4301 u86 86),Z7836,Z370⟩,⟨(R (R Z1286 u81 81) u90 90),Z5305,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u36 Z2256 36),(R Z6382 u88 88),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3124,Z7104,Z3124,Z3124⟩⟩,⟨⟨Z587,Z4812,Z587,Z587⟩,⟨Z1481,(R (R Z5457 u32 32) u106 106),Z1481,Z1481⟩,⟨(R u49 Z2546 49),Z6702,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),(R Z7355 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1813 u100 100),(R Z5738 u32 32),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2755,Z6815,Z2755,Z2755⟩,⟨Z3539,(R Z7528 u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3832,Z7730,(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R (R Z5141 u32 32) u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,Z6091,Z2122,Z2122⟩,⟨(R u63 Z3019 63),Z6979,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u32 32) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1341,Z1341⟩,⟨(R Z2345 u111 111),Z6458,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3194,Z7127,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),(R Z4838 u32 32),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,(R (R Z5510 u32 32) u90 90),Z1510,Z1510⟩,⟨(R u49 Z2609 49),Z6732,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3326,Z7422,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4974 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1831 36),Z5836,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2814 63),Z6836,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,(R Z7563 u88 88),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,Z7576,(R u1 Z5 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4986 u76 76),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u36 Z1836 36),(R Z5844 u106 106),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u127 Z2840 127),Z6843,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3854,Z7736,(R u65 Z225 65)⟩,⟨Z1086,(R Z5175 u106 106),Z1086,Z1086⟩,⟨(R Z2134 u106 106),Z6118,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6985 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4749 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R Z5344 u86 86),Z1366,Z1366⟩,⟨Z2358,Z6486,Z2358,Z2358⟩,⟨Z3199,Z7133,Z3199,Z3199⟩⟩,⟨⟨Z671,(R (R Z4852 u32 32) u106 106),Z671,Z671⟩,⟨Z1529,(R Z5520 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2624 113),Z6738,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3380,Z7432,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,Z7634,(R u1 Z37 1)⟩,⟨Z952,(R (R Z5040 u76 76) u106 106),Z952,Z952⟩,⟨Z1923,Z5931,Z1923,Z1923⟩,⟨Z2882,Z6870,Z2882,Z2882⟩⟩,⟨⟨(R u102 Z277 102),Z3880,Z7759,(R u102 Z277 102)⟩,⟨(R Z1177 u88 88),(R Z5205 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,Z6255,Z2151,Z2151⟩,⟨Z3093,Z7034,Z3093,Z3093⟩⟩,⟨⟨Z478,Z4769,Z478,Z478⟩,⟨Z1398,(R (R Z5400 u86 86) u106 106),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6563,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,Z7161,Z3224,Z3224⟩⟩,⟨⟨Z710,Z4893,Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5572 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2680,Z6773,Z2680,Z2680⟩,⟨Z3439,Z7487,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3721,Z7658,(R u1 Z100 1)⟩,⟨Z990,(R (R Z5074 u86 86) u90 90),Z990,Z990⟩,⟨(R (R u102 Z1976 102) u104 104),Z5998,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2940 113),(R Z6918 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4127 u86 86),(R Z7800 u104 104),(R u79 Z340 79)⟩,⟨Z1205,(R Z5247 u32 32),Z1205,Z1205⟩,⟨(R Z2236 u111 111),Z6342,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3113,(R Z7086 u88 88),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z555 79),(R Z4796 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5430 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u113 Z2527 113),(R Z6650 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),(R Z7310 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4923 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5705,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6795 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z7515 u88 88) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3793,Z7692,(R u36 Z161 36)⟩,⟨Z1023,Z5100,Z1023,Z1023⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨Z2989,(R Z6958 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z379,(R Z4543 u32 32),Z7847,Z379⟩,⟨Z1294,(R Z5314 u86 86),Z1294,Z1294⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6398 u88 88),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u127 Z3152 127),Z7112,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R (R Z4819 u90 90) u106 106),Z618,Z618⟩,⟨Z1494,(R Z5481 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2570 113),Z6716,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3294 127),(R Z7380 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4951 u76 76) u86 86),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u36 Z1820 36),(R Z5752 u32 32),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2777 u38 38),Z6820,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3553,(R (R Z7546 u88 88) u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7587,(R u1 Z18 1)⟩,⟨Z922,(R Z4999 u76 76),Z922,Z922⟩,⟨(R u36 Z1844 36),(R Z5851 u106 106),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u127 Z2849 127),Z6847,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,Z7740,(R u65 Z233 65)⟩,⟨Z1096,Z5185,Z1096,Z1096⟩,⟨Z2139,Z6147,Z2139,Z2139⟩,⟨(R u127 Z3056 127),(R Z6994 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4753,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1375,(R Z5351 u86 86),Z1375,Z1375⟩,⟨(R Z2373 u38 38),Z6514,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3208,(R Z7138 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z691,(R Z4857 u32 32),Z691,Z691⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5534 u32 32) u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3395,Z7441,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,Z7641,(R u1 Z44 1)⟩,⟨(R Z966 u81 81),(R Z5045 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1958 102),Z5955,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2896,Z6880,Z2896,Z2896⟩⟩,⟨⟨(R Z294 u86 86),Z3885,Z7763,(R Z294 u86 86)⟩,⟨Z1183,(R Z5211 u32 32),Z1183,Z1183⟩,⟨Z2155,(R Z6294 u88 88),Z2155,Z2155⟩,⟨Z3097,Z7065,Z3097,Z3097⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4778,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1408,(R Z5405 u86 86),Z1408,Z1408⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6579,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3228,Z7165,Z3228,Z3228⟩⟩,⟨⟨Z716,Z4901,Z716,Z716⟩,⟨(R Z1653 u88 88),(R Z5585 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2688,Z6778,Z2688,Z2688⟩,⟨Z3454,(R Z7497 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7671 u104 104),(R u65 Z117 65)⟩,⟨(R Z996 u18 18),(R Z5080 u86 86),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2002,Z6010,Z2002,Z2002⟩,⟨(R u113 Z2952 113),Z6934,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,(R (R Z4260 u86 86) u90 90),(R Z7824 u104 104),Z349⟩,⟨Z1259,(R Z5266 u32 32),Z1259,Z1259⟩,⟨(R Z2241 u111 111),(R Z6362 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3117,(R Z7091 u88 88),Z3117,Z3117⟩⟩,⟨⟨Z567,Z4800,Z567,Z567⟩,⟨Z1465,Z5440,Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6674,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3254 127),(R Z7317 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4935 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z5729 u32 32),Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R (R Z6799 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R Z7520 u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3816,Z7700,(R Z188 u76 76)⟩,⟨Z1048,(R (R Z5104 u32 32) u90 90),Z1048,Z1048⟩,⟨Z2084,Z6063,Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z6970,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4733 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1301,(R Z5324 u86 86),Z1301,Z1301⟩,⟨Z2318,Z6430,Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z7116,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4826,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5491 u106 106),Z1499,Z1499⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6721,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7389,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4961 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),(R Z5821 u106 106),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u102 Z2782 102),Z6826,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3564,(R (R Z7550 u88 88) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z7616 u104 104),(R u65 Z23 65)⟩,⟨Z939,(R (R Z5010 u32 32) u76 76),Z939,Z939⟩,⟨(R Z1894 u38 38),Z5866,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,Z6853,Z2859,Z2859⟩⟩,⟨⟨Z247,Z3868,(R Z7751 u104 104),Z247⟩,⟨Z1129,(R (R Z5194 u86 86) u90 90),Z1129,Z1129⟩,⟨Z2143,Z6163,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7006,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z455,(R Z4757 u32 32),Z455,Z455⟩,⟨Z1388,(R (R Z5365 u32 32) u86 86),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z6539,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,Z7151,Z3214,Z3214⟩⟩,⟨⟨Z695,Z4880,Z695,Z695⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5539 u32 32) u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u36 Z2655 36),Z6764,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3417,Z7450,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,Z7646,(R u65 Z65 65)⟩,⟨Z975,(R Z5055 u76 76),Z975,Z975⟩,⟨(R u102 Z1968 102),Z5970,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6885,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3985 u86 86),Z7768,(R u15 Z314 15)⟩,⟨Z1189,Z5221,Z1189,Z1189⟩,⟨Z2211,Z6310,Z2211,Z2211⟩,⟨Z3105,Z7072,Z3105,Z3105⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4783,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1418,(R Z5415 u86 86),Z1418,Z1418⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6591,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3234 63),Z7170,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z720,(R Z4906 u76 76),Z720,Z720⟩,⟨(R Z1657 u88 88),(R Z5606 u32 32),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2696 u100 100),Z6783,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3460,(R Z7501 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z7679,(R u65 Z128 65)⟩,⟨Z1004,(R Z5085 u86 86),Z1004,Z1004⟩,⟨Z2022,Z6019,Z2022,Z2022⟩,⟨(R u113 Z2958 113),Z6943,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z365,(R (R Z4288 u86 86) u106 106),(R Z7832 u104 104),Z365⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5297 u106 106),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u36 Z2250 36),(R Z6371 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3121,Z7095,Z3121,Z3121⟩⟩,⟨⟨Z581,Z4808,Z581,Z581⟩,⟨Z1478,(R Z5447 u106 106),Z1478,Z1478⟩,⟨(R u49 Z2542 49),Z6682,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3261 127),Z7340,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4940 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R (R Z5735 u32 32) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6804 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3530,(R Z7525 u88 88),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3828,(R Z7716 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5116 u32 32),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2108,(R Z6074 u104 104),Z2108,Z2108⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6975 u104 104),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4737 u76 76) u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1310 u18 18),(R (R Z5328 u86 86) u90 90),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2328,Z6450,Z2328,Z2328⟩,⟨Z3177,Z7123,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),Z4835,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5507,Z1507,Z1507⟩,⟨Z2594,Z6728,Z2594,Z2594⟩,⟨Z3319,(R Z7407 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4967 u76 76) u90 90),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u36 Z1828 36),Z5830,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2796 102),Z6830,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3575,(R Z7556 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3666,Z7630,(R u65 Z32 65)⟩,⟨Z948,(R Z5033 u76 76),Z948,Z948⟩,⟨(R u102 Z1900 102),Z5883,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2875,(R Z6864 u104 104),Z2875,Z2875⟩⟩,⟨⟨(R Z271 u38 38),Z3876,Z7755,(R Z271 u38 38)⟩,⟨Z1167,(R Z5200 u86 86),Z1167,Z1167⟩,⟨Z2147,(R Z6238 u88 88),Z2147,Z2147⟩,⟨Z3086,(R Z7018 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z471,Z4765,Z471,Z471⟩,⟨Z1393,(R (R Z5371 u32 32) u86 86),Z1393,Z1393⟩,⟨(R u112 Z2390 112),Z6555,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3220,(R Z7156 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z704,(R Z4886 u106 106),Z704,Z704⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5564 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2666 36),Z6768,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3433,Z7458,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,Z7650,(R u65 Z70 65)⟩,⟨Z980,(R Z5066 u106 106),Z980,Z980⟩,⟨(R (R u102 Z1972 102) u104 104),Z5990,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z6894 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4060 u76 76) u86 86),(R Z7781 u104 104),(R u79 Z328 79)⟩,⟨Z1198,(R Z5232 u90 90),Z1198,Z1198⟩,⟨Z2219,(R Z6322 u104 104),Z2219,Z2219⟩,⟨Z3109,(R Z7082 u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z519 15),(R Z4787 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1438,(R (R Z5420 u32 32) u90 90),Z1438,Z1438⟩,⟨(R u49 Z2518 49),Z6618,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3241 63),Z7304,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4918 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5650,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2701 49),Z6790,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3498,(R Z7509 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7686,Z141⟩,⟨(R u82 Z1011 82),Z5089,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6027,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2978,(R Z6949 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z372,(R Z4303 u86 86),Z7837,Z372⟩,⟨(R Z1287 u81 81),Z5310,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u36 Z2257 36),(R Z6387 u88 88),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u63 Z3127 63),Z7106,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z588,(R Z4813 u90 90),Z588,Z588⟩,⟨Z1482,(R Z5459 u32 32),Z1482,Z1482⟩,⟨(R u49 Z2547 49),Z6703,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z7359,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4946 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1814 u100 100),(R Z5740 u32 32),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z6816,Z2764,Z2764⟩,⟨Z3540,(R Z7530 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3842,Z7731,(R u1 Z206 1)⟩,⟨Z1078,(R Z5145 u32 32),Z1078,Z1078⟩,⟨Z2125,Z6094,Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z6980,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4743 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R (R Z5337 u86 86) u90 90),Z1343,Z1343⟩,⟨(R Z2347 u111 111),Z6459,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3195,Z7128,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R Z4842 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,(R (R Z5514 u90 90) u106 106),Z1517,Z1517⟩,⟨(R u49 Z2610 49),Z6733,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7424,Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4976 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1832 36),Z5837,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u63 Z2815 63),Z6837,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3581,(R Z7564 u88 88),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,Z7577,(R u1 Z6 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4988 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u36 Z1837 36),(R Z5845 u106 106),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u127 Z2841 127),Z6844,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3858,Z7737,(R u65 Z226 65)⟩,⟨Z1090,(R Z5176 u106 106),Z1090,Z1090⟩,⟨Z2135,Z6122,Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6989,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4750 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z5345 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2367,Z6490,Z2367,Z2367⟩,⟨Z3200,Z7134,Z3200,Z3200⟩⟩,⟨⟨Z688,(R Z4853 u32 32),Z688,Z688⟩,⟨Z1530,(R (R Z5521 u32 32) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3392,Z7433,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z7636 u104 104),(R u1 Z39 1)⟩,⟨Z960,(R (R Z5041 u76 76) u106 106),Z960,Z960⟩,⟨(R u102 Z1955 102),Z5935,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2884,Z6871,Z2884,Z2884⟩⟩,⟨⟨(R u102 Z282 102),Z3881,Z7760,(R u102 Z282 102)⟩,⟨(R Z1179 u88 88),(R Z5206 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2152,Z6282,Z2152,Z2152⟩,⟨Z3094,Z7035,Z3094,Z3094⟩⟩,⟨⟨Z481,(R Z4770 u90 90),Z481,Z481⟩,⟨Z1402,(R (R Z5401 u86 86) u106 106),Z1402,Z1402⟩,⟨(R u112 Z2492 112),Z6566,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3225,Z7162,Z3225,Z3225⟩⟩,⟨⟨Z711,Z4895,Z711,Z711⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5579 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2682,Z6774,Z2682,Z2682⟩,⟨Z3445,(R Z7489 u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3722,Z7659,(R u1 Z104 1)⟩,⟨(R Z991 u18 18),(R Z5075 u86 86),(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z1977,Z5999,Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6925 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4128 u86 86),Z7815,(R u79 Z343 79)⟩,⟨(R Z1208 u32 32),Z5255,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),(R Z6350 u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3114,(R (R Z7088 u88 88) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z556 79),(R Z4797 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5432 u32 32),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R u113 Z2528 113),Z6654,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3250 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4926 u32 32) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5725 u32 32) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6796 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3512,(R Z7516 u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z162,Z3799,Z7694,Z162⟩,⟨Z1025,Z5101,Z1025,Z1025⟩,⟨(R u36 Z2049 36),(R Z6046 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2990,Z6959,Z2990,Z2990⟩⟩,⟨⟨Z380,(R Z4544 u32 32),Z7849,Z380⟩,⟨Z1295,(R Z5315 u86 86),Z1295,Z1295⟩,⟨Z2300,Z6402,Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7113,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4823 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,Z5487,Z1495,Z1495⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6717 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3295 127),(R Z7381 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4952 u76 76) u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1821 36),(R Z5817 u106 106),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2778 u38 38),(R Z6822 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3559,(R (R Z7547 u88 88) u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7596,(R u65 Z19 65)⟩,⟨Z935,(R (R Z5004 u32 32) u76 76),Z935,Z935⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z6849 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3862,(R Z7748 u104 104),(R u65 Z237 65)⟩,⟨(R Z1098 u18 18),Z5190,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2140,Z6150,Z2140,Z2140⟩,⟨(R u127 Z3057 127),Z6998,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4754 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z5352 u32 32) u86 86),Z1376,Z1376⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6530,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3209,Z7139,Z3209,Z3209⟩⟩,⟨⟨Z692,(R Z4858 u32 32),Z692,Z692⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5535 u32 32) u90 90) u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3397,Z7442,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,Z7642,(R u65 Z62 65)⟩,⟨(R Z967 u81 81),(R Z5048 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1959 102),Z5958,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2906 u104 104),Z6881,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z300,Z3886,Z7765,Z300⟩,⟨Z1185,(R Z5215 u106 106),Z1185,Z1185⟩,⟨Z2156,Z6298,Z2156,Z2156⟩,⟨Z3099,Z7067,Z3099,Z3099⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4779,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1409,(R Z5409 u86 86),Z1409,Z1409⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6582,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3229,Z7166,Z3229,Z3229⟩⟩,⟨⟨Z717,Z4902,Z717,Z717⟩,⟨(R Z1654 u88 88),(R Z5586 u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2691,(R Z6779 u88 88),Z2691,Z2691⟩,⟨Z3455,(R Z7498 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z7672 u104 104),(R u65 Z118 65)⟩,⟨(R u82 Z998 82),(R (R Z5081 u86 86) u106 106),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,Z6011,Z2015,Z2015⟩,⟨(R u113 Z2953 113),Z6935,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,(R Z4264 u86 86),(R Z7829 u104 104),Z353⟩,⟨Z1260,(R Z5267 u32 32),Z1260,Z1260⟩,⟨Z2242,(R Z6363 u88 88),Z2242,Z2242⟩,⟨Z3118,(R Z7092 u88 88),Z3118,Z3118⟩⟩,⟨⟨Z576,Z4801,Z576,Z576⟩,⟨Z1466,Z5441,Z1466,Z1466⟩,⟨(R u113 Z2537 113),Z6675,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3256 127),(R Z7319 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4937 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1770 36),(R Z5730 u32 32),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R Z6800 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R Z7521 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3823,Z7702,(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R (R Z5108 u90 90) u106 106),Z1063,Z1063⟩,⟨Z2096,Z6066,Z2096,Z2096⟩,⟨(R Z3013 u90 90),Z6971,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4734 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1304,(R Z5325 u86 86),Z1304,Z1304⟩,⟨Z2319,Z6438,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z643,(R Z4827 u32 32),Z643,Z643⟩,⟨Z1500,(R Z5492 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2575 113),Z6722,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3299 127),Z7395,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4963 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1825 36),Z5823,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u102 Z2787 102),Z6827,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3566,(R (R Z7551 u88 88) u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R Z7617 u104 104),(R u65 Z24 65)⟩,⟨Z940,(R (R Z5011 u32 32) u76 76),Z940,Z940⟩,⟨(R Z1896 u38 38),Z5867,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,Z6854,Z2871,Z2871⟩⟩,⟨⟨Z259,Z3873,(R Z7752 u104 104),Z259⟩,⟨Z1130,(R Z5195 u86 86),Z1130,Z1130⟩,⟨Z2144,Z6165,Z2144,Z2144⟩,⟨Z3068,Z7007,Z3068,Z3068⟩⟩,⟨⟨Z459,Z4760,Z459,Z459⟩,⟨Z1389,(R (R (R Z5366 u32 32) u86 86) u106 106),Z1389,Z1389⟩,⟨(R u102 Z2383 102),Z6546,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,(R Z7153 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z696,Z4881,Z696,Z696⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5540 u32 32) u90 90),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u36 Z2661 36),(R Z6765 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3418,Z7451,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7647,(R u65 Z66 65)⟩,⟨Z976,(R Z5057 u86 86),Z976,Z976⟩,⟨(R u102 Z1969 102),(R Z5974 u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6887 u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3987 u86 86),(R Z7776 u104 104),(R u15 Z315 15)⟩,⟨Z1192,(R Z5222 u90 90),Z1192,Z1192⟩,⟨Z2212,Z6311,Z2212,Z2212⟩,⟨Z3106,Z7077,Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4784 u86 86),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1425,(R Z5416 u86 86),Z1425,Z1425⟩,⟨(R u49 Z2510 49),Z6594,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3235 63),Z7171,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z721,(R (R Z4910 u32 32) u76 76),Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5607 u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2697 u100 100),Z6784,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3462,(R Z7502 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,Z7683,(R u65 Z129 65)⟩,⟨Z1005,(R Z5086 u86 86),Z1005,Z1005⟩,⟨(R (R Z2024 u104 104) u111 111),Z6022,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2961,Z6944,Z2961,Z2961⟩⟩,⟨⟨Z366,(R Z4292 u86 86),Z7833,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),Z5300,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u36 Z2251 36),(R (R Z6374 u88 88) u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3122,Z7096,Z3122,Z3122⟩⟩,⟨⟨Z585,Z4810,Z585,Z585⟩,⟨Z1479,Z5451,Z1479,Z1479⟩,⟨(R u49 Z2543 49),Z6686,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7346 u104 104),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4941 u32 32) u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R (R Z5736 u32 32) u106 106),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6805 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,(R Z7526 u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3830,(R Z7717 u104 104),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5120 u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2109,Z6082,Z2109,Z2109⟩,⟨(R (R Z3017 u90 90) u106 106),Z6977,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z406,(R Z4738 u76 76),Z406,Z406⟩,⟨Z1311,(R (R (R Z5329 u32 32) u86 86) u90 90),Z1311,Z1311⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3182,Z7125,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4836,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5508,Z1508,Z1508⟩,⟨(R u49 Z2598 49),Z6729,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z7408 u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R (R (R Z4968 u32 32) u76 76) u90 90),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u36 Z1829 36),Z5831,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2801 u86 86),(R Z6832 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3577,(R Z7558 u88 88),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3668,Z7631,(R (R u65 Z34 65) u81 81)⟩,⟨Z949,(R (R Z5036 u76 76) u106 106),Z949,Z949⟩,⟨(R u102 Z1901 102),Z5903,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2878,(R Z6866 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R Z272 u38 38),Z3877,Z7756,(R Z272 u38 38)⟩,⟨Z1168,(R (R Z5201 u86 86) u106 106),Z1168,Z1168⟩,⟨Z2148,Z6242,Z2148,Z2148⟩,⟨Z3087,(R Z7019 u104 104),Z3087,Z3087⟩⟩,⟨⟨Z472,Z4766,Z472,Z472⟩,⟨Z1394,(R (R Z5372 u32 32) u86 86),Z1394,Z1394⟩,⟨(R u102 Z2394 102),Z6558,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3221,(R Z7157 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z705,(R Z4887 u106 106),Z705,Z705⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5567 u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2667 36),Z6769,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3434,(R Z7471 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3716,Z7651,(R u82 (R u65 Z71 65) 82)⟩,⟨Z987,Z5070,Z987,Z987⟩,⟨(R (R u102 Z1973 102) u104 104),Z5991,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2921 49),Z6896,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4096 u76 76) u106 106),Z7788,(R u79 Z331 79)⟩,⟨Z1201,(R Z5233 u90 90),Z1201,Z1201⟩,⟨Z2223,Z6330,Z2223,Z2223⟩,⟨Z3110,(R Z7083 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4788 u32 32) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5424 u90 90) u106 106),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u49 Z2524 49),Z6619,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3242 63),(R Z7307 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4919 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5656 u32 32) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2705 49),Z6792,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3500,(R Z7511 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z158,Z3771,Z7687,Z158⟩,⟨(R u82 Z1012 82),(R Z5091 u32 32),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2029 u111 111),Z6030,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2981,(R (R Z6952 u88 88) u104 104),Z2981,Z2981⟩⟩,⟨⟨Z374,(R Z4304 u86 86),Z7839,Z374⟩,⟨Z1289,Z5311,Z1289,Z1289⟩,⟨Z2258,(R Z6390 u88 88),Z2258,Z2258⟩,⟨(R u63 Z3128 63),Z7107,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z589,(R Z4814 u90 90),Z589,Z589⟩,⟨Z1490,(R Z5461 u32 32),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6707,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z7361,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4947 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1815 u100 100),(R Z5745 u32 32),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,Z6817,Z2768,Z2768⟩,⟨Z3545,(R (R Z7532 u88 88) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3847,Z7732,(R u1 Z212 1)⟩,⟨Z1079,(R Z5146 u32 32),Z1079,Z1079⟩,⟨(R Z2130 u106 106),Z6098,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6981,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4744 u76 76) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,(R (R Z5338 u86 86) u90 90),Z1362,Z1362⟩,⟨Z2348,(R Z6466 u104 104),Z2348,Z2348⟩,⟨Z3196,(R Z7130 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4846,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1518,(R Z5516 u90 90),Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z6734 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3353,Z7425,Z3353,Z3353⟩⟩,⟨⟨(R u82 Z906 82),(R (R Z4977 u76 76) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u36 Z1833 36),(R Z5838 u106 106),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2826 63),Z6839,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,(R Z7565 u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,Z7578,(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4991 u32 32) u76 76),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1838 36),(R Z5846 u106 106),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2846 127),Z6845,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3859,Z7738,(R u65 Z227 65)⟩,⟨Z1091,Z5178,Z1091,Z1091⟩,⟨Z2137,Z6130,Z2137,Z2137⟩,⟨(R u127 Z3050 127),Z6990,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4751,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1370,(R Z5349 u86 86),Z1370,Z1370⟩,⟨(R (R Z2369 u38 38) u48 48),Z6494,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3201,Z7135,Z3201,Z3201⟩⟩,⟨⟨Z689,(R Z4854 u32 32),Z689,Z689⟩,⟨Z1536,(R Z5529 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R Z6741 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3393,Z7434,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3690,Z7639,(R u1 Z40 1)⟩,⟨(R Z964 u81 81),(R Z5042 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1956 102),Z5943,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2885,Z6873,Z2885,Z2885⟩⟩,⟨⟨(R u102 Z286 102),Z3882,Z7761,(R u102 Z286 102)⟩,⟨(R Z1180 u88 88),(R Z5207 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2153,Z6286,Z2153,Z2153⟩,⟨Z3095,(R Z7054 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z483,(R Z4773 u32 32),Z483,Z483⟩,⟨Z1403,(R (R Z5402 u86 86) u106 106),Z1403,Z1403⟩,⟨(R u112 Z2493 112),Z6567,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3226,Z7163,Z3226,Z3226⟩⟩,⟨⟨Z714,Z4896,Z714,Z714⟩,⟨Z1644,(R Z5580 u90 90),Z1644,Z1644⟩,⟨Z2684,Z6776,Z2684,Z2684⟩,⟨Z3451,(R Z7490 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3724,(R Z7668 u104 104),(R u65 Z115 65)⟩,⟨(R Z992 u18 18),(R Z5076 u86 86),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨Z1978,(R Z6002 u104 104),Z1978,Z1978⟩,⟨(R u113 Z2946 113),Z6929,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4257 u86 86) u90 90),(R Z7819 u104 104),(R u79 Z344 79)⟩,⟨Z1235,(R (R Z5261 u32 32) u106 106),Z1235,Z1235⟩,⟨(R Z2238 u111 111),(R Z6354 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3115,(R Z7089 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),(R Z4798 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5435,Z1447,Z1447⟩,⟨(R u113 Z2530 113),Z6655,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3252 127),(R Z7314 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4930 u76 76) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1737 u38 38),(R Z5726 u32 32),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6797 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3515,(R Z7518 u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z173,Z3810,Z7695,Z173⟩,⟨Z1044,(R Z5102 u90 90),Z1044,Z1044⟩,⟨(R (R Z2054 u38 38) u48 48),Z6054,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z2992,(R Z6964 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z390,Z4697,Z7850,Z390⟩,⟨Z1298,(R (R Z5316 u32 32) u86 86),Z1298,Z1298⟩,⟨Z2312,Z6410,Z2312,Z2312⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4824 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z5488 u106 106),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6719,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7382 u104 104),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4955 u32 32) u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1822 36),(R Z5818 u106 106),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2779 u38 38),Z6823,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3561,(R (R Z7548 u88 88) u104 104),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7604,(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z5005 u32 32) u76 76) u106 106),Z936,Z936⟩,⟨(R Z1892 u38 38),Z5855,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),Z6850,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3863,(R Z7749 u104 104),(R u65 Z238 65)⟩,⟨(R Z1101 u18 18),Z5191,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2141,Z6151,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z6999,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4755,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,(R Z5360 u86 86),Z1381,Z1381⟩,⟨(R u112 Z2377 112),Z6534,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3210,Z7141,Z3210,Z3210⟩⟩,⟨⟨Z693,(R Z4876 u106 106),Z693,Z693⟩,⟨(R Z1549 u90 90),(R (R Z5536 u32 32) u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2645,Z6746,Z2645,Z2645⟩,⟨Z3399,Z7444,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,Z7643,(R u65 Z63 65)⟩,⟨(R Z969 u81 81),(R Z5049 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1960 102),Z5959,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2907 u88 88),Z6882,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3980,Z7766,(R u15 Z308 15)⟩,⟨Z1186,Z5219,Z1186,Z1186⟩,⟨Z2157,Z6302,Z2157,Z2157⟩,⟨Z3100,Z7070,Z3100,Z3100⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4781,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1410,(R Z5410 u86 86),Z1410,Z1410⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6583,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3232 63),Z7167,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z718,Z4903,Z718,Z718⟩,⟨Z1655,(R (R Z5601 u32 32) u106 106),Z1655,Z1655⟩,⟨(R Z2694 u100 100),Z6781,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3456,(R Z7499 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7675,(R u65 Z126 65)⟩,⟨(R u82 Z999 82),(R Z5082 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2016,Z6015,Z2016,Z2016⟩,⟨(R u113 Z2955 113),Z6936,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z356,(R (R Z4272 u32 32) u86 86),(R Z7830 u104 104),Z356⟩,⟨Z1273,(R Z5295 u106 106),Z1273,Z1273⟩,⟨(R u36 Z2244 36),(R Z6366 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3119,(R Z7093 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z579,(R Z4802 u32 32),Z579,Z579⟩,⟨Z1469,Z5442,Z1469,Z1469⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6678,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3257 127),Z7329,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1772 36),(R Z5731 u32 32),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2739 113),(R Z6801 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3527,(R Z7522 u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3826,Z7703,(R Z190 u100 100)⟩,⟨Z1064,(R Z5112 u90 90),Z1064,Z1064⟩,⟨Z2104,Z6067,Z2104,Z2104⟩,⟨(R (R Z3014 u90 90) u106 106),Z6972,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4735 u76 76) u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1307,(R Z5326 u86 86),Z1307,Z1307⟩,⟨Z2326,Z6439,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z7118,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4831 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1505,(R Z5493 u106 106),Z1505,Z1505⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6724 u104 104),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7396,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4964 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1826 36),Z5826,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u102 Z2791 102),Z6828,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3572,(R Z7553 u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,Z7624,(R u65 Z25 65)⟩,⟨Z941,(R (R Z5029 u76 76) u106 106),Z941,Z941⟩,⟨Z1897,Z5868,Z1897,Z1897⟩,⟨Z2872,Z6855,Z2872,Z2872⟩⟩,⟨⟨Z261,Z3874,(R Z7753 u104 104),Z261⟩,⟨Z1153,(R Z5196 u86 86),Z1153,Z1153⟩,⟨Z2145,Z6167,Z2145,Z2145⟩,⟨Z3071,(R Z7016 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z462,(R Z4761 u106 106),Z462,Z462⟩,⟨Z1390,(R (R Z5367 u32 32) u86 86),Z1390,Z1390⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6547,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨Z3216,(R Z7154 u104 104),Z3216,Z3216⟩⟩,⟨⟨Z697,Z4882,Z697,Z697⟩,⟨Z1553,(R (R Z5541 u32 32) u90 90),Z1553,Z1553⟩,⟨(R u36 Z2664 36),Z6766,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3420,Z7452,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3710,Z7648,(R u82 (R u65 Z67 65) 82)⟩,⟨Z977,Z5058,Z977,Z977⟩,⟨(R u102 Z1970 102),Z5978,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6889,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u32 32),(R Z7777 u104 104),(R u15 Z318 15)⟩,⟨Z1194,(R (R Z5224 u32 32) u90 90),Z1194,Z1194⟩,⟨Z2214,Z6314,Z2214,Z2214⟩,⟨Z3107,Z7079,Z3107,Z3107⟩⟩,⟨⟨Z512,(R (R Z4785 u86 86) u90 90),Z512,Z512⟩,⟨Z1427,(R Z5417 u86 86),Z1427,Z1427⟩,⟨(R u49 Z2514 49),Z6599,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3237 63),Z7172,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z722,(R (R Z4914 u76 76) u106 106),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5635 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2698 u100 100),(R Z6786 u104 104),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3463,(R Z7503 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,Z7684,(R u65 Z130 65)⟩,⟨Z1006,(R Z5087 u86 86),Z1006,Z1006⟩,⟨(R (R Z2025 u104 104) u111 111),Z6023,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2965,(R Z6947 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z369,(R Z4296 u86 86),Z7835,Z369⟩,⟨(R (R Z1285 u81 81) u90 90),Z5304,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2252,(R Z6378 u88 88),Z2252,Z2252⟩,⟨Z3123,Z7102,Z3123,Z3123⟩⟩,⟨⟨Z586,Z4811,Z586,Z586⟩,⟨Z1480,(R Z5456 u32 32),Z1480,Z1480⟩,⟨(R u49 Z2544 49),Z6691,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7350,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4944 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1812 u100 100),(R (R Z5737 u32 32) u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2753,Z6806,Z2753,Z2753⟩,⟨Z3536,(R Z7527 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,Z7724,(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5127 u32 32),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2121,Z6090,Z2121,Z2121⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z411 1),(R Z4739 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1314 u18 18),(R (R Z5332 u86 86) u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2344 u111 111),Z6455,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3188,Z7126,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),Z4837,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,(R Z5509 u90 90),Z1509,Z1509⟩,⟨(R u49 Z2607 49),Z6730,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3324,(R Z7410 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4972 u76 76) u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1830 36),Z5835,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2806,Z6834,Z2806,Z2806⟩,⟨Z3578,(R Z7562 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3680,Z7632,Z35⟩,⟨Z950,(R (R Z5037 u76 76) u106 106),Z950,Z950⟩,⟨(R u102 Z1905 102),Z5907,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2880,(R Z6867 u104 104),Z2880,Z2880⟩⟩,⟨⟨(R Z273 u38 38),Z3878,Z7757,(R Z273 u38 38)⟩,⟨Z1171,(R Z5202 u86 86),Z1171,Z1171⟩,⟨Z2149,Z6246,Z2149,Z2149⟩,⟨Z3091,(R Z7020 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z474,Z4767,Z474,Z474⟩,⟨Z1396,(R Z5394 u86 86),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6559,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3222,Z7158,Z3222,Z3222⟩⟩,⟨⟨Z708,(R Z4888 u106 106),Z708,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5569 u90 90) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2669,Z6771,Z2669,Z2669⟩,⟨Z3436,(R Z7472 u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7653 u104 104),Z88⟩,⟨Z988,Z5071,Z988,Z988⟩,⟨(R (R u102 Z1974 102) u104 104),Z5994,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2930 49),Z6898,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4112 u76 76),Z7794,(R u79 Z334 79)⟩,⟨(R Z1203 u32 32),(R Z5236 u32 32),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2224,Z6338,Z2224,Z2224⟩,⟨Z3111,(R Z7084 u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z550 79),(R Z4791 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1442 u90 90),(R Z5428 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6642 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),(R Z7308 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4921 u76 76) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5660 u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6793 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3501,(R Z7512 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,Z7688,(R u36 Z159 36)⟩,⟨Z1016,(R Z5095 u106 106),Z1016,Z1016⟩,⟨(R u36 Z2036 36),Z6031,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2984,(R Z6956 u88 88),Z2984,Z2984⟩⟩,⟨⟨Z375,(R Z4312 u86 86),Z7841,Z375⟩,⟨Z1291,Z5312,Z1291,Z1291⟩,⟨(R u36 Z2262 36),(R Z6394 u88 88),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3140 63),Z7108,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z590,(R (R Z4815 u32 32) u90 90),Z590,Z590⟩,⟨Z1491,(R Z5462 u32 32),Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6713,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3292 127),(R Z7363 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4949 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5750 u32 32),Z1817,Z1817⟩,⟨(R Z2774 u38 38),Z6818,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3546,(R Z7534 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3848,(R Z7734 u104 104),(R u1 Z213 1)⟩,⟨Z1080,(R Z5147 u32 32),Z1080,Z1080⟩,⟨(R Z2131 u106 106),Z6106,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6982,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4746 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R (R Z5339 u86 86) u90 90),Z1363,Z1363⟩,⟨Z2354,Z6474,Z2354,Z2354⟩,⟨Z3197,Z7131,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4847,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1519,(R Z5518 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6736,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,Z7429,Z3372,Z3372⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4980 u32 32) u76 76),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u36 Z1834 36),(R Z5840 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2834 127),(R Z6841 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,(R Z7566 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29359 ok29359)
