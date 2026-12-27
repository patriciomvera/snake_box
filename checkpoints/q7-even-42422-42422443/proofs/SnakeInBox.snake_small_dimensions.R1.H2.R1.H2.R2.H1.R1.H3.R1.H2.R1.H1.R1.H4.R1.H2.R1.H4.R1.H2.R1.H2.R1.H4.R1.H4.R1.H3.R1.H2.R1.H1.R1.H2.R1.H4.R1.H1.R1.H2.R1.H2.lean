import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s28001 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 7305793462074738245692) (lf 57349)) (node (lf 1368227) (lf 1080983768276009050) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385855918146) (lf 1080977167783411756) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 7453331359479384997900) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3342709) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723149) (lf 702645107706527768) (lf 59927477723149) (lf 59927477723149)) (node (lf 133604958691475) (lf 9150539929242110165056) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676557187077582389332) (lf 7748515297854340235284) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 963853891463200792) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 1044912086343999500) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 111061815083046) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 954870335600754742) (lf 14698111115) (lf 14698111115)) (node (lf 68723570745373) (lf 9150368779262130241576) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 1062964968028889170) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3162451) (lf 9003056046445689634876) (lf 1204363)) (node (lf 30239724199943) (lf 9150269686876188377104) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388921869) (lf 954858784151928878) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 7748542315054057996300) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 9150341748868272947224) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 1080980466318344268) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 8560054952304818077732) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 963859940924637212) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 85767007600668) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718556701) (lf 945846088077295652) (lf 68725718556701) (lf 68725718556701)) (node (lf 909407) (lf 127554758180906) (lf 909407) (lf 909407))) (node (node (lf 121506840682645) (lf 107214866972730) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806208975238779568160) (lf 927833887450169384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 6567779557548658819084) (lf 7047274535) (lf 7047274535)) (node (lf 3375401) (lf 134155183489116) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1613957) (lf 3539291) (lf 1044946171204337738) (lf 1613957)) (node (lf 1333122668064743460) (lf 954842291477250064) (lf 1333122668064743460) (lf 1333122668064743460)) (node (lf 59929625468941) (lf 954863182198439990) (lf 59929625468941) (lf 59929625468941)) (node (lf 13577380161132323242088) (lf 93468420816916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 89619861700624) (lf 9731956875) (lf 9731956875)) (node (lf 12685041813) (lf 8855256894083166552088) (lf 12685041813) (lf 12685041813)) (node (lf 134705007206597) (lf 954876379022393422) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 7453286336677250744356) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 100066497314860) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 864776895462899740) (lf 16711688377) (lf 16711688377)) (node (lf 843877) (lf 14764728412) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 127555295051826) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 116561319460940) (lf 778255) (lf 778255)) (node (lf 1614019) (lf 8855419032465845207080) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 7305676342096147333132) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 909824986633027634) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 129205167055019) (lf 7896134284241535614992) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 954865383906115642) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679219) (lf 120956211920916) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 89619862355984) (lf 9731956877) (lf 9731956877)) (node (lf 1098981675520901284) (lf 981868287690899480) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135254360342726) (lf 9150666041026793046100) (lf 135254360342726) (lf 135254360342726)) (node (lf 8389615723) (lf 8707709969688055742500) (lf 8389615723) (lf 8389615723))) (node (node (lf 10805780629) (lf 10939760684) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393259) (lf 927827293467426844) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 909834883244310596) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 115461338054716) (lf 3375377) (lf 3375377))) (node (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 12027736546106338197510) (lf 1080966172666970156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7181262891) (lf 6789203536828359393292) (lf 7181262891) (lf 7181262891)) (node (lf 3473729) (lf 7748515317645549535288) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 8707746011679214305340) (lf 155659)) (node (lf 24741763391493) (lf 1117024662070427760) (lf 24741763391493) (lf 24741763391493)) (node (lf 99740291233317385788735498) (lf 116556554731564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110016824881924623630630956) (lf 8707709956493916209164) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 702645109854011416) (lf 25841409253391) (lf 25841409253391)) (node (lf 8043744303020015894674) (lf 9150548936441364922432) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13724936101522781798484) (lf 9002893894868871446548) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15944596496403) (lf 89620667007004) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 756690502258327580) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 9932890132) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658288700) (lf 127554489745446) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 1116999922186387510) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 8855256902879259574312) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 6051198665889813790732) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 127556905664586) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3293523) (lf 7748542345840383574084) (lf 1597587)) (node (lf 100617059377319) (lf 7084252365015470014480) (lf 100617059377319) (lf 100617059377319)) (node (lf 59929625469003) (lf 8043735274921919152174) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194343) (lf 1062926485121794060) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 12550856883) (lf 864774695634173976) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 1080981565829988428) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 103365099356196) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295441557) (lf 89620667662364) (lf 14295441557) (lf 14295441557)) (node (lf 11511308769138242404376) (lf 981870486713892892) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 14832853149) (lf 93464864358442) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 6936804527508742930474) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730837) (lf 927848738507571264) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 1116985074618302504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911047) (lf 7305649320498383061004) (lf 16040911047) (lf 16040911047)) (node (lf 3260715) (lf 6936804531906789441586) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 8707854105766852788298) (lf 11074183301)) (node (lf 15637749927) (lf 7084369458605781860368) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139655) (lf 9150512902146787754038) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132188991568) (lf 7748398204264028389396) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 837753101896597528) (lf 16443138197) (lf 16443138197)) (node (lf 1098999269653364932) (lf 963883578277150798) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 6936804524210208047140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 10939367468) (lf 12282159239) (lf 12282159239)) (node (lf 106115288604825) (lf 927827290380402716) (lf 106115288604825) (lf 106115288604825)) (node (lf 942183) (lf 16375513183) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 107764488110136) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 119859854393420) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 1080956277868068904) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 97865930522636) (lf 15638257833) (lf 15638257833)) (node (lf 3277113) (lf 1098976173398556722) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3375473) (lf 1187973) (lf 1187973)) (node (lf 1053937981793255562) (lf 7896161305839299887120) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052884099088) (lf 963875879145537600) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 7231925398996240449556) (lf 16846332147) (lf 16846332147))) (node (node (lf 1543675923) (lf 89620398571544) (lf 1543675923) (lf 1543675923)) (node (lf 1098981675520786580) (lf 7896134288639582126104) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1108003719927611542) (lf 981902374833176662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315739) (lf 1062939679261327396) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 878307492130979886) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8043744272225569259548) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 1062957271447494724) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 134153036005436) (lf 3490065) (lf 3490065))) (node (node (lf 1319069) (lf 963886881576763476) (lf 1319069) (lf 1319069)) (node (lf 13893165191) (lf 954868679756480556) (lf 13893165191) (lf 13893165191)) (node (lf 15906726059) (lf 6936804511016068513804) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 909828285167910968) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 7748542341442337062972) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 5756068777307456864272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1053962173398212802) (lf 1080983764853276716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623227781164) (lf 7748515293456293724172) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 702645113075236888) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1116998269026631744) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 8117513229723985657876) (lf 16443662549) (lf 16443662549))) (node (node (lf 10182981044251920580612) (lf 878304192388087836) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 7822176177757792567324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126020867820175514) (lf 945837291984273428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056891) (lf 6936804525309719674918) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 878307492936286266) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 8855274917277769089064) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 7231790286609372577804) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 15570108496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3227993) (lf 9002956971651933814852) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 9150287701274697891856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 9150666020136072118318) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943791) (lf 8560280119092047478796) (lf 16040943791) (lf 16040943791))) (node (node (lf 85771571798154) (lf 105564055560256) (lf 85771571798154) (lf 85771571798154)) (node (lf 16308986035) (lf 1080947480969183256) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045589) (lf 1117012562409111628) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 11006509092) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 864783498371137576) (lf 1237015) (lf 1237015)) (node (lf 12416639145) (lf 7822203199355556839452) (lf 12416639145) (lf 12416639145)) (node (lf 778327) (lf 12819300408) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 7453367404769078444074) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1153027620231151800) (lf 7896161319033439420456) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266164902) (lf 8707601870102859120652) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506477) (lf 7231970451485188653106) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 9003074072938827055186) (lf 4764852231)) (node (lf 15637881001) (lf 9150449830861283524624) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 9150666024534118629430) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 97866467393556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 107212048007184) (lf 13892968591) (lf 13892968591)) (node (lf 12416491669) (lf 7896071238244798824472) (lf 12416491669) (lf 12416491669)) (node (lf 1098999269653250196) (lf 9150666037728258162766) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153058410315284712) (lf 7748461263454904713252) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 116561319460908) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 1080949679992700956) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1044932977064927282) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 115461069619256) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 10939760716) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1116988373152940076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081641) (lf 108861046964236) (lf 16712081641) (lf 16712081641)) (node (lf 3391803) (lf 846777890384609336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384593) (lf 3482023) (lf 1384593) (lf 1384593)) (node (lf 24741897609229) (lf 8043744265628499492880) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 105561438388288) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 7748434233061047418900) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570453523) (lf 878307490654584856) (lf 5570453523) (lf 5570453523)) (node (lf 31339772698647) (lf 927825094444171288) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120868889) (lf 1117024657305698416) (lf 8120868889) (lf 8120868889)) (node (lf 16846119099) (lf 6567806593440074252326) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 963877534318641198) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 1116978477817331740) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1044943972181205062) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 115461874925636) (lf 3277077) (lf 3277077))) (node (node (lf 1319057) (lf 1117009268907638868) (lf 1319057) (lf 1319057)) (node (lf 8486466157489704943750) (lf 105561438289964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250155) (lf 828739302619283468) (lf 16846250155) (lf 16846250155)) (node (lf 3293509) (lf 9002920936257845018680) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1044938474622943292) (lf 1138823)) (node (lf 1026913085091496068) (lf 684626313297985552) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8634058124478159274122) (lf 136347764326444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16108069098) (lf 7453376395475658784780) (lf 16108069098) (lf 16108069098))) (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 756688305382555672) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 1080977167783411788) (lf 5704933397) (lf 5704933397)) (node (lf 1117027414004498644) (lf 6936723459416915230756) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10268876947) (lf 107212853313564) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023607) (lf 9150341751067296202780) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 11006631972) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 101166478721066) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 963877535123947578) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 7822284270745919422504) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 8559955859918876213260) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 129756465823826) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 9003074065242245660740) (lf 4630814725)) (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162573) (lf 8043645207327418089526) (lf 59928820162573) (lf 59928820162573)) (node (lf 1974385) (lf 6567779561946705330196) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 878285499884830736) (lf 3154255887) (lf 3154255887)) (node (lf 12416606373) (lf 7084369463003828371480) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785941) (lf 7896161339924160348238) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131113) (lf 129753378816036) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838675991) (lf 1080956280485314600) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719513) (lf 7084387479601361141788) (lf 106115288719513) (lf 106115288719513)) (node (lf 1802400) (lf 13154115652) (lf 1802400) (lf 1802400)) (node (lf 8658067569) (lf 107764085456946) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 107215269625920) (lf 270351) (lf 270351)) (node (lf 565315) (lf 8043744278822639026216) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 93467883945996) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 7748515314347014651954) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (node (lf 58827026571307) (lf 981863889644388368) (lf 58827026571307) (lf 58827026571307)) (node (lf 130855776862350) (lf 864793391358541882) (lf 130855776862350) (lf 130855776862350)) (node (lf 140753663525096) (lf 108861583835156) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1225023080250851340) (lf 963877532305375248) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16443220133) (lf 864774699660869656) (lf 16443220133) (lf 16443220133)) (node (lf 5839151127) (lf 8855401042256591503444) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 7231970443788607258660) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3825475609) (lf 131952334995500) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 7896134290838605381660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 882808887433527356) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 107764756545596) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 963883580894396494) (lf 2214830097) (lf 2214830097)) (node (lf 1026937276495052932) (lf 1116992771199516716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9150666052579048063144) (lf 120955675049996) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 8707709980683172020280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2885787659) (lf 3195253) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 9150666003643397701648) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092925651) (lf 9150512907644345892928) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 7748479269057321205780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161191059) (lf 954870333587488792) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 954846692208443416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 189124053745688) (lf 882782499154460684) (lf 189124053745688) (lf 189124053745688)) (node (lf 68727732019261) (lf 101166210285606) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1080956277062205480) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1044946171204460618) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 134153572876356) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 119852807847980) (lf 1908933) (lf 1908933)) (node (lf 68727060930667) (lf 8707691942095406694412) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227975) (lf 8707854095871248138296) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 7453367414664683094076) (lf 155653)) (node (lf 1400995) (lf 1080983770423492698) (lf 1400995) (lf 1400995)) (node (lf 99739700883462732043010058) (lf 113258019799084) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 846753701128798220) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 11068316684945203691532) (lf 6715317487938654404632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 133605361377491) (lf 954868682440998976) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724936103172250681444) (lf 8117450179329202356244) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 89620399226904) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 9150666008041444212760) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 1062926485121916940) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 11140726822) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 14698373275) (lf 14698373275)) (node (lf 11658900734477227884572) (lf 7084369471799921393704) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906709733) (lf 1044956066809110620) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 13556645962) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3195219) (lf 7453376426261984362564) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 684626316519211024) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 1116988373153185838) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 8117477196528920117260) (lf 7584210991) (lf 7584210991))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284424723) (lf 756688308603781144) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852499029) (lf 1117009263874179148) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 8707628904894762926116) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537345173) (lf 963877533110681628) (lf 10537345173) (lf 10537345173)) (node (lf 66524816023593) (lf 927827290380140572) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 990882084351082532) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 129753781469226) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682637) (lf 105564055633984) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 954855485617045544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 6789140486433576091660) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 129757942218856) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3277149) (lf 1062960569982255178) (lf 10000375941)) (node (lf 101716168335525) (lf 1080943082922672144) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947140) (lf 1116992771199696950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510992464) (lf 6567806583544469602324) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 107212047745040) (lf 9731956871) (lf 9731956871)) (node (lf 16443220147) (lf 9150404799263056248856) (lf 16443220147) (lf 16443220147)) (node (lf 121510330671253) (lf 8043744299713359953998) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 801730898994544676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429659287) (lf 102265520603180) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 8043645193033766928412) (lf 12416524441) (lf 12416524441)) (node (lf 876645) (lf 15570108511) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 129754318340146) (lf 17249018097) (lf 17249018097))) (node (node (lf 86441664369572614215221262) (lf 117658683621452) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 9150566937645734903848) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 7748398199865981878284) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424567) (lf 945853783786258482) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187975) (lf 3260781) (lf 1187975) (lf 1187975)) (node (lf 129205167022219) (lf 8043708236831480463376) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843418129) (lf 8043744288718243676218) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255332403) (lf 127553281785876) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715085) (lf 107212048400400) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675520901268) (lf 1080947480969445400) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 118211594469526) (lf 1080980467123880020) (lf 118211594469526) (lf 118211594469526)) (node (lf 8389615707) (lf 8560172045895129923620) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393365) (lf 8322048044) (lf 12416393365) (lf 12416393365)) (node (lf 7010609527555859234970) (lf 7896161312436369653788) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925315) (lf 945863680263340100) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 120958896275516) (lf 3408145) (lf 3408145))) (node (node (lf 10805813401) (lf 1117005968225271886) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 1116994970222805036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 7305712370893166362636) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 8117450199120411656248) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 9002893916859104002108) (lf 286739)) (node (lf 55528357437477) (lf 131952335093872) (lf 55528357437477) (lf 55528357437477)) (node (lf 129207314800843) (lf 1080981565829988396) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016382146554406048989228) (lf 7305793435686459179020) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 7600761203478323494936) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929188018558074372242) (lf 981890280205271104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724936103172250566740) (lf 8560181044298291658772) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 46731190542357) (lf 819744752848519196) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 6862945485923151052828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020867820241098) (lf 882786897200971796) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 114852675792889672121417788) (lf 129753513033766) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 100066497888310) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 9150404808059149271080) (lf 12953559197) (lf 12953559197)) (node (lf 16443613413) (lf 6272559594774731063308) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 129755928952906) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 8707773037675025088580) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 702640711807500304) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132458688525) (lf 8855392014166615818286) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194319) (lf 8560235083095773691916) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 89620667195420) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12282388627) (lf 83567984345112) (lf 12282388627) (lf 12282388627)) (node (lf 7852433429) (lf 1117010363385823308) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 107763145932836) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312389) (lf 92369915838504) (lf 10537312389) (lf 10537312389)) (node (lf 11511308765289750265880) (lf 1080949679992438812) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14832803997) (lf 1044928579018416170) (lf 14832803997) (lf 14832803997)) (node (lf 2105535) (lf 8707691958588081111082) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 954870336271843392) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557171361) (lf 92367298854952) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 738667310071709708) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 7231952437086679138354) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 9003074068540780544074) (lf 13221666949)) (node (lf 12416524453) (lf 9150404794865009737744) (lf 12416524453) (lf 12416524453)) (node (lf 61028197556239) (lf 8855392018564662329398) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192107241) (lf 8117333085738890510356) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 12685090981) (lf 864774696439644184) (lf 12685090981) (lf 12685090981)) (node (lf 990909030104334484) (lf 8855419053356566134862) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 7231952429390097743908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 13086851116) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184553) (lf 954848888547278876) (lf 136902151184553) (lf 136902151184553)) (node (lf 942187) (lf 882803389875388466) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 108863999754296) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564833) (lf 131952334995532) (lf 1564833) (lf 1564833)) (node (lf 11953940565911115702338) (lf 1116985074887098408) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16175145189) (lf 101164465455116) (lf 16175145189) (lf 16175145189)) (node (lf 3309881) (lf 9002956961756329164850) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3408241) (lf 1253509) (lf 1253509)) (node (lf 1053944578863022218) (lf 8855391997673941401616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513271052884082704) (lf 981890277923455040) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 16443662547) (lf 7305712375291212873748) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812111379) (lf 107212584615960) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 8043708241229526974488) (lf 1499191) (lf 1499191)) (node (lf 8120885333) (lf 9150666042126304673878) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 95668450983982) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 8855401011470265925660) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 909835982755938374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522833) (lf 108864805060676) (lf 3522833) (lf 3522833))) (node (node (lf 12953329817) (lf 981901280086278228) (lf 12953329817) (lf 12953329817)) (node (lf 15503909063) (lf 963875879145439276) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819)) (node (lf 3195205) (lf 8117477220718175928376) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 8707773033276978577468) (lf 1204357)) (node (lf 10773348921001831055364) (lf 684626311150501904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 981897982089117834) (lf 119855089664044) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131957302051044) (lf 8560172032700990390284) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971431) (lf 756688303235072024) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 954876376337989708) (lf 6241820755) (lf 6241820755)) (node (lf 136905641205973) (lf 8707809040083765051412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10182981046450943836164) (lf 864780749122306076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 7895963154052764991516) (lf 1515577) (lf 1515577)) (node (lf 1126020317460381850) (lf 990873288258060308) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056879) (lf 846767994779959334) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 102265520750650) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 9150422822457658785832) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 7453151215494289850380) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 15838576720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 9003002007648207601732) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 756683905188560912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 864791189114060854) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8707908114877520871436) (lf 16040911055) (lf 16040911055))) (node (node (lf 85771370446980) (lf 119857706909763) (lf 85771370446980) (lf 85771370446980)) (node (lf 16308920467) (lf 1116976278525018136) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 1117024657037197388) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 115459727441956) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910035) (lf 878307491728326696) (lf 1677910035) (lf 1677910035)) (node (lf 12416639129) (lf 7084369465202851627036) (lf 12416639129) (lf 12416639129)) (node (lf 778319) (lf 12348809272) (lf 778319) (lf 778319)) (node (lf 1153058960071049406) (lf 8707908131370195288106) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 8117414155484147122316) (lf 1080971125838446656) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595545760) (lf 8855392010868080934952) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 6272640659568023879692) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 7748479285549995622450) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 9003074085033454960744) (lf 4765048839)) (node (lf 1044936279962468516) (lf 864770301614358544) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130855776895174) (lf 1116992771468492854) (lf 130855776895174) (lf 130855776895174)) (node (lf 132507124990184) (lf 101165002326036) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 927831143100301328) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 8043645190834743672856) (lf 16443187365) (lf 16443187365)) (node (lf 1761367) (lf 1080977168588996686) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 8117396144929766834212) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 31337759301653) (lf 117658683621420) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064487979) (lf 1116978477548535836) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 1062947375842844722) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 127555697705016) (lf 3219847) (lf 3219847))) (node (node (lf 855771900466610318) (lf 13087244364) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 97926681115943859833552900) (lf 864791188308672556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803241) (lf 111060070252556) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473723) (lf 7748479288848530505784) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384601) (lf 3506545) (lf 1384601) (lf 1384601)) (node (lf 59926403964965) (lf 8855401004873196158992) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438002440724053245970) (lf 7822347334334842257472) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 8707664924895688933396) (lf 16846315731) (lf 16846315731))) (node (node (lf 10134659219) (lf 89620398833688) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 7896161310237346398232) (lf 30239992635415) (lf 30239992635415)) (node (lf 189124053745748) (lf 105014367084580) (lf 189124053745748) (lf 189124053745748)) (node (lf 1130536563082215610) (lf 6789167522324991524902) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 10537361555) (lf 1080959579020197934) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 819747494782402600) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 1062958370959122502) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 120959433146436) (lf 3293461) (lf 3293461))) (node (node (lf 1581217) (lf 116561319788628) (lf 1581217) (lf 1581217)) (node (lf 15637995717) (lf 113254932774956) (lf 15637995717) (lf 15637995717)) (node (lf 15772246187) (lf 7748461250260765179916) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 1062950674377605176) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3260753) (lf 1062952873400860732) (lf 1204359)) (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 7822239238048180518958) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906717924) (lf 8560181039900245147660) (lf 15906717924) (lf 15906717924))) (node (node (lf 24740957921293) (lf 3539325) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 7822176175558769311768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 1117005965339246668) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 927831143905607708) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772715033) (lf 756690507627036700) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718605853) (lf 882795693293994020) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 103365502009386) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 1080966176089964602) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564855) (lf 8855301938875533361192) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 8707529812508821061644) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 134154512400466) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1155205) (lf 3391835) (lf 8707773038774536716358) (lf 1155205)) (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468997) (lf 8855301946572114755638) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129856946257) (lf 7231862348601457147924) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301739535) (lf 734172510832263184) (lf 5301739535) (lf 5301739535)) (node (lf 12416606357) (lf 819738700165857304) (lf 12416606357) (lf 12416606357)) (node (lf 134704470319301) (lf 8043735292514105196622) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528306077753) (lf 134151425392676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 1116985077504344104) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297241) (lf 837755297698627612) (lf 136901614297241) (lf 136901614297241)) (node (lf 17181671584) (lf 13556768842) (lf 17181671584) (lf 17181671584)) (node (lf 8658067521) (lf 111062620389426) (lf 8658067521) (lf 8658067521))) (node (node (lf 778273) (lf 113260637044812) (lf 778273) (lf 778273)) (node (lf 581699) (lf 8855401018067335692328) (lf 581699) (lf 581699)) (node (lf 13282196226605860044900) (lf 6567806579146423091212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 9002893911361545863218) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (node (lf 90068884532266470469812234) (lf 1116971880478769168) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071970524325265550) (lf 1080966172667117626) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1990771) (lf 111060607123476) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728588) (lf 981874338628845584) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 16443220117) (lf 927825091357147160) (lf 16443220117) (lf 16443220117)) (node (lf 7986667543) (lf 9150548947436481200212) (lf 7986667543) (lf 7986667543)) (node (lf 1153058410180968632) (lf 7453331372673524531236) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10330428900450345598996) (lf 131954482479148) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94905178124558541550600218) (lf 8043708243428550230044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 1044938474623066172) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 108864268189756) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 963883583041880142) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 100063880069164) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 127552744914956) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 9002857885863061717048) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033271307) (lf 3228021) (lf 5033271307) (lf 5033271307)) (node (lf 33538124849165) (lf 1080943083728535568) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211795902611) (lf 927847084676726848) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 8707709960891962720276) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 963859940656201752) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8043744270026546003992) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 189124053729304) (lf 891789698409218060) (lf 189124053729304) (lf 189124053729304)) (node (lf 70926889558109) (lf 103365233573926) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12550627475) (lf 864791194952532022) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 1116985074618040360) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693605) (lf 1062960569982378058) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 111063962566726) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 15570878660) (lf 131948912148524) (lf 15570878660) (lf 15570878660)) (node (lf 62129722712141) (lf 9002839847275296391180) (lf 62129722712141) (lf 62129722712141)) (node (lf 3260743) (lf 9003002001051137835064) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 882808886426894396) (lf 286725)) (node (lf 1466531) (lf 1117012567442522202) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 963886874261880876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 7748479264659274694668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 6862891440528599253016) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410953375891) (lf 8043744292016778559552) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681428) (lf 8560172037099036901396) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 7748434236364146507923) (lf 107212585271320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1080947481775046680) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 738671709124853780) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 115459861659686) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 981884785264377910) (lf 1286173) (lf 1286173)) (node (lf 12953559227) (lf 819747496258879528) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 1062970465587028060) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 115462277578826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3227987) (lf 8707755023276515573828) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 7822347324439237607470) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 8707773006888699510796) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017453136196747268) (lf 3473791) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11289920813158002606098) (lf 819738698689380376) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820693) (lf 116556554731596) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 97867541135396) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 1080953531236483100) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023577) (lf 954848888547016732) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492372788973043788) (lf 1062939679261450276) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105595) (lf 134151828045866) (lf 2105595) (lf 2105595))) (node (node (lf 103914386137229) (lf 107215269232704) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 963862685006004264) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 6936714439023520940044) (lf 16040927463) (lf 16040927463)) (node (lf 3457321) (lf 134155988795496) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 8707809069770579001418) (lf 11074117765)) (node (lf 11342766245) (lf 1116971880478507024) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939107644646129676) (lf 7896134305132256542774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13577380161132323242064) (lf 7231889370199221420052) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 819744752043212816) (lf 11745239183) (lf 11745239183)) (node (lf 12013838485) (lf 819738703387082776) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206549) (lf 8855401038958056620110) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 7748434241857140441124) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12282159251) (lf 105564055535660) (lf 12282159251) (lf 12282159251)) (node (lf 16711622825) (lf 9150449837458353291292) (lf 16711622825) (lf 16711622825)) (node (lf 942181) (lf 15838576735) (lf 942181) (lf 942181)) (node (lf 2105593) (lf 134152364916786) (lf 2105593) (lf 2105593))) (node (node (lf 1319067) (lf 117660831105100) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 981877086065737768) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 8560054939110678544396) (lf 16175145191) (lf 16175145191)) (node (lf 3178809) (lf 990889780731052082) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253511) (lf 3309933) (lf 1253511) (lf 1253511)) (node (lf 837765199679471754) (lf 9150512881256066826256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271052884099148) (lf 927847081589702720) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 7718199347) (lf 129752305074196) (lf 7718199347) (lf 7718199347))) (node (node (lf 87970662170764) (lf 878287699444989976) (lf 87970662170764) (lf 87970662170764)) (node (lf 1098979476094877844) (lf 1116976278525280280) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135254360342678) (lf 8855419057754612645974) (lf 135254360342678) (lf 135254360342678)) (node (lf 8389615675) (lf 8707745998485074772004) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416458905) (lf 13087244332) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029098) (lf 8855392004271011168284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 127555966140476) (lf 3440913) (lf 3440913))) (node (node (lf 10805813393) (lf 113260637421646) (lf 10805813393) (lf 10805813393)) (node (lf 14430101703) (lf 102262903357484) (lf 14430101703) (lf 14430101703)) (node (lf 16846266603) (lf 7748434228663000907788) (lf 16846266603) (lf 16846266603)) (node (lf 3522881) (lf 8707746009480191049784) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 7453376421863937851452) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 131954482577520) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 120410416439435) (lf 1117010363385823276) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630434348) (lf 7453367388276404027404) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 7895909108658213191704) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206032956583854226) (lf 9150666030031676768320) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641320661) (lf 7748542319452104507412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 7084306414808068325404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990912328639266970) (lf 891794096455729172) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 114852565098911132447113276) (lf 134151559610406) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 107214598537270) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 7084387486198430908456) (lf 105565801365660) (lf 105565801365660)) (node (lf 15906676933) (lf 81373255860236) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 14093533264) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3178841) (lf 1062957271447371844) (lf 1089541)) (node (lf 8486322024707362447522) (lf 7600761199080276983824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928551710733) (lf 9150539919346505515054) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194287) (lf 8707809035685718540300) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 10939293740) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308953267) (lf 954846689523761176) (lf 16308953267) (lf 16308953267)) (node (lf 64327672045637) (lf 117656066375756) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 108862657576996) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 819747502097350696) (lf 14295474325) (lf 14295474325)) (node (lf 11511308769138242289688) (lf 1116978477548273692) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 121510666338460) (lf 1062942977796333610) (lf 121510666338460) (lf 121510666338460)) (node (lf 2056439) (lf 9002839863767970807850) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 963877535526600768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197728441) (lf 9150512894450206359592) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577781927) (lf 7748371178268217606156) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 7305739413381651562546) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221798021) (lf 3260771) (lf 1062964968028782672) (lf 13221798021)) (node (lf 128105521160357) (lf 9150422809263519252496) (lf 128105521160357) (lf 128105521160357)) (node (lf 100949364644900102929465358) (lf 9150539923744552026166) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 8560054943508725055508) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 878307490117713936) (lf 11745222791) (lf 11745222791)) (node (lf 12685090965) (lf 7600923333064909127704) (lf 12685090965) (lf 12685090965)) (node (lf 1098999269653364884) (lf 9150566958536455831630) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 7453313358275015016484) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 113260637044780) (lf 14429905047) (lf 14429905047)) (node (lf 136902151184537) (lf 963856087936237596) (lf 136902151184537) (lf 136902151184537)) (node (lf 106994141370981130044981282) (lf 891810589130145842) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105537) (lf 111063023042616) (lf 2105537) (lf 2105537))) (node (node (lf 1269911) (lf 131954482479180) (lf 1269911) (lf 1269911)) (node (lf 11953868503918561476612) (lf 95662612267052) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16712016101) (lf 103363488743436) (lf 16712016101) (lf 16712016101)) (node (lf 3326265) (lf 7231970454783723536440) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1384581) (lf 3441009) (lf 1384581) (lf 1384581)) (node (lf 8633913991695749628042) (lf 9150539902853831098384) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 1080969471202000960) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 7453286327881157722132) (lf 16443662515) (lf 16443662515))) (node (node (lf 3422724115) (lf 878301993096364056) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8855364980474223640600) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167513) (lf 1080981566635507798) (lf 5839167513) (lf 5839167513)) (node (lf 16846250203) (lf 9003074047650059616292) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 107214061273134) (lf 3959660571) (lf 3959660571)) (node (lf 1548349) (lf 9150548916650155622428) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 945864779774967878) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 111063828348996) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 1080980469741125716) (lf 1319065) (lf 1319065)) (node (lf 14430036103) (lf 1080969471201902636) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 7305739392490930634764) (lf 16040943787) (lf 16040943787)) (node (lf 3227973) (lf 8560199078488010473528) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 945859281344397372) (lf 1335429)) (node (lf 10773348923200854310916) (lf 6715299469142098378768) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576127045770) (lf 1117024657037197356) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131957302051044) (lf 8707745985290935238668) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 24740152582155) (lf 3441021) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384971407) (lf 6715371531134182948888) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933445) (lf 963883575726948428) (lf 5704933445) (lf 5704933445)) (node (lf 16712114405) (lf 8707908119275567382548) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182981046451145187332) (lf 878307490923020316) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 35737953558569) (lf 8043537106642709839900) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 1044916484390510612) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8560136018197622521894) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 107214866579514) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516143) (lf 837761897989619752) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 666609716033650700) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 16375513168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3293529) (lf 8707908145663846449220) (lf 2483200005)) (node (lf 1384489) (lf 756683907336044560) (lf 1384489) (lf 1384489)) (node (lf 59929625501773) (lf 7600923349557583544374) (lf 59929625501773) (lf 59929625501773)) (node (lf 16040911023) (lf 9003056020057410568204) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771571798148) (lf 10939760707) (lf 85771571798148) (lf 85771571798148)) (node (lf 8929061901273685835922) (lf 83571205570584) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785989) (lf 131949717749836) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 120957285662756) (lf 2039929) (lf 2039929))) (node (node (lf 1677910023) (lf 963862690173468712) (lf 1677910023) (lf 1677910023)) (node (lf 16711622839) (lf 819740899189112860) (lf 16711622839) (lf 16711622839)) (node (lf 17248788641) (lf 12617244732) (lf 17248788641) (lf 17248788641)) (node (lf 2105473) (lf 101167015591986) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 1116999922857476160) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1153027620231151776) (lf 9150539916047970631720) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 66528037642343) (lf 91268860657676) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457327) (lf 7305793456577180106802) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1171591) (lf 3228009) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 954842291477512208) (lf 1400875) (lf 1400875)) (node (lf 113813011087502) (lf 864793388137316410) (lf 113813011087502) (lf 113813011087502)) (node (lf 140753663541484) (lf 103364025614356) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 44531361898509) (lf 954852740864573456) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443187349) (lf 8855301930079440338968) (lf 16443187349) (lf 16443187349)) (node (lf 5839151175) (lf 1117005965608026190) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315284664) (lf 8707691955289546227748) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910037) (lf 117660831105068) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 85770229088284) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 882806688410271800) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 129754720993336) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 954876381639639118) (lf 1318945) (lf 1318945)) (node (lf 15369674949) (lf 100060658843692) (lf 15369674949) (lf 15369674949)) (node (lf 16175145129) (lf 9395896332) (lf 16175145129) (lf 16175145129)) (node (lf 3506491) (lf 8117414170323392626744) (lf 3506491) (lf 3506491)))) (node (node (node (lf 756688309946728580) (lf 3539313) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 33538124898317) (lf 9150548910053085855760) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020455122562727954) (lf 7896134310629814681664) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 7231970434992514236436) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 107212584878104) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 8855392002071987912728) (lf 65424633258023) (lf 65424633258023)) (node (lf 189121772027928) (lf 129755190755423) (lf 189121772027928) (lf 189121772027928)) (node (lf 68727732084845) (lf 6936741474914936373286) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361547) (lf 1116999921649516590) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 864783491727196200) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3326229) (lf 127556503011396) (lf 3326229) (lf 3326229))) (node (node (lf 1335331) (lf 981902379597906006) (lf 1335331) (lf 1335331)) (node (lf 1630405) (lf 116553870311468) (lf 1630405) (lf 1630405)) (node (lf 9224444023324234301610) (lf 8117396131735627300876) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 8707809059874974351416) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1098981670956695612) (lf 1335431)) (node (lf 30239724216359) (lf 7895891089861657165840) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132727140427) (lf 864786791067549742) (lf 51132727140427) (lf 51132727140427)) (node (lf 16108069092) (lf 8707754992490189996044) (lf 16108069092) (lf 16108069092))) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 7895963151853741735960) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 113258019799116) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 6789167521225479897124) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537312403) (lf 927848736091652124) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136297) (lf 783712100156801052) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718556749) (lf 891802892548751396) (lf 68725718556749) (lf 68725718556749)) (node (lf 974959) (lf 107763548586026) (lf 974959) (lf 974959))) (node (node (lf 121506572230797) (lf 1116999922454822970) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564847) (lf 9150449844055423057960) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 6272631652368769122316) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 127558113624156) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1220741) (lf 3473755) (lf 8707854103567829532742) (lf 1220741)) (node (lf 57728185999397) (lf 864770297587662864) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132458639373) (lf 9150449851752004452406) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722695761) (lf 91269397528596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154239499) (lf 878287698908119056) (lf 3154239499) (lf 3154239499)) (node (lf 16443187379) (lf 7600878297068635340824) (lf 16443187379) (lf 16443187379)) (node (lf 117112149942421) (lf 8855392031758801862734) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131065) (lf 6789203550022498926628) (lf 8121131065) (lf 8121131065))) (node (node (lf 10268893331) (lf 92369916493864) (lf 10268893331) (lf 10268893331)) (node (lf 12953526441) (lf 9150422815860589019164) (lf 12953526441) (lf 12953526441)) (node (lf 17181671584) (lf 655423) (lf 17181671584) (lf 17181671584)) (node (lf 8658034801) (lf 11946033202) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 113262784528460) (lf 221199) (lf 221199)) (node (lf 614467) (lf 9150548923247225389096) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 6789167508031340363788) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 891810588123512882) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532267569981440010) (lf 79173159321616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434573) (lf 1116994970222952506) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986913395) (lf 9932767252) (lf 7986913395) (lf 7986913395))) (node (node (lf 1225023081257508878) (lf 1080953530431176720) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 16443023509) (lf 954846689524023320) (lf 16443023509) (lf 16443023509)) (node (lf 135804116164807) (lf 963886876812034132) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 846766895268331556) (lf 2056315) (lf 2056315))) (node (node (lf 10268893333) (lf 136350381572140) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648939) (lf 8855364982673246896156) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 1062952873400983612) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 111063291478076) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 981897979403911246) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 864793387331960876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7315742795) (lf 129751768203276) (lf 7315742795) (lf 7315742795)) (node (lf 3408193) (lf 7453367412465659838520) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033517067) (lf 3277173) (lf 5033517067) (lf 5033517067)) (node (lf 59927477723173) (lf 1116971880747565072) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361361107) (lf 7896161332227578953792) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867123) (lf 7453367392674450538516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 963877532842246168) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8855401009271242670104) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 909804096918732812) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 107763280150566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14698111123) (lf 878307492667850806) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311917) (lf 92367298592808) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852564549) (lf 990907373118521426) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 13288210502) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 117658683932758) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 136347495530540) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 7231970430594467725324) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293511) (lf 8707908139066776682552) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3293515) (lf 7748515319844572790844) (lf 155655)) (node (lf 1351717) (lf 119857707188314) (lf 1351717) (lf 1351717)) (node (lf 99740291233316286277107722) (lf 1080980466318344236) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 8560136003903971360780) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7084252369413516525592) (lf 1433647) (lf 1433647)) (node (lf 8929206034056162730178) (lf 8855401031261475225664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13724918087124272316500) (lf 8707745989688981749780) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1220629) (lf 756694358065217564) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1116976278794076184) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 12819005460) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 120957419880486) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 1080971125167358006) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187741) (lf 7822239234749645635624) (lf 106115557187741) (lf 106115557187741)) (node (lf 15638241477) (lf 1062977062656868447) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 120959835799626) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1335443) (lf 3277139) (lf 909834882237677636) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 702640709660016656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336231399437) (lf 7896161322331974303790) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 1044912086343876620) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720907) (lf 3506559) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 837753097467297816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852433477) (lf 981902372551442508) (lf 7852433477) (lf 7852433477)) (node (lf 16712130775) (lf 101166076067876) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108257235077) (lf 1116999920441557020) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524279021593) (lf 963856087935975452) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853205) (lf 882796792805621798) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 6789203553321033809962) (lf 2105591) (lf 2105591))) (node (node (lf 121506572181645) (lf 927847087293972544) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 1080956277062467624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638257831) (lf 7231862344203410636812) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 9002956974950468698186) (lf 13221601413)) (node (lf 12416524455) (lf 7822203192758487072784) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 8043708257722201391158) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 765693305882492948) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 13892722831) (lf 13892722831)) (node (lf 16443138213) (lf 7084387477402337886232) (lf 16443138213) (lf 16443138213)) (node (lf 134704470204565) (lf 9150548944137946316878) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 9002812838871671652388) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 107215269134380) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 864776898684125212) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 16376127604) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 103366441533496) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 119857706909772) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 9150666016837537234984) (lf 1728707) (lf 1728707)) (node (lf 16712016103) (lf 8707628891700623392780) (lf 16712016103) (lf 16712016103)) (node (lf 3211577) (lf 1044932977064804402) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384583) (lf 3285391) (lf 1384583) (lf 1384583)) (node (lf 1053944579064422562) (lf 927820696397660176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513254010252525584) (lf 954868679756578880) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 16577896691) (lf 134150351650836) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 756694357796782104) (lf 1204243) (lf 1204243)) (node (lf 1098981675118133396) (lf 83571205832728) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 135254360244374) (lf 9150566962934502342742) (lf 135254360244374) (lf 135254360244374)) (node (lf 8255135803) (lf 9002893903664964468772) (lf 8255135803) (lf 8255135803))) (node (node (lf 828750302635278484) (lf 878301994572759086) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9224227824150620029082) (lf 954848891231698972) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 1044942872669577284) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 129754989428796) (lf 3457297) (lf 3457297))) (node (node (lf 12953329821) (lf 963886879429279828) (lf 12953329821) (lf 12953329821)) (node (lf 15503843527) (lf 105558217064492) (lf 15503843527) (lf 15503843527)) (node (lf 15906726091) (lf 8560090967907697573900) (lf 15906726091) (lf 15906726091)) (node (lf 3547567) (lf 9002893914660080746552) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 891816085681651772) (lf 1106053)) (node (lf 10773348923201055662114) (lf 136352529088632) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 129207314768011) (lf 117656066375724) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824868412175078228012) (lf 882782498147827724) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 9150287705672744402968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 1080969472007602240) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 8707773011286746021908) (lf 16712114419) (lf 16712114419))) (node (node (lf 10182981046451145187346) (lf 837759151358033948) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651826838) (lf 756690504405811228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020867820241050) (lf 909808494965243924) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 114852675792886373586534460) (lf 9002812839971183280166) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85835946946058649289785356) (lf 864793393975787578) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 837761894768394280) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 6567707499954620760076) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 14764703824) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3211609) (lf 8707809066472044118084) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 7895909104260166680592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132727140421) (lf 954858786836348974) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943823) (lf 9002956940865608237068) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174300680324) (lf 102265520676922) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550824083) (lf 963853888912719896) (lf 12550824083) (lf 12550824083)) (node (lf 51132995510293) (lf 1080983764853276748) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 111061680865316) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822122132367603810436) (lf 837761900606865448) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953526455) (lf 85770228826140) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 12819251250) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 8707709972986590625834) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 869299194305118368) (lf 927833890537193512) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 7453313365971596410930) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1062970465587003472) (lf 1105927)) (node (lf 15637749925) (lf 864770298393133072) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929432590) (lf 8043744286519220420662) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 8707628896098669903892) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 89619861962768) (lf 13892706439) (lf 13892706439)) (node (lf 16443220153) (lf 7822284261949826400280) (lf 16443220153) (lf 16443220153)) (node (lf 1098995421161226388) (lf 981897976786665550) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185273) (lf 828752496758816804) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7896026202252887867526) (lf 113262784528428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9150449853405433495704) (lf 981870486714155036) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1892581) (lf 909824987639660594) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 12348686392) (lf 3162371) (lf 3162371))) (node (node (lf 1269903) (lf 136352529055820) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 954858784151683116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241449) (lf 107761535320076) (lf 15638241449) (lf 15638241449)) (node (lf 3359035) (lf 7453331383668640809016) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1253521) (lf 3457393) (lf 1253521) (lf 1253521)) (node (lf 33538124898341) (lf 954842294161932304) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 1116998268757835840) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 801722102901522452) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 837759151089598488) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 9150512885654113337368) (lf 31339772796951) (lf 31339772796951)) (node (lf 8120885273) (lf 1117010363654537302) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 93469628776486) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 954858789453594670) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026797) (lf 963856090486456348) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 990900776048754758) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 13153992772) (lf 3195157) (lf 3195157))) (node (node (lf 12953329809) (lf 1080980471888609364) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 1116998268757737516) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 7453313345080875483148) (lf 16846250187) (lf 16846250187)) (node (lf 3260741) (lf 8707773031077955321912) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 990895278289190972) (lf 1597573)) (node (lf 11342749829) (lf 7084234350616960499728) (lf 11342749829) (lf 11342749829)) (node (lf 1053962173196812426) (lf 131949717749804) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302051044) (lf 9002893890470824935436) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 855780147877691534) (lf 7084306412609045069848) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 981897974504865868) (lf 7852433491) (lf 7852433491)) (node (lf 16712114389) (lf 91270471270436) (lf 16712114389) (lf 16712114389))) (node (node (lf 86321931657363) (lf 89620667269148) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 8855193845887406506012) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605901) (lf 1062930883168428052) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007735) (lf 97867943788586) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 927843788759089210) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581247) (lf 864783492532666408) (lf 1581247) (lf 1581247)) (node (lf 9003074085041038983332) (lf 7748299120674179547148) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260709) (lf 127557442535506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3342681) (lf 9003056050843736145988) (lf 4630683653)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132727140365) (lf 7822284278442500816950) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040714415) (lf 90169885884436) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 734170311808974864) (lf 1171471) (lf 1171471)) (node (lf 12685090995) (lf 7822203197156533583896) (lf 12685090995) (lf 12685090995)) (node (lf 134705007206611) (lf 136347764326476) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147509) (lf 127554355527716) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691192343) (lf 981877088682983464) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719529) (lf 9150404801462079504412) (lf 106115288719529) (lf 106115288719529)) (node (lf 2097372) (lf 13154902084) (lf 2097372) (lf 2097372)) (node (lf 8658067577) (lf 103366038880306) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 105564056027200) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 954855488301465640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454243881) (lf 8560036924712169029644) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506479) (lf 882803388868755506) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1237127) (lf 3260777) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 963849490866470928) (lf 32438747504683) (lf 32438747504683)) (node (lf 130855776895118) (lf 9150449853951027707962) (lf 130855776895118) (lf 130855776895118)) (node (lf 140753663541480) (lf 107762072190996) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1224996691971784716) (lf 954870333050617872) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12684927125) (lf 9150449835259330035736) (lf 12684927125) (lf 12684927125)) (node (lf 7986667603) (lf 8043744303011894837332) (lf 7986667603) (lf 7986667603)) (node (lf 1121531563521933496) (lf 9002839860469435924516) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825410069) (lf 119857706909740) (lf 3825410069) (lf 3825410069)) (node (lf 94902964506261946789871642) (lf 7822347314543632957468) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1876131) (lf 1062950674377728056) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 134152767569976) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 954876383787122766) (lf 2214830105) (lf 2214830105)) (node (lf 15369543813) (lf 1080963973643681836) (lf 15369543813) (lf 15369543813)) (node (lf 16712016041) (lf 115458116829196) (lf 16712016041) (lf 16712016041)) (node (lf 3178813) (lf 8560136028093227171896) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 963849493416689680) (lf 59927477723179) (lf 59927477723179)) (node (lf 120410953392339) (lf 8043708263219759530048) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 7305757411287486660628) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013707411) (lf 927831143637172248) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9150539907251877609496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248285167640) (lf 738667311078342668) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727732084829) (lf 97867675353126) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12550643867) (lf 95668451377198) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 92364077367336) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (node (lf 3408153) (lf 129755526299716) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 1080981569252753494) (lf 303139) (lf 303139)) (node (lf 1908935) (lf 117653516156972) (lf 1908935) (lf 1908935)) (node (lf 1941613) (lf 8560117989505461846028) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 9002956965054864048184) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 9002956967253887303740) (lf 1597575)) (node (lf 56628003282983) (lf 8855121781696298680336) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162635) (lf 7822284274044454305838) (lf 59928820162635) (lf 59928820162635)) (node (lf 1957999) (lf 909804095912099852) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 8855193843688383250456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 963886874261880908) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 6936741473815424745508) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 954870333855924252) (lf 14295408787) (lf 14295408787)) (node (lf 66524279136281) (lf 864776894657429532) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 909817291058266148) (lf 51132995575837) (lf 51132995575837)) (node (lf 974943) (lf 11409162282) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 102265521143866) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 864783495753891880) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 90169349013516) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 129757136912476) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1351813) (lf 3490139) (lf 945866977925791818) (lf 1351813)) (node (lf 1333122668064743462) (lf 79169937834000) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 59928551661581) (lf 864791192335286326) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991999184976) (lf 8560036929110215540756) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301985295) (lf 756694357259911184) (lf 5301985295) (lf 5301985295)) (node (lf 12685041829) (lf 8043600154838469885976) (lf 12685041829) (lf 12685041829)) (node (lf 134704470319253) (lf 9150539936938691559502) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121032761) (lf 7305712384087305895972) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893319) (lf 95668450738220) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 837755300919853084) (lf 12953526425) (lf 12953526425)) (node (lf 2097312) (lf 778320) (lf 2097312) (lf 2097312)) (node (lf 8658034753) (lf 115460666966066) (lf 8658034753) (lf 8658034753))) (node (node (lf 778267) (lf 116559171977292) (lf 778267) (lf 778267)) (node (lf 680003) (lf 963862687556223016) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 6936741460621285212172) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 9002902918560800620594) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 7822347307946563190800) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523155985) (lf 8855392020763685584954) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679251) (lf 115458653700116) (lf 7852679251) (lf 7852679251))) (node (node (lf 1225023081257508876) (lf 1116999919636250640) (lf 1225023081257508876) (lf 1225023081257508876)) (node (lf 846777896962130068) (lf 963853888912982040) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 118211661586583) (lf 8855419056655101018196) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 8560136017098110894116) (lf 8389615731) (lf 8389615731))) (node (node (lf 12416393367) (lf 136352529055788) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 9150512887853136592924) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 891820484734795844) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 12617121852) (lf 3326221) (lf 3326221))) (node (node (lf 4362346521) (lf 1080977171206242382) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 102259682132012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742763) (lf 134149814779916) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 882806687403638840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3309941) (lf 9597722763) (lf 9597722763)) (node (lf 59926403915789) (lf 6198808653873847435288) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410819158163) (lf 8855392024062220468288) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727597867093) (lf 882786896194338836) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 9150548914451132366872) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 945832893937762316) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 108862791794726) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627467) (lf 107214598144054) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 7822203205952626606120) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 1044950569250971730) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 117660831416406) (lf 1351843) (lf 1351843)) (node (lf 50033081294923) (lf 8322121772) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 7305757406889440149516) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342663) (lf 9003074058645175894072) (lf 3342663) (lf 3342663)))))))
set_option maxRecDepth 524288 in
private def p28001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8aa184c39b06110c361cd830c870f0e641c342b5840a0ad2136c20304d90fc61e183f0882b0f1420a4417878a105a246c3c709190ec61cb83b087670e5c1d943af872e0eba8a5c33b229545c62c790dca243080c89050ab873642aa403c04b100d45be3168656a2db017486b488790ee1a1a3bcc8870ef10a6e11582310b560a6a8b5c297019a031403a422f8a9e01641175169806e0f428b3d10307a11e8e44387a2a2cb050c89d47c3910e1f0a8b1d091054945868ad8686a2bf1a1c8aec3d122b71fc443f515981da2e2a3d0c7b30f41455e0f383b4a2ab1dcc43f515380ba453c86b51518b1a0f628a7c0cd019200aa1e8c3b907a1453600b85550169452e1cd86a902820c328a4ce611ec6061c6ec5147892e12ac2538e8089170f1c2455145828644f28a1c1ff007e44b42a780b4a283076c1b88b8382da06423c1c7e70f0509861308364957318a4313856a952f0e6c0a08308910b221c4424a9595722e0c54b831915292e0e192831f17052ae6193831d06462ae289fc059007a01d2880c59522012e2e1dc80370222440c1e8448b8cee122a561cb8b15852f8e1e383c1099d2cf65f18b45167a0dbc596513d8d5e0fac273513ba05a44b489cc6af09cd3e6e7bc8e67093a3e6a62bc1ed02cd122e081848a97c7315c5f7837117c50d9e1cc8366a26f00fc02c8074987b1234243814709cd1eb63ec87ac971730f41908317171530f65ce831b18792b5e02683d895872b0c550831515ad44d607c848ca267005c00f8074a26300f4097912f803601d2896c05904610a960fe82a498af0dd41bd8c56a2570a046cf5129878e03e42454c5d98de2d4c1b88c5ca24f0f1c24551258b1e02d2891c0b9051d0da61cc8368a24317cc047826a853b0e7414e511f872e079c1d7511d9b72373413b8ddca23715cc2df51198c6a18c42b544f789aa13da1e6c3b90799445e0fd807904b544563a4853e8f4f09e43d343b78e9a0eda889c7390e1144460a184e48eb30ef42f087592219443e019910aa21b07ec03e825aa21715e41e947a7887e15e42ef83b903f601e4019825b0f4e0f4a3f8c8450fe144260778035093e427c883d09b02211dce4228772a20b0c9c34351038fe61dd63ec8774a203013405a502d8b5e40b287fc0c708ad43f61cb874d03e60eca87dc74d03e60ed287cc623072a02e4146486b9122224c43550f7818a039287ac6230c021912879c73b074943c60f783b4a1df0ee42188579079d43b68428790a1d7198425580ed02220a94874c7b90ed943963a690e4a1cf1b1c36787328f73222c3dc50e583e614fa773cee70afe15ec81c4ee79dca15dc77342f787260bda871c5890169438617e902ca1bf162486ec0450169436e0428412a1b31874015817303a542263ed87b3913e1eca3bec8930ef90866844880c816b07fc10c40b18162004405a50d7840208ba839c085082940b61009072a04f3e4c2128f829c1f435c8168e0f204d435e86b8427084a38a286bd043087e387a2f7c5ef082a104401186e90ad543561cb83b6a1a706f406d50d182de140a707c42d084a383a847c0d1211d433e0428416a19b1ba423e850ea197179c30b50c9808603d4015453b8a5614ea0dac1f3076d06ce0d981c5036942ee2a690bb0c1d431e25980ed02254316190831b1865084e2ba8212a187168c02983e2a18318b432a46db84fa085236bc6db0e4e1b5a85fc1f7042542f64308794a17721744458848a15b07dc01890aca17307dc1378214a16f177c13c860a8ee3078c0b347578fde1d5c3b88112a16b02ac0cc819f03a542ce1af81d2a1631fb4430c88310c142be07180aaa1531bfc34447a7a1521e9a856c27f042942ae359814d0619200640090a991161fa2853c80111161e42108c03303f609c42c08210a14b05840ae81d2a14719343258732a143127c0778112a13f15fc10a509d8d660534272509b8f2e426643387708f0f070c41d88930f0d425e36186c90e65425631586548cb307240e3829d0e620c3a308c62d053918361e290948a8718442a1860c8ca7194c3948658a12b17cc0478414a1271bbc1b2508b8a8e16f2002c0050006422a07ac0f501e6074a848c7b9111621da847c63708ad42361ce829aa117198415247fd908a1ff2844c89f10d11fd644588008ea31d443fa47f7800a000c3fb50878fea222c428480990e22022403c3c1100d421644587a6a1071eac401442988523dca3e6c14303a51d6e3ad87cc9e63177c2ee8f30904f1d5c41350818b3e0f82429c5bf0ea71d4c429507f8b7e152434047f786a6198415347bb8eae1eea3d5c7530fed1d6620287590f5541f6400888b10b9201e2c884c707b10a5e1ce82968eb31d644034e139c26369c2c38dae8f3b222c3ce507b8b4216fa709c5890b2a384a3b3c8710ecd18760a3814b0055186630e85510c3141e60a48145005541de09f813d00550ed61cb83b4a0eb19542c18656a0e701841184387870e079c1da50718f9e227c44743a7871e0e9a837c09b01ad41b66dc827f1e4541ae6cf8eb904f23a6a834c27f1bbd419e8338fef087e3f72833c42d084e3f92801c43f20054196395819b0342074a831c1f704214186395872502ee0d9a82fcf670c7a3d9282ecf430c7a3d0282dc05d00be074a82cc04707b13a4624a84a11d21415e14082771b71415613b827d1d35) (q (ReplayFast.packedGroup 6 0x48ce39c81d90c02026c885523182761a84887522f8e9a14f28bcd17901b948b639287290a22073c22b5223866e43543938729244548ae8dd8192a4531e043ea5227a3761c22912c143218d488e114829d03a20c3a3afc75f0fe548862df921f8ea61faa8f1c1e923c548760f49114a437011c8a85219a24601d290bc1f1222913663ec816f0dc6070c26c8500a42b0fa422a521381820392813d0271edd48461f48458a41f1544867520d874e482e0c992098f021f8a903d1cd07a148167c9827d1d6147b62ff91eca1b3072429f41358e9643c2099c0a921b1003609a8133054a1eec006520382e605d401552018286139a407c83b101d47fe4348644a3fb0f6c22751fb87fe47e6312844c8ce319c439951f78e960ed28fac625051947ce2df91f18ea61e4a052c033014947be3778368a3db02e4311910aa3d705b41b88192a3d30dfc39d83a6a3cf02e406d51e582da1b941ad51e38e9214f28f0c5e904cd477e39d91dd874e476e38591d990fa1f728ebc121022e00aa8eac25706b50d263a68348a3a71754868519d8e8246728e8c297053a18c413551cf837a46f28e6c79b0fe5472e05c825701b643e43d98760a3931b9c1ff8502a38f41e418751c58de2144a1a4c1eb069243528e1c141061946463109190a38302e48de51bf808602b28dec3a72332036a8ced19d231219128d2c5ff0e72148c0b786e307fe1c2c8d28502a3771e0c44d51b982e21b9c1ad477f8efe036a8dbc141061d46d61f3856aa367016486b50d3a1a6064a8d8c5a721ad46be8cc83a6a1eb1da43c090f4a35b07a429f50f5a1ea035a8d5c621089946a60b7851b234f1b8c28151a58fb222628bec6e5114a188c12b88690f661f3c8be828ca3470f9422a51a1821606428cfc73109cd19261ad82552119190e32487130c8546760ed919b8e820e9a8ccc7690fc5465e062908ca32b03148bb51938282059a8c8c0bb0899191e4378646a31f00ec8c6c0850165462e2188dcea3131f9443a518783da14fa8c2c4a71e91460e19083a0a30307c429f517f83d214f28bec1bd06b545ee3108646a2f320343b051778c5a4232147c625051d3e6e8a38f9aa2cb03743b586468eff1d9c3bf5153904e1fba443c821110d44ee371850090d721ac385489d90fa2272895c397076d1eb63d6878c8f4f3d5478c8f490f4e372a0f3c1e721a9448e02a805703a5443e0e1884ea217036c322876b8ed621d2884c62b08b143d60de8192a1e7006403a50eb8afa457a868c62b0c9d431e1f284e6908f1b8c42350b98176037285aceab0afa3aea84fc09b1bb9420638485770e1541fe02190b4987b0f1c61e506f8ae241fa14dc201053508be100822e958708048b24a9583fa43aa454c20122a5229e100913a914b1ce487a48a383b241ba130c39d04c1227e21f910e8eb301f43ac43d9878a0f62449c27d225522461ca9122911b2a54561488b871e43ca441c1f7221121c61dc910a908f14bc8684659839619620dac749036921161dd9080907f00d484f47e78afe42e2109c1f7042517be1e285ee881300dc863420d83ee08321d4c38f07510a361ca828c84b707ec12d425d83f609721f1c3bd08110f761dd83dc85f30eec1f1422587260be20fcc1f90449088e0fc8222844f07e4113428f872a0a3a202c3bd08090bee1c982fa841f07dc107421583ee0852153c1fd054d0e961c783a487470e3c1d143a1871e0e821e7c3b9079d0f2e1dc83ca87a70ee41e94473877e11ca1efc3bb07bd0f861dd83e088e30efc23845038a5e140a226c53308991e263f387888fcb1f9c3f2476b8fce1daa0e1c84703851e0642387809017211c4054813908e204a3ecc847107d1da642387688f371f643cd475f8fb21d7a3dfc7d90f7d20d64228834903b211440e475d908a1d72414c845105121be438886e902321c440847b590e21ed23d2c8710f4921f644988909077224c41d47d191261f423d7c8930f5d212e44f884a8eab227c3aa4839913e20e2406c89f10191f3e44f87ce8f83227c3e0486790ce21f2421c867108520ce43388328f93219c3e4481991062062402c883100920be446882e902f223440b47c7911a1f1a3c7c88b0f1d1d3e445874e9043222c4104723914a1c8a450c8a90e4522764508722909f229c391484d91461c8a425c89d0e451536426854c9093212c2a6478f909215323c6c84f0a99070e3c681c28f171e2c0e147898f1e070a3c2c78903851d563c281c2801b1d54006474f8e9e003236dc1f70aee1b6a8bac04b098645ca1abc39106ad0d661c8835886b70e441ad45018a5e1402227c533089d100e1de8402880f0ef42034401877a100223ac3bf08e93a462548e90a2a30f048a85143848a450a89bc245226d0ede0f983b6a25b080489650598782416256bc3c115ad44d61e39134a1c316bc870510d8bc2443287bc1ef21ed436e1e290daa19f0f1486750ad8af642b229dc1e90a7541ce1e29072a1870eec8614611873a1842849c39921250a661ce8298853f0e7414f426584060992134c20304d1099e1018266a2e70f041ec4419878a1062209c3c5082510461e2841086170e6c185430f87360c3a188c39b0621121e1e3848686d70e641b5436587320d921b1c39906c508c61008230845b08041164233840208ca135c20304d5123e1e3848e89130f1c244422b8402) (ReplayFast.packedGroup 6 0x127c343515f8d7215042a4915ea70700d408852078072481a8afc03922bd4e06123912ca6ff15842a9861aa6fb020c134537b90a216ea9bcc49719b54dde3a890c2a62303c43329310a6eb129c1e845f98bf216ea9b9c6fd0d012b5e2ca8ad6a6e311241f0536b8d721e3e9b587ea8b6f16dc3c7536f8bd209aa3afc75f079d45460259150a6db08f410944ff89fe4c5a9b5c7530b751d5e3ab83cc87c3014c2d183e0a6d320148545367884a0f2a9b2d0990fde0f329b1c58d22e9106604785f308314d868ec8706a3eb02fc8fa535f905e1faa925c0bf0c4a492a9aec1a701614d6e3a0862103c21184323c64707514d663a083a28c8f191c3f05357a3b21c22906c5e70821473e2918463013a076439c837f239e48329aac6f103060da29a9c37f06f22b1a002c57d10ee21fc3dc87f1000a0f428eec73b0dc64772331c6630dca0a9a9a8c1eb069a43529a7c20103fe094a9a6c7430db143a60768661022243a415345bda43e16f2960c6bf047616fa95ec571258120a63b988292579088e0298222a69718e4309534984fe20fa051c07b0bba028a9a3c35d22411db6410876ca68b20a43de527fa4fe1b429a1c27b04294d0688a8618a67f1ae4279533d8bd2186a99dc5e708294ce634093378bfe16ea99ac2690ab2435a999c5f3082d418e2b792ff23e2418a998c79b21594cb60bc8512a15301ec2ee932ca14342a40c3887f0ee6428288bc5df04f2445a997c59f0b7d4cb62168404a20f441c85652698d6649a2995c05b07e14ca601a835301da096c3d490850f761e44153854504294c9e01080b2a64b454c1e953238a0a44d2940c03925014c868f487550fb54c7e0ed920ca63b0f4c3f9931b8f36085298bc0f1262d4c662c0803904294b1e2c08039258d4c5e3328474a62b002415353138bce186a444c7e511114c4615387bf0f194c3e39f83a8a61b0dfc5f2530b887621c2972c2a525ca1ef295ed2bd02214b0e24c92c2a613004c01080aca153127c32f90a8a60f17fc88553058d761a1a903d20704254c0e15e8252a60309fc83150bd8f36083a305d0bd0c154bfe2cf863d0b79420e8418404a5fb19ac89352e3a5c642fa973c03925cd1eb62f087ad22194b3618f832517a50e661cc839b073a099c9668264a5f718e430c52f98b161a642b08612a5ef153c2ac8616a5eb03dc15a52f3862a3132978c66b25df162c34c52ed868e1b62975c4b322b14ba633580f9097e449a973d207217d4b963f883d0a5c71e643f883cea5c317cc047826ca3e715d411e91f2a5bf2b9496ecc43062e0c7c63752d58ae24b5296dc8270ff54b662ba91f3a3e6084a96bc019015d285650a8319142d4aae07692aaa5ab198496052d38e564b460e5853ea59f174436852cd8ab2006411947958bce433a3aec0190159028e3c887990f2a1fd43ae8861080a028c230860aa59748240c852c98b0e45d2963d20704290f762cf83dca58b141486752c382ae0442960c6b909561a1a95fc591257d2f761bc8bdca57f130482c52bd89de11ca95dc1030cee0ad261dcc8d063e30ea95cc6ff18314ade1cc839d25594ad65f7831717b147861cc839d23c14ace8aa8110a20b198407692b3054a1ef43dc877310ee441408852b386360c74958c11122aa1a1a957c3530bbe445a956c08304c94aae088909b04254aa601a8111213642fa953c66501e211ca952c2150d0e4a8e4338796a543164494fc04122e54a763308686a53719ac89a529987360e7494bc05904554a561c886e510954a4e3e087daa37b07848de5291a39a418a33ac20304020a62338c6750ce14a3e372870a841b00d4106528d813a07640c9528b8e4e139a944c7290a7d4a1e29f81c908ad47e605f91f8a50b1c9c93fc7310ca149e60f583aea4bf1d1436a40c38182030c015522f8a5645fe3a2917ea333228c0b5d1990751025e04b816b03250d660b686e506b147960f9922e82771a8409d822486970d2c93f50f78702095c8f243b783de0e5c06290f7076e423414b8729076a43541c5833d24bd49d61c590fa876f07bc06290f7010649e4038839721f60edc1c58385065e49d2941c26b070a43ea931d26315694a062c083d0a4ff1d1c86a527d9d7208f47d1527ba0f200ac155830ca4f30a7439483b5070a474293bc61d09cd49d613585590462003c05950c98106080c8645273810602ca938c31f026e49be34f8224a4db376c13f8eb6a4d7372c13f8ea69ffb49ac7fe86bd20a549ae35c86bf1ffd45ee2dc917aa4d3053427450699d7641a47d3526782e606b207ec10101fa074a932c6030bfe3062931c60315cd49868e181410582059a92fc32f0536003c00c80b2a4bb05dc1c481aca4b707a42958538a4b31cec371851723b9495e1cc817703a54956294853ca423033c3159210a4a71c9437586ef20ea15aa928c63701a21162927cea91b9a09c478d5235827648d28dcc36f04ae46e23e8c7d10fb9488691083cea49b17a4134524ba1120a32924c5d50ca543e60f090f90e821ecc3ed83a8a48f026c6cf51ff83b21ce404e91eca1a7212c8ff412783b21da43c090d28237046c093802aa48b00ec055524388ee139291bc637246d49062f8826aa47f1b8c385523d816218646ee5229a452064291dc14d09cd48e68a7829c8a1b0f1c1e2850ca46f034414e41b182ee06c291ac6a105ed))) (q (q (ReplayFast.packedGroup 6 0x528e758827f1ba947d631e9396a0ab41548fa54a19d6e3c841398fa2a93f107c2188f6ca93b3c741398eaaa0ab4154791826f1d71526e78d82791ecd415e13a90571e45526603e9328a92f1ca48c051f59e363d9c1398ea8a33f467c5544f2f83fe085c0154c35863e30d2552d19f154a2aca547cdf908423fba541ca83151d1f4e3e987b523e93b867048f2f04e23b82a4ac37106f62f7a541c3251505524e00a8023016551c6a289470a923160c30b548f8e820ea2948c5812521523618c8325157551ce6ed86bb1bbd5146a39832528a1522e3a08644a91300c496c548790de1902a42c7410c81520e3a086412312466aa40c6e502da1c2aa0dc6e302de146c280470ba8361c2a547cb37062e2a3aa38d471120151fe15690aaa8fb027422f8e0280a7014c0fc547b825a06ca8d0c5212341514e2ff928e9497071c29e4a49a8a631c2514c1df03ae28a2510d20928d128565108a15064a0c7c5244a2194a2288418b8a4aa8531cc4a1493a4a8f3005401180aca8ef071c1875475897a19e2541ca8706322a0aa39d451063223b2a38c9b5062e2622a37c58b0c2551b60f880c701c951ae1868247062151a639f83a48b5303e409743f18b520fc2a33c4271d0d3146063845495832b0418c8ad49877314461d5277a44649da240c72f0e62159c33c8481005551962f5841480ff020403f81d2a8c717b413454618116074aa2fc569091951761e383c10991516e010812ea887071ca215459a1ee41c4947545782620c428e8c16f0385099e2f68266819b006406691d0a8ab13c4633504388ba0ffc82154538a3631aaa28c8f1063e25f2a27d32b07f551361a0912aa89747ec40987e2a8930cfc895542b866650aaa23c1c7222951160e384e4831f06440c78437085647e20a4c30d0616052486b544383a20392a0ec52128394c460fe9310a8830f94270543f82ee0e241548366a87b0804102830aa8771484914c35906f205b4914542987ca50a29d2c633274950e660a8c07286f13ac605543585620d9aa19c4f1182950c6595837f182d4f2e80993cb20113a4e74984951d0d4b3600b802501652f6e18b8bda869707cc1a552b5a4160e92911c3c7078613828cfd2cd2569196610283c70cee15aa19bc1c7233d08a619b922304521962a17c5d70db123ae47488eb0ad5257e4ae895f0ad550b619991c2a8570ab48e146e78dce05c4280542988f21382a13c1ed222950960bc81aea84719fc384540989ce50242705421810e09a2407c80f23f5507e371816f283b1c24a0dd1bb032150662c586d0a82f042c0ca41b5867a06d2a0ac35d04cd504e3b487d4a82307cc88a540f855242aaa06c14d06211e7e114825284471e7c111540b838a143a628c325062e3142a04c1470919501e0e68310a75f04dc9d754058b3e4b629fdc03907a542f607a814e81ff03fc0e95067a0ce37e46f584251bdd21c6253842510e130069fd8c0090b742f442d540390a21e741115401829a0c3a9ffc33d22554ff601c90bea52300e494853fb88be2fea111c5a304454fe60e3853ea7ef076c1bf888a907720ec3ee5291a52247a29fac16f245648fa853c4ed1815065e8538406832b06540db8196a2af0e2c8ab53f386ba0b925c4cb9b06322e229f8c32715a9017e02f8230a7df149c8f253ed810a02ba9f5ca9f178e13bc5dd53e99942180465253e780c2435a9f0c05f27c14f6e30086031755032606493daa5271cfc0ef9292a7cb1ca439886d8a21f1a7c09b910ea7c7016402b83108ebb003c3ae479f8f3e1ff486153e1860608c29efc4ef21854a4e938929307492a9618c8aa4a7bb1d4417c52e58cc203b497253db81060a5a9ecc4ef18154f5e0f790d4a7ab16e452253d38e521cc43684be5965e0dc45f253d196fa17fc5bb53cf97da2fc42ff8be6a79b38042128dfca797109c70453c9810602ba9e3cbff17be0dcc5f353c5807602ba9e1c1e503594f065bc8ba70c0a2f229dfc7b9054d4ef62de83cea7772e7c1c08b0ca76f03b49ca53a796fa2c241bf8b7482e705cc0825311877e4c42910c5732441441e01891068147107c051519983c246623d6c3bd0f59494e3979252a60b15c4982538f80624e3a9b9c57726e5481e2b99206a14315dc85052ab806a4aaa9b3d26d1f4549861999260a3ff118c8ff517d86ee45f28e0c1e123814d262bc9366a63b160498e530180624c0297fc035217d07de0fb9348a55f15bc97f525584ee4aba8fdc0bf23f547260b891c8a30707748c151e98b024eda1acc37906b1227e0f492548ddf076c8f442618dde09821dcc3b9113d06d61cb81b4907f07dc41f529b807e4e9a25fc4bf25354ee619e838ca76f00e41e753b5838a073c07253b38afa0f429d8c505082d48ee359923aa75f1a7c17b53ad8a52478a9d5c08300fe42329d4c1e90a714e9e12790e291fb031c0e948fb91f623f42b54a1183b607840ef8a10a74b18bc2b553a38c021ce4322444f81761184310844ea74319b434c531d80724c729cfc08304d54d463a39350a73b07c4072539b8d2e1b5a324c169039e19229ccc34702cd47ae0ed91eaa72f107c2248c98a72b19841525393904211ca9c8c4d5254d446e90f911a86730ce40b3538f84fe418a8b1c0ed0cc2458c96a538d848a44029c5c7fd0f314e262ba84a9240d4e1e122803f01694b0e07792c2a70b) (ReplayFast.packedGroup 6 0x1b6c3f7884310ce1dd43ce856d0e4214bc0df81bb0382084406b87650ec21d8c3d187c30f661df4201828d0fda18049718d09096645742928689032615243308113021e4ebc0038327044e08fa3f6d1e90fe61e6c41f8d08880709cc98c421183ee342204ac4670ada1c84299852f0376070438a87ed0072360c680951f23d241c43f487f30fea1dd43cd87511a56160c6c08d510422345c41f864110e61da406b88a3012a09c413d8409080634b46ae8d53268e35ea108ccf50aae1554299852f007a03e40158077080635ec042808d011e02246818d2d214a084411a80749aa314cc298804f00b60f7c6b94d2b8fda47a43f487510fe61e6c3ba87f50a6614c46958d151aa2013c02d83df1ae1354601e91e90fde20cc29884a709ea054403a823525c534ae39085330a5e06ec0e08715107e1904439876901ae228c138809504f6102469584031ab635441ae91211af134062178d009b07126c6c14467894e119a680c43308363402233c0d30ada119c219842f0862106ca998d011b070f448a984709a031544a9a85831a02360c6bc92c51afd54d66c28d031af64b146c044718a5e14c432f8470aa6700e43f6cd430b06162469244678a66119c3f683caa15f00ec8678451010a142485781d2aa63352c8708d26aa5f0214015552d8dfa1492a95c821105954a641987fa974b14cc2988ba107ca2e92200c5330a5e177420043dd8a6614c41ee5527847a4bfaa92c0f90055548e299852f0a62325c653853907ca071c27155218e9214da9a5c5331046205c9a58464aa3f14cc8f487ed08cd41c62999070aa3b1774203533d8dfe15dc304519584360a7283ac749232a430483a933ca667023c999551b83da14e2a8cc72908b1545e0e48458aa2b005401180aea483416c11950eda1da08521b0c36124814a962bf92a4aa27544c291851716d1544e6538cad0a362d32337c6730cde1cca838d1e90fda11921add07106b511ae23587ed90321fb29cac6690cce1cca9a2c1d90702026c0c940f18cc203c49ca934508e554460f0950f86fa0e9a095c11d0256453aa86c1e106de0e9a147c0bf051d1896312821d11211a960c8877d0fba0e82351c6a50d4615aa0f3c7470682079aa85c62108c2191219dc14103da1aa48a5833b02ce0b2492f550983c202ec3a0862108c24592a83c33b236d541635386d0aa071a9ca80c3e5218e53fe0e88458a69b17449a654fd83c205ac06e54fb8c5653e63a48656a9ef1a9c27354f5818a4e72a79c7450a6d536e7d084a11ef15316a6294db047a08ec74b41758e8a14f2090c121022e0e748a781d302ea475aa78c6750056453c02c829ca9df0784a4554ed83c20e9aa75c16b01b553a601a90bf29cf426c08651af83c246bc06b44af895e3dcc7d084b31cc153167a994c51d4d53960ec838101364fd2328c72f0e4a1942a71d05f1ebd538639787250ca9537e0f681158e8a14fa087c1150006043a31fc3ff0c421ce42ff85170dc618fc43987d91026140c5cfc1bd08992c2e1b98b0a831306240c68e54971b2c345cf837917190a4e14994d4a14300bc85054bb8b0252eaa57c1a7295d52962fb94a49453077451453af863e4eba980c57b260153763a29180a8571ab4a1554018d6650029f3c5af27cd136629784d8905303bc41451ed88c647b2006c13700195336a6694df29ba31baa6fc3150646310aa6ec31d1865536e78482371d6d531611c8ef895ef0c841918af6a96310e420f8dee9c1f3d547a48dcb1d4e15e4a5891cd215938367078dbf9b7e10c421c841f1c1941b6a6294db20da31baa6dc323064e2b2a6f5d4db29ba10c421c8deaa9bb37c421f8fdea9b73fcc7f284331bf152c61e791e90066368a7eec41f1fb947d63298f551e9e3d4c7a591f51e99525635e86bf1f4941b61908ae4a0d700fc8924ee19b3a3b82815d06b299241b41388ddc9e6708e47854eeba962129c2548e669d3f39947d18f4322c63e9a6d2c23f0f461f7a5c7cb8f161d316e6368c5b06e22d425c7cb8f06e22e5a6cecd9d1b4938ce2f584109c4b2f9ca4a8b209c2b3bac7998e329b7f36fc2108433205536fe70a841b1c493676140827704fa36726d2ce9f1b4a09cc6df4e9f84fe3a7aa6cc15f03a5535e75892c71edd3bfe77f82391d59535602c90d6a9a7073428752e38b0200e4971515d8afa00dc259915d0d1553466ed82391b692e1e5c38f64895f12bc73384ad1cad12be25884af1ef1533e7588f9104723c0a5c3cea904723bea2d5c319170d08b62d5822ca3134624a474edb896a2b5a5c2cedb291d2dd654c8b97062e2e125b9cb7516f60c645b954cd97522e5c18c8b8495272dd4549832516f5532e4468f54a99341ac139906c9d3f09e41408e9ea98f03b48835189a3125212a45d19b1db74624a454ed99db2109c76d54c595322ea41928b9697a70c8c18e8bd2a9874c648e691e8a9830ba417e82e6a97f15fc7d354bd8aea414aa5dc5790ae63baaa5cc5750af6160481a549984de526286bc5ab21ad52de7d384b31cc952d611c92d8a16b42d42bf85811ef152ce32f90eaa9633de42558e56a95f010c25c85a8a64f004c99354ad8cbe1a22202c801080952ae7c982731e3d52a620d8eae97132e245e34abd86322af2799c2711e6541468289039092e40ba828c495094e4142a53c037096643aaa52c5791dcd)) (q (ReplayFast.packedGroup 6 0x7c40f684e729ee1c9c398853708b214546678c9718ee33345758b5b14c60dfc1928a2125191726299852f0b92071c0e481ed09ce53dc3988459197633342788aea8b93045429f87270e52139ca7f8210890f156c40c853f0e4e172424383eb2811172640c853f0e52045488a85390ab24394299852f096a184c40d913d07d645140e8814d07f6116462385c9192e31dc6678aeb19960c5c1a785ff1aad206e2ad85590a6614bc2988cc3091e0f9c010841708a52066299852f0a62071c0e4913d19860f9c3198458842314cc29782111975205e2538d669007074427440a3814642b23f6c183238911a6299853108d11e56534846319b11bb66558cad0cfe327a108c5330a5e0842374c41f1ad1151e217849b0866106c2598d7719fa343ca578d74899b1ba4376856a88fb031c22c44699972331c33f8cc8883b29dc33f8a7488030054013812e87bf0044a2d43dd993a19fc64d4211999a19fc66740f39a920f741ef863d0ae202540798401083a08442348cff1abe35ac232c4b500820f62108c63d0a6610d4232881b1086128c10844698ae233fc6b7441d81e635241ee83df099a11f4234841c88fb128c41840f39a920f741ef863d0a6614c407984cd08fa107421a86b90946119440c84f2899b14c46b186b9092e3264279447d81e611a604a8d4908d211c6255849722ea3442234cd490d720f7431e8571103e20cc417885710f216ec2a48686883b35f424b880281e735241ee83df0c7a15c429986b908021074232881b102e2074419885f10b216ec2e185470b4208d430386ff07ea207c25584a3092235846b28d0b1a4e3564079850501f240b4166947f091110761ee863d0802352435c83df0ae210d421c841d1ac2359467c8505258a158407984f5106620bc685885710f212ac23485bb25aa346c2a48d4b260a0ae46aa441d87ba10e431e8d490ae234141ee8435012a011c8b984b51a810f7e2b887ec87bb02541ef8d4508fa4a7c6a4849107ba12d41fa883087bb3524248809507ea133402083c10a6614bc35c881f105a20bc3a8847110f20f7425e8cfb1a1a4b546a68205020619dc67a850b08ee1e5464b841d1ad533d69d2845308b20214067802a8a1714cc29894f3198d11f61ef8d45078202546a4804122e60fd4248850b08fa133425a88319a3211c63a8882107ba11c46b644cd906235ba23ec0950a6614bc2988515086e133423e89c7192e329ca1495170a7111f6299853108fa11dc4e18c950a724e94a8b450b812a01048b9849107ea35248ba84bd100610dca91850b269611c46b6883187ba54a440f4819903220c2285c5e50bce142a401c8031af93266a958470906f0dfc8ef45258956344a27cc5e70ad5119e299852f07ca11dc64b43df9a9215c469c83df1a7214946a48d0308ce126c2388823105e13e2233c57108ce34046bd44678ae233d41fe8d810ae23614a9a85050ac213d468b803708cd200e2388823105e207a292cd49012a149420d9313094e15c44018467007200dc68f82c51a1d200e2b88d4f0cc21ae440f8687105e21e2292cd490ae21492234c571095600d440f882d106e20bc3a8879b10f20f74a9390bf25aa357c6aa8235047254c2200c533083e100423288171005025604a85870b1a194c23448158e865412234c4691a921ae404a8d090c7a161c2998531102a32a464c8cb327a6540a40acd490aa2025423488151a1210d420f8d3b1a82433c294918e9a1316346a24cf79066215a27cc6b90a62207c27c84a3092e12ac0a88d851b0252bc68b481f8a624cfa40ac58d0b2a14cc40f8d2519ee18f421c8465102a1d441ee83f51a39207e2c6856d103e342268cc531105a4cfa684cd030c7a34161fa8cfb19ff167c1ee86b90ea24dea40fc58d1a8a14cc31e843908ca4cc440f4cf38a524ea2234c0950b0e350a079c5310d7213cc24884ab092e342c9918d62812b34e46a4856d012a03cc2348cf319eb10bc2924cf38ada36143f6c4310a4911a62b6858f0fda10bc691803908cf14c425386b908d20f42079c0951a9215b407983df88661492079c3df012a35242ab85550aa215b42338cff0936360c238802d006e208c41387ab0fde0f741e58431083633cc2c78d171ae633d46bd81a71aa203ca679c5570aaa15446798d051a3a347c02d81a701e70214839802b01e642ba67fcd49012a0f7c23385510ada33fc2c78d21258a347c680c41b0a4933fe6a480950a2a15443f68431083654d23f6c56d0a4b14c425386b9079611a69af84f288cf15b42998cf70b1e340c218863d08ca205c3f5846687bf02542d98d49040e165c3f68525083615b401c8d830aa2186431c846919fe02c40d383df007212cc6804cff8ada00e46c185530aa233fc67e93b10a0a008424684911a030f448af936a88d318e42b680390a66034c23488170fd64dd23f6c4330a4b4bec83843df9a1e4b146884227834e46fa04acd49012a350a0e0c05b07f5025604a84310aa615b42998531044e013c02d84a707961fa43f787510fea208442183df080211c41088d6d1ad635bc20181c089eb12e489a4227812a10c42b682270fd2119e25383ca844f025421884670ada070401e822702a2129c1e587ef106614c427a440389724c8a113c5cf00e907062c481c11a310846297952c83830254218951f20e200e48f487f30f36) (ReplayFast.packedGroup 6 0x359a1f7c58b1a890f7604a858b0b22084640d8d7b083635a2079d3f90e62431a04acd49012a084420e80f30a7e07241ee83ef1086468a1f7c3dd01e614fc0e581c9038e084429b85272302107404a848308e227044df83ee8907235c46a83ef87de149439893a509061392292c4cd0e66115c355840b0ad511c61ee80f30a7e072410885370a4e14548d6841d21ca118c2a386a508e2149467146a58a4a31fa2a3cb650a4b0f948844471837e1c5420743dd842203cc29b85270a2a46b48c090e50a6606fc38a83dd18e633045ab8a5f1926103e1bf809d263d0f76079853f03da071c29b8515235a460420e90e51a9214cc207923b29ee1bb41ee847109bb33542788af088e314cc0df81bb0e2a19fc63c8b5f15de31241bf83170d49103e2388d49012a08440798537081e14fc0e581c7038a107429983c30e42149489e8795099a144c24184dd0a8d1e564f1867f13c91496079853f0396084429b841d0d4e119c40a850707e6428c29247218a7e072c29b853307ba26ec35384670a0e120c2a3cab90e6511c6079853f038e460420e8d490a6611c435394f707ee1b42292cd49012a08440798537081e14fc0f6854688e31bb41ee846310bd103e2828471103d03ce20e821101e602546a485330e4e1c943a492230a4a1ba4390951b275214e40e281c703e21444287913d09ce0fb43ca881f081e0fcc20088368f2b32f452f846319251c86108841d0e4e1ba4292874921ca03cc3908533037614a440b8c73198232f45ab8c930bfe1e5240bc5250e921d146a4853307ba217c40b85ff0c06300a40bc5331a921d1429283dd0e92217c23186ed21ca03cc40b8c7b19aa270c0388bae93871c840dd83232311205e2998d490e8a149410883dd0e92217c29490e501e6205a42fccd30cfe334240dc41f0862358240bc7210a6606ec33f85ff18f22d7c3cac37f29051bb6533867f14c91ba62939243038e14e2292c41d08d31ca4393950087df156c2af83ef1035107610880951a9214cc298841d08d21ca43a28749198e33bc6758cab08c617fc53a81f121fe14e428290cb0a4e4de46c04469a1ca08446a4871b0a6606fc0dd87150a6214dc8c091ad0a7e145429381ed0a4a32e42348c75199229845ac8c9515d2118c1bf810b198a1c2c2e885f724fd149610885370a4e460420e85310a4a336c5348c9f08c6336431585d10cad149629f81ed0392084429b91ad21ca03cc04a8d490dda149440f84570c5e18ac30987950a8f151c3748d608f2b06fc0dd853118d22d3456f837f0dde48248d04525a2ea149441b83f308a91bb629f81c90422460420e80f3012a35242988cef14ee32b42318ced0c56174422b8525102d107610880951a9214cc29886ed0f2a19fc20e853f039233244218456883b35243ca867f0dda084404a85330a621d246648cad083a43fc421c525103d1e5610885330a621e5465c85270a6e14e43a481f1198a29842318c948f2b1bb410880950a621e54293945d0a6e4ea429c922d0e9207140e481f10816432c86684591086270c8da48438a62210c23189f72369210e2988a7714e628bc2ff85231b091e5637680f3012a14c464f87950e92336466e84630bfe29a406390ff08b2432c1fb8d868f2b14c48728c7d037e06ec38a8537230246b429f851514d22d8c0f68cdd013a2bcc1bf832525691bb635a82111a9214c439485372302149c37684690c561e5420ec6b50cfe10742318cec906f12ac68a483389221212418c72908a5149624891730096128c29285050956125c6884485809645ca0bec17d0055103e24284830a0a15ac207802b0096128c292481f894e128c24b8d650a0a358a40dd3a508a6116420581d1227215aa228c1cf08a2144a243c4e309c207443988458842314bc298821119d2206c6738745090d206e298852f042233a46a4867f1033335c2e4c5310a5e33a424390e5190a496ca8985c888cf04543539444842343942338d490e3614cc29781bb0e2a2064272911109c2071c29c81150a7e14543a482110a56206c63b8b5b15d633346678ccb192e0c941bf85ff103b476c1d2481b9032119ca20421187ca084240cc4670e4e14fc0e384e303da14dc28a91ad23021a9c87283e50a6614bc0df81bb0e2a31dc5ad8a63192e2bac6668ccf064a0dfc352d28d24120e92233c52f0a62119c67490e50a6214bc2338c8501e6352439081bb090e1d143a48ce719ca19fc66b925b16d20dfc35286fd29051a9629884670a5e3524243874519ce19fc66b90e5190a1726298852f24b62da41bf874919ca1c6c0dd8ca70bfe477a243d0e50a6214bc6428537230246b428a8a7116d20dfc243877d0fba1bba243c52f0a6206fc9468ca688cf025424390e51a9214cc29781bf037617241f284dd18ee119c65d8211199e04543a294df24be07a429b8aeb06262d6c28a810b06fe1a92233cd49012a121c2e483e50a6614bc66785331a92025424385c907ca14bc64b85331a92025424385c907ca14bc92d8b5b21ca31dc1bf846703e2298c0df8715013a148c98f44678a660f94297925b16b6439463b871b037614e488a85151996333c23385ff106d172687285330a5e172492d88190a72445408a853f096a1c9c39483fb09ce17640e8807108b231dc5ad8a631996333c8e78c969033496c87285330a5e06fc0dd81c70392)))) (q (q (q (ReplayFast.packedGroup 6 0x33cc079853307e6107428283dd1691107604a83f301e614cc679858b085e2d221f9ccf301e60254299853107e6156c20e81c703da115c89e8b5888af44f4207d0e501e6025433d871b0a6606fc0dd87150a6231d46648ae906fe1e5465c85270a6e142c3a4832508ae33121f9ccf321ca03cc04a871b0a6606fc0dd87150a620fcc334866b099a31d45ac850f0a4e103a266c0950cce1ba4266450f999232e433d85210f2a0dfc57494df198e50ac24e83191889133604a86670cd619a42b090e501e619ec38d8533037e06ec38a846709ca44440e681c7222a144c287852920e64be40c086ab16910fce87280f3012a19ec38d8533037e06ec38a8531083a07b40f485c907e627644f2891b11ee269c23b879513a90fce2988715037606fc299871b012a03cc2e483c7083a0714266856b0d4a149c23b83f3085e3252352c5310e2a06ec0df85330e36025407985c9083a07b40e590e50cf61a643a285370a0a1a9435582110bc61ccc3538cb918ea33243ca8ae88d57319464e8adb0f2a324a352c74503d207c40e580f30a6614c45ac8a2d16921a9c23187330c4e2d722e4c41d03d207b40e290e50cf61494293869908ce32e463a8cc915d21e545ac45258a1e1c9429b441d8a7204542938698830310743558d6882fb06040be4511807654ba20ec439086233e21f9c4cd090614421d7d22b0e1103ce1d780f30e9a1d243a283f3012a19ec38d81bb0e2a14c429285c9083a32a46348cad0d4a145429385290d32327c5a685910b0a217c376c37f093a0fec191807317491a9604a867b0e3606ec38a85312a364ea456f8b4d08e30c941bf84578d4a4d84a34441d875e03cc3a48725012a1074293922d0a72102c0e2946f0a1e12ec217441d8a4a0ebc079874d0e921d141f980950a621a6497c85910b0a0f74217852908ae337420e8cec88af025497c842f0a0a19ec38d81bf03761c54298845708e217fc2188b6b190e358c1bf84992839115e04a92f9085e141429886ed19b201bc22b45c98a4a0ebc07987490e8a0fcc39480950a6233ac6778cab08c617fc53a81f121fe14e4282852725de200c66d43ef86fe12721d7c0f30e9a0fbc40b852f0a6211a46428843064601cc5dc41ef83de0eba1f7c8170a6203cc3a4852f0a4a33943a68c850d4a02541f788170d6a0fcc04a85c90d311a9604a867b0e3e06ec38a863d0d49205e07985250a5e14c43a28ce68a4b11a4079450983e214e2228c451064a0c6455f445195a60c7c61c43f381e61d343a283f3012a19b4393867b0e3614bc0dd87150a6214946748c8519ce1144a8d85150a12127418983192386313a284c52f0a620db41bf837316d24184631449d8e124764a3444518a6214bc6738afb0a6214bc278881887e703cc39280950cd60fcc207c50f038a14e21f9c0950d22149407980950a2a19ac2a985610e5206fc38a85310e921d34294861307e6114c22c80c708a212746438ca916d6103c539449d812a19ec38d81bb0e2a14c422b8b4d18d20dfc1d391d92225115e04a853108c617fc4018a6888a329dc676846319590fce07980950e921d1429a874d0a4a19ac2b485670e561ca4392845108ae142420681d307e601ac83b43f38ac2154c3098529012a19ac33d871b037e06ec38a85310dda205c40183f309e22bf21f9c5610aa6184c04a866b0cf618f41f984f10a622c04546849d15bd0fce335880707e6345424c8d7e900711c46c088070932345a376c53119ba336c66c8c7d193e2d8c57985ff06fe0c946ae82cf1aad149607980950cd61ca439383e510061162079c53701e6149429385c88a4b03cc2928531193e1bb466c8463230229a2376c0950c5614c429280f313ce1bb496893948ddb18ac3768699222a17440e490d10e42115c1f38482908714bc2988c85064a2bea292c0950922149435a88430d32199c334888925a61cca444c52501e614c4315853f230207b442f84f115fa118c50e484381e6025429785310aa216442c5858521a2210c44f8ce919ca329c2ff83dd1ad2433c3554843812a162c2c290d101e614c44448b6f16d6210c2ff8d449113461c4908889012a162c2c290d10b221494079853113c632b467683dd083b107423849e3812a162c2c8867b0a62439442f83dd0a0a13c424ec71b037e06ec38a853115a22bf41bf85ff093a5072490c52501e6248429f49c3865e43f2490c52f0a6207b42788afa911302542c585910a4a03cc298853d085e07b442fc4f115bd210e2988b4c906f0f742ff8470903f060c3788366869b0d340f583b29037226c3f283a6893b360424e8d688a4b03cc04a867b0e3606fc0dd87150a62461c29f90e50a6e46b48c081c90396205c28a918701e6025433d871b037e1c54298881f0a4a2b7c5468ad1143a0dfc913928c8a4b03cc04a871b037e06ec38a85310a4a24845a68a2f08c62dac31591090ba21a3c40d481f812a14c465689fd14ee118c676862b221217449ca881b88ae0f9c241864e8a4b19ec292837f07022faa40bcaff19122db4677879586fe1492390d29f07f51bb62c585850c9d03ce86c80f28d5710cc68146a58752222436045478aae15a434c442f885e35942188d848a4b148491391a0885f10bc21a8d6889f3161434c4483878a162c27c40f381e60f9422c44719ad212542508d810a0a361220ec4310c7a) (ReplayFast.packedGroup 6 0xcbc0f5926124f12bfea6e94df00e90fc631583f095fb1d1457dc6a70db12bce7ca84a71edd18fe22e863e80bf050402f441d8cc21072575d167021d2ba61b690572239224e4498eb904f6377256fc6b32819278e7ff89e31bf5212616982c72155208e2d092c087770eec21f84391f6d1eae2c980b48d0313547da45f9892e3eea1ddcae915be10e421684411f8a39bc7e091750986201c964856d0aa63f247e393231f86002e26a859f07761ae424b865f1046002c00382f90ff61d443d5886710a221242fc868095d310e45744adf88722b7c574c3f51f792b7e56f849108722ba425a8aeb15e63f0c07788238cbe167c2bb84d50d7211cc41188210ea621dc99c4af387f23f1a575cadf15d2130421c8fc895d310e42208fc495bf10e42208adf15ae10e422083f900820fd47e28ec31f8e3ef4534857b0b3e3f2485686b90f2e1e4c4338753266e1a2a56fc0411f8a29a42558fc895a302ec0ed838f0a66523c9ad87e323a22b42569c6a92a0d2b463f0886f0fc6204c3b4874103c2542c31080bb0ade113406d85dd0136024c307907d2a392afe0b6837903252abe28d93f4869b1d1c1a64aad94d20b9a552c505097d2a3626183de95171ce49834a7588c2522a538c65f01de4ac2534c4c114c716448b94a2f884e0f32516c57f2685288689593b9076906e661d8b0281bf00f4a9240d981b206e406f4a1d8e7605bc28d931e93fb078405d9179089d0ab635682ad062110a6212842893ef1baca1a49e78e72514a142c0a10c0a0a124f1c2791e5927660e681ac93ab09944d1c08728c123f635486d8814715ec05148f79ef2377c2198f9491eb26944d1802a91e723d4479802a913716e411f472ba17a074a352c5650aae186a23ecdb104de371a080d3a90202069c0f48cf30a7e1c9c395806911ee11f20cec2811b45040667993a90a5607a429f872700d211f4911872b0e6a14548729217022a1a94080944303560674102854705cd142e285919e8203186442f922309ca139c02d810103a623f406080e1018a104c0d68e0d06da24844ea8be717f62ffc5fc8bfd17ea1b8c33f87091dd6226c16787e501e649ec552935893ab1864815838904c92486101902b12911a960f4853f0e4e11f4911806903fe1a940e6920300b6139a352c1e9022a485c9d4852b00d211f4679853f0e4e217c395922303fe0674490929b0c3206b416586a51c1a3bac30c88431ffa328a0cec0e1014e0674891813292430b649da93c282030404a2f920291ef066ca2184e511ee15a427a48f7a44613940e980f9018522262bc85730afa414a42fd17307ea154ca04447da42e186423e4837892a129c71748038e2a184a23ec06f03d24ea42959217022a1c7c401847c8f2b0c8c9f8471b96060c84646447d99e64ea423e8795078601a40f4853f0e56439408a86a500de01c407080a7033a433c0e985650e351e569d4852b00de07a408a871f08fa0fd41e1807100d214fc395872921ca485c87f8e0d26560384053819d0abe200c0e9871ba0f20d3ca65447d80d207a429f872b0e524ea429590e5242e33cc08a847d00de1c6c1fd8721078215442ab84110f2a20da051c03104fe028a421d3e917e920de38f88031bba3e2c2108f929007205c4018819180a13bc55648198c0618146714817a4ca30543028cf0900713ac2788b010c0a2aba3cac063240611f4037807101c2029c0e99079069e22348fa471b88fa01bc03883f90e2a104438f871b1c191c7e38f8795195613b4572479589d6217a38fcadd193e13bc651471b80e21ba403186ed24064a6c03780e1014e069c0d581d3005641e407d834f05bd1c562ac85510bb1101622484048ddb15742aa85d88dd3157c2ab85d88d57158c2aa86128d4b51b490984128d2748ec9f394008cd30e743a4862d0e65199e354830c8c170aac18445c98e5e0d9a292d2030359143e2bd860b2601142e1cf8aa4899b3a4c2548499205d11d619991b688e30c5422bc21d1df111462ef860e885f06246c6818b1b9910762d082ed047616fc428879d0f7207e400382a4881f01248714405883610148f443f381de127c1f7c65f08e90f7601c80371c71084638387190c8106ee349868d0ad5060655c865681e70b6c1678166812b02540798181037606fe2c885390a6e07143a285250cd612ec34c41bb81e602542c881810a4e4a7a0c0c0f3012a16441f984c1253d03ce87280f3012a19ec38d85330a5e06fc0dd87150a620f746618c7707e6333c207853f022a44543938ccd07de03cc04a85330a5e325c97c818104210fbe28a90e518ee19ec92d84b7213a2d6c888845107dd0606079841121b6179c0c0440f83d22d6c0f88a630a2a0dfc1d7809d192d0fce29980f30a5e439463b80950cf61c6c0dd87152a364ea429b8aeb16b61d143a48ccd199611c466743dda1ca03cc04a867b0e3614cc0df81bb0e2a0fcc2c5841d08ae07140f683dd0a4a10bc20784770d550f7607980950cf61c6c29981bf03761c5429383dd0d55115e20e809507e6161487280f30cf61c6c29981bf03761c5429c81150a2a149c1ee8c65193a326c37686aa87bb02542c5855101e60f748398180883b02541f9858b19e603cc2998b61083a14e488a852716ba2d5c41b8b48883b03cc2998cf30a622d640e281ed15161074233852516be149c2788b56883b)) (q (ReplayFast.packedGroup 6 0xb6c1618e6909323ee227fc51507820f1c29689191392274c26781db02de1bbc08392ca884700e42c08423264a13fa48ac58127f923c68488686919b1aa418540538f3a014a400c449079e2004854488f8252133a427c17706c520e63f6852c8f0f04e413443b18e8e0ec23bfc13912d91c1631186210b4725b467589bc80a7168c02944db813e0362114c5f7299105664dc8159045224540bc89af134a136c4d986ab0bfe1c144d98739027225a41e083c3078a3834628809123da2332382c6ab136626941e290431351136e114921d12290566114891503d24454114891509b614ac4d289b30d5617fc4d58229122a0f041e283c7099a41440d382d50246419c0ac88f089b708a448a8179135e269428b81e907860f1429e91e30e5226cc35584530bfe40f44d4904f0892412226bc84f09ae136c3c38500845308a43558705242e2332382c3c7078a08a4355853313521c143f68991027225a405f89a50a46076404e845f0efe25f2114c9a5027225a41e183c5078e08a41bc89910fda1c144d48533136647fc62888cc8e0b26bc4d28523027225a41ff8847107a20448fd845f08ba233490b89b2845326940c280250782005c1e282291366383490b80ac8a670f0c1e28ce4845304e44b483c3078a47fc466822918a226a2114c13912d247fc46686230e72148c1e283c70a6646944d787ed0e0a264209ccceb027208a41db89a9122a26e429988391366188439c8947126626444d285230e0b279c44792950e0a53744da4933928e04e411483b7137220e44d98ceb13522454014801f004a005c1e283c70fda24cc4d74947827208a41db89b9122a0e044a34839907204e2499d1a511e908a609c8229107318b483a422982720edc4d982290aaa158c4dc861502720edc67589a9128e18041e283c710720ddc4c887ed135e410c4d2483982720edc67589a9004a158c1e283c7202624cc13591970e5e4cb441c493399d604e41db89a90052007c0128017078a0f1c3f68cf5135d20e667c89ae845300942b18229071209aa114c139292e465a09cc139045220e2461c0ab205520e641c815127fe44ca45ec1dd01b920e693a944911c91dee39e80bb08c218842dc91648c930c14118450d8c3640aa114c1390c9222f4114850d013a252a286cceb129e02ec4b281d92822256c23086211516252a114d411117a026c0c28025002e02ac28a8ceb0aaa158c30a88c304521dec6ee86010a191dee2aa85630c2a026c0c283c5078e2784506898707021dec50187ed10711dee1c980bb0a6607640b781930ef61d5409b834911fd230e0c28025002e02ac8a685550ac618540129283205522f63a694111186455c45e48c3804a005c0c280ab118643ec2aa85630c2a0e1441cc74d03e600942b18a2104d645348154809859640aa324d1e50271143630189d289d30f041e3812d099511361e083c70d2e1322221c34121f904e609c862d126504e667589a9119a0f141e389a508be04e44c887ed135e0ffc67d8cef078a387a09cc9b90272233467589a9134a24cc0128017078a1b948f18915015a076404e852306f225f4711877b07fe1f3c324850d135d04e646689a5126626e409c81dd089904e628a839119d626a405d853307860f141e386e5088624540b6837912fa1dec3e788390eaa472409889af0c92144c39684e9135a04e4226d42711e1110e37285150e9233ac4d4845f017605e429589af13560ffc8e4883d10722024408888f089a1c4c22185f7218125f604e8abe8e0b0f0c1e3869f0d3a25f493489ac88870f141e384430e0a126c81f4cfb804a005c0574cef813e251a499c9a519de24cc67589a913661884466846119f633fc67e88730c8a17fc4dc4cfd88c202ec3b4881301b646ac04e83ff19fa245267fc1dd00e623c267ec9af02f314a40bc4cfb8e7226e267cc029003e009400b8cf587fe23d2677c8cd046a44cc4dc89b319d626a431084610a660f0c1e283c70e7233bc4d787ed13220e443728cf529be1c8c4da869b0d3a48044d64cf58e7233d2677cceb1352537c6774cf590de26942ff864499df26cc014801f004a005c4da85b90c7e23d2675c63707860f14068845a99d31a9c9114ce787860f1c0a184e299cb18ac229417982f21432666c3c3078e04dc09c8ccc99bb488c4f44cdb8552199a66bc4e313d1333e21389c0999b260493489e8902b174440a4ccba05a48da664d3f305d1331e0f1942499870cd4a074cbb82864e6265cc6950dad329e154831099330dcc94746f38e8a1b62283c5070de5178e2f185e50e65322619f9278946f118c22e8a3696030ccc58081eb0e4e4352643c2a90719079690181e503a603940539078990b178c2f4919698fb13bc60a4c019802290a63bc1a7275131ce91b946518e531d62128fe898e7183414c4c638e8a46b2627c4a916b1311e04380890be93116a5c94bb1dca15bc7714c398232059a090c1e30242059a602c1c902cd300e0a384e497f33f8424b8fe697d73a242518e82977309a413285f106cd0f3e2198033079d2ebe27e9316974b1bfc8ae4b6f8e8606025b6c57d25d52dae091877096d34e8416f4b638716447a063c0c7018210525b0c5730b424ef25afd3ab01652d763358482959f43945674b5b8e4e1cc432b4829893220a212dc353262a096a5acc58125cd2d5e881810e9603) (ReplayFast.packedGroup 6 0x4d44fd89ff027212440d4851503ce149c4fa41e786fe076c39f82a103ce4fdc18986bd283e041c16f41e782de0dfc0ed83c1078a1f8c3ee878110fa0f740c9923f01da441c76c413986fe076c39f8515064a4fdc29387e30fba27144fa87810fb221f40b78193108e10b491f41358a56248c0d48515026a05644ff82a106fe0f041e38697099e0b84083831307ba48249fb41358a561d1c4ff8135027207141a083b2826b248c39c89f9026a110c4b241398a56248c1cf89ff027225c40d482a10a2a00942b1895504d20e041b18d9d28b226620d4c1a90e1608cc46389230a5627fc46b891f03ce05641be8954923f27a44ff85670aaa158c1e0855d078e27ec34c84f111f6509c4fc86ab138a238e2ff905091af27a44ff85670aaa0f041e38c6313f61a6433f901f092a402a463c23303520f361e688d7118e27cc48284eb29be283a463c3cd07820f1446384eb123e07a488a89691381231e1e688d711c6231c4e7891912eb07b41a381231223276462b48ed87820f1c091914691c70f3446b85670aaa0f041e388e3124e27c434c890102463e6a471c899079a235c1e283c718c62394296834d0fda05641b9891089ff0f0c1e283c709fd235e27684ef123e318c4f843cd8a560f3447284ef124e1e1ea6e88ec89ff411426a903a879b235c48c423389fe238c27581a9046622644e084ff11c613ac0d48933128e00cc44c83cd0fe61dd427785150052007c01280170a4e23cc4e989c90e6e05bc0948500846713fc47184ef09d606a43c381870466027446b890511720dfc8c0874d02b1235e1e083c5284e25a2119c9c10052007c012801711e6274c094837f17c608cc0ac82bd21f9226646b8933084e251a280c6e317c6259c33d8709113204443ec80ef0a01238e38581a913fe0f041e289c511c623644b6d21712d31aac70648e391c627e48ff91cf027225c2471c8e312cb14cc4e248e387022552299c53328fa276a27fc70b03520f1427f89fb0e8a238c4f48527138a27fc4fa844312a2276c1ff91a51c0227e404e921711b1254667591810a6625c446c91ff13f1110e1bf844291c72544471844292a30f041e3895112ca401c7d88e75092e0b2480548e386fe27fa27fc1a909fe238c4b4815906fe25d44b689f292eb537c4ba4839907226824bec3c1078a0f1c8238427206120de1e083c7106e384424b8e1692eb05641bf8a0e92db13b44824969a1fa0d044f8833f09da2402471c4ff0352238c09c815921fa1d340f989690682273c4ba91f721e228248ff88de92d30d0450748e389220dfc4e98a0f0e8a1e1c8c0809d11c513fe0d488d71266251c2138969139e1a5c27f496787860f1c4b344ff8a4e13fc221c44302b113fe0c284fe92d3251c4b28ccf11ad259e73b84d51cf125961e38951092a129c7d98e790592407a4a8c3c1078e126425490068f0f00942b183c1078e1e1c26a8dad1c224b1c1bd826f027209a46e14787804a158c1e083c31c1636a4963826f06f61e1c6e0494ba0521354811494787820f0c1e3900709aa4002499c3c3078e37fc26a8e04921b4b2ca7648ed87820f0c1fd85d7226504d64fc813511b1235e1e183c5078e403426a9010918f00a400f8025002e23ca3e8c3ff108d1f061e183c709c6071c911872719ce33a493488ed131213c44c09115230214ec4c388c7121a25fc4c691cf23fe04e44b3470b87860f1c340c4e3244617e60e387270a7d0f761e283c7228206444cc87ed13e906460ed816f03210bde371873b0e1108ce1e183c71ce2135473541a987ba0bdc1608f4507ba0bdc0d485f90d020b34119836d020e1f042b1855d025215542b388fb12461c2c16083c11e7215f4499865f0d0e43ac43b800327251c2e0eb851507820f1429389c513ea27fc0b786e30e6e1c2ca0f85f70d7a419a119c2f70bf20f740d487c10a2a04a416682c1020e0f041e183c5078e49a46748233124e2394486831f1f5637847d78427123108ce67483c3078e49a446b8f35003e1574a38839f070a04e411987d10d7a3b1c787823716b1235e67483c3078e49a41e08fab1f7651c435e83850fa32404507899d03ae48a2340c2c1059a1a041e1893309aa3afc7d68fbf00721af4a5947c18052005c1e183c7025e247c1608ce713d21a0403788d70fa2135476287c11bc91f4675f8de30f83026c963468187820f0c1e386811f710bde1ee8be3128e0bdc172450d8fa20d6217bc3130bf20db42aa80250ac625444a588f9199a25944c082f70f821f6c4b4813904d214324b4c1df074125961e183c724d20cd44f4894f89de27c217bc2f7246a1a6c66e494b86260f0c1e3833f068e0ccc0ac89f113021cfc34f83a30fbe1f0c17b92350262335a4a3cbe30bf2251c47c82b70ace00a41e283c7129e252a4adc09b263d253e0a08c56928f17e428a856700520f0c1e283c713e6251c4f884ef13d249a44a5c2b50fda0e242964947856e159c01483c5078e1b5c92f86a9056a1fb41c4838529ba17444f58951123e056446b89ef0c021ceca7243dd8bf20b6c16782c307823ce449983dd1ca20f1407789471d7a368476092c3220628ba4a3c5811716055c79a4933878e3cfa2fcc3c70bf21254254893305b60b0c73849338bf2129c24a83c1078e3e6c1608fca8bf30f041e389331f360b041e083c70bf23ee2499c3c1078e))) (q (q (ReplayFast.packedGroup 6 0x113639d93570745110e21791488847081410186f106d50f760ed81d911950f363a08646878f118c22e8a1a878b1d0c96743c38136095c6dc43c18f8e1e4a1d9c745285d0ebe1c7816f26410d6e354830e836f06dc1ad4391864a077ca47434d904221dca5641b19e323a9c1398f5482f33c6475382711b95056640987d908ba0ffc5cf91a6826b0e240d8402986f22e0a00bc3c3078e04d400b9223004b138c3938a4a802f005c09a951a803f188453a4017826a159c2aa85630aba007c47d801722fe13a44fd84f113d1005e09a801f23ca05642b1855d0aaa159c47d83c1078a0f1c491801709221324265844d13f60b7416a82db05920c944ff837f1f9a3f3c7d48fd51d92108c7e94017803e248c2b1855d0aaa159c47d813500520f0400b83c713d204bc0858e911d06124c740401f826a53cc1a6813523ca056400f84ef141e249c0bc83dd1412237c8e789ce803f04d48f281590052007c0128017120a23940bc83dd11fe22e48e788f2869b04d41a684e9072223e42758900872313b44a7434da2fe04d609a8179a84e211a09ac17907220f341d9834d026a159c2aa80250782005c1e183c5078e0f740568185034e14ac28986990d563e6c4f789f30bfe13fc1ff83af11c505e61c883b3069a04d4012801707ba02b42958179140a13ac4f543dd87820f0c1fd80710dd90f361e6839198c60e421e6c3cd139e0ecc1a6813509de00a400f8025002e02b403788f2879b0ecc1a6852b139e13ac4e043b3826a159c2aa83c1078e33a41d98185034e14ac46386991f360f7431f89c0869b0d341d9d2cd02690e4609a8025002e5374056434d8a56110a119cbf9094e12547fb41e783c624420d4c1cd02cd04e6a958472826b06a429581e7069a04d46738c89124627fc4e2815906fe08cc46c8533239e27e209ac34d03ce149c29581350ace15542b183c10aba0f141e38391099e0b4487e8159076604e467487450daa23ec49189c513ea2544354837f13b6260c1ff83171f9d04e60f38135078e0f041c884cf05a20d3487e83b302b214ac2aa856307860f1409c43b38aaa158c1e083c3078a0f1c4ff89d324d2138c6749471038e419c88a861287230d340f381350aaa158c1e083c3078a0f1c34b82d321fa0e444ff8a0f13a649a4a289067108e184a1c8c34d21fa05640f3852b0aaa158c1e083c3078a0f1c09cc13924d251c41c89067118e184a1c8c45b123104e62b385550ac6157447d8923027227ea1a6c13507820f1c16c82d7099d079e09a88d703ce0f041e382d9111d079e46b81510a4e124428a83cd03ce251c44c893313a62724019816f1912056439d812926ca14020f3c3cd11ae07b40f389d306fe05643a6833f0765079e46b85550ac62474a138612835306a40f385550ac60e444e041a983ce04d426c83cd03ce13ac46b8567035201bc46f89cf123a02749778836835304d426c81e711ae0d3424a84a709520f1c29882dd106e407c4be81a88a630f141e38e8d1b2e259c21381a98352274a1a6c1e711ae04d426c834d02b206144a381a906e20f141e3883889b30f041e382d705b23e6a0f3c4d919ce079c3a344d98f0e0f0c1e384d90d0227a226cc4d91202211c38589ce89b3159c2aa85630aba0f0c1e384f10d0223ea26bc5f909c50e4630d891c83530db41bf834d02b104d609a88d7284e1aac48e877f026a235ca1386ab123a274c0d482a100de23444e687050e720e444e486e30b4614c428a86a1138214ac48c81d902de136426b46a1826a235ca1386ab123a274c0d482a100de23444e687050e720e444e486e30a62145424884eb0a5a1f04476914b12ea25fc1b686a1113a444a1c8c5a30a620f141e387ed0a4e05e44ca89c112320e440b686e509d607644e7914b246225fa2d1c0bb0172168a48ec3c107860f1c48e891f129610b44aa8e10923b0f0c1e3891d09fe109c71684d51c39255626a8e0a92970f041e183c5078e252a48fc43f084a247a48ec3c107860f1c81784d52049238e4eb852b1239235e471878711ad1dfe1c783950efd247e1e183c5078e386426a8e2091c700a400f80250782005c1e284ef11e625a4423c3c10786211a46bc3c107861f04423d21707f6175489947c1939e0f041e289688a27144c48084ed07b9144e27584ef108d116e6738029003e009400b88f30f82075c1e192230e620f141e384e303a2116c0e6872d0a260e4c0e3872719d2273c4e489bd13a614bc0b787370dc644548c089cd11a21c1405d910e8c7f1aac1e192230e620f141e384e303a2116c0e6872d0a2633a42b3855513d6275c4f789f30d320ffc31f85ff0d72412a385c6ab0ace15541e083c7092213c434c8a0f11c6282209ac70b0269231e1e183c7288e138a423c8e50a5623e21eec9f10a56249a09ac13507ba1d1e491844398c6247a1eec13513d2159c2aa85630aba079c47d84f10f0e27ea0f3c3c3078a509c4fc806f11b227140f389db075f20c48c341e788c2076404e862101762a2c4ff4135826a079c4fd89ff0e6e0db428a83c1078a0f1c2958527124627144fa86e302de08cc46c81d9013a2abc1d785f70cf61af426782cd20cd08ce4e283c1078a25b20f3c13513fe0db428a852b0e8a149c49189c513ea25440b789db07fe469442389f91082485c3c1928d11b104d609a90e502b104d64e2852b1246) (ReplayFast.packedGroup 6 0x6d438780bd071a108c3e3470f8ac6168ca088023002a02ac05e838d0846184c05c820503fe080410186ed1e063c7c79e8eb11baa09c44ab890912c2251438781d9075d1f1e30988cf1176234c47088db101e1f422b1c1ff040654542b1891f118210ae4a4894d128a258430980bd06da1cec8e094ed0fc61f74409887d23f647e44ab842d0856108c3e38942923f0e2c05e45cd8c26479c8e58769133e21cc45245c78b9a171c2b5491d8a36539248cc09d024d244604d91bc9217023c2f98268874750fc15488b907452416067802a92030ccc8c948ff86d6074c148916c91f7163498940018002001c08841598a2e18840ac48f98e7217fc91f46d38e621ca436948f3897244a22f8c5270a7a071c92145c38cd612ec89345c18b4e08042c286c9212e4e542f8856a8a83170c2a085c0802f005c5b74121802e04820f2c01703c923c600b923881bf005c06f41bb802e06ea288c0170a2105f600b817c8a4b005c2924181802e0602476c01729e104ce00b813291d7005c90146a3802e1a8a095c017025523a600b91c691cb005c79748e3802e50a246fc0172749030e00b80c291b3005c93d48d7802e475a08dc0170235234600b90c8919b005c88c48c7802e494a454c0171151230e00b8ab89173005c83c48b3802e41da30ec0170c3900ae00b802a8ad7005c2b547fd8ffa22ae0ff8201298a02f445982cd115522ce0ff8201298a02f41668e3c8ffb22cc30982051172087446380350472230c7a08fa5276e15fc3de87fd0fe2430c1e88f7f07ea3dd2463c20503fe3adc75291631d75230e01a82391e823e943308a95276e15fc27788f09173184c10281ff0402080c74b8f091dee3bbc78680350cc203b496a86b9113221dc12b93be916707fc1008355298922c610082031e4208e477748ab9c6e08e4731489d806a226633092a48ad31a9c65d82db0da9157e2b485570aca157c4a088eb111f08141008333152d217e05e836d0c26095c4bc898b0712108c1c2890b130a217c4bd488b915622c43d488b290bf076c28d87a904f24772423c34f111a05e241cc72f0cad200639c91ec8fdb07841d446a18e761a822b3c37f0acd1f4628b87d08f8f1cec64c47bb8af220023d6c46113f91ea61bf8a1c8ef307fc490474f866a336a37cc0311459182e0f0948e828b051430546ed812a34fa331c0951a5117e600b82870c26453a1bcc379290112062b484808ba7146ca0f400d83fa00322a3c39f150507ee0fd87ac87471cb41884355859e02f217ad4ab1d610a2e1c58944844307843b087670f661f844488713075106de6dc826f1b3d0626231809f0c06442a0bbc7e1075102f62fc80bc82d31b9439d8c99036e477a089c73b29da1bbc45d40bda1f60814101835512c202f4376837f06c605dc48440bd85ea25841aa81690ad2155c2b2855f017a0d0c47540bd86620c4c0ef888b0fc61da43ef877907460a2c1a2895d115a08d4309820503fe07d44a081372526056c11084f1020e03b4106803505ce1e443cc80710cf61ee43a787731182198c05e811301ae062422642f586aa258439d81690c260e541028201269e16cc3d488e903be151c46685d31282256418b8623291e3d1c8c48ef91a663cd43ed86f905ea212a2a3c7a911d225841aa820503fe25741928f4705be0b841bf8547025a24223d4c07302d10e8e0ff8ea886ab43ec4a2428b840a3cda0b4d0fb128a184c495816921f615a410281ff0aae1594100855f040625844a186ed0e763bec69a8ea91e360874145823712820e8c56f87e30fb6254c1aa929503be1a744758ad312bd1bb6376894486ab184c1ca82050402080c77d8f1b1e6e0874145828906aa250494a81c30d36515a36ec45f13a1140e393853682d343ec102820308460d941b187c70dba05a40e281770fda26dc49e898b140e24a418a81db0f521eec28187e78a3227423ddc8410fca523c88a8a0a8f531fb449e87c713160d44309821d21f626dc10281ff0402080c2388efb1d2e3bbc77b910d0bc201f499487a9210a38f43dd879105aa1f9c78647ed840a080c1b181770fda24223f3c7f70fcd1fb687d87ed06fe25123f6c61310721fb410e892a90731f1c4a047ed840207fc74c820504063bd41b1817706ca1b74211835121f61fb241bc1db23bd1fb64a2892b12ae242418a851b03b6287422691dd006215fc87691168f8f0814100820306ca0d8c39694068f83243c04d88c88b47007400a85a28f0f050ca7b477f83fe008c101801511851d1e30a902a8e1f0814100813105e62504386c33106111c2e39d95108e0b02eca7e46ed86e6250a355c09b0702287200fc1e1003d1a861b994ec8c8f117423188d28c7f0c84a7e46138c2619d41008203052e072494446138aae159449f861312d6191c4b986170c0618fca4981ab12ee3e7c28e925b12dd1a062b285570c2e07fc10195152055191e309863f292606ac8f1463f8d4a24fc0ff82032055184e49f85f983fe080c35290548b47509c03a45678a360bda2b1c6a52055108e0c184228abb1cfca7e45558082217a0d7c1e90a5606ba299c70f0e221c32298c5a7049244b2002c661000a1a1a289c0370afa4412280c36706c617c49be44ff867a2d8a1e6c621079913a60d38085237d13662d08575047216fa265c5810ae63ada264c2392555116e41f803529cd)) (q (ReplayFast.packedGroup 6 0x4bac720401d801a0bc400e8091013e054a00ec00d003a184c12c802702d2024c089809903e900760b68613046a081400e8201002a3bdc10e818f10bd07d6013800d02d205b430980bd03fe008c1008203002a07d405581a5071238f4477821d111e217a0facd9f1b6a363411b82cd02f1044e013800d02d205b405e81ff00460804101801502260e240558d9f1b6a377c11b82cf02f1044e3098201131e23bc447897908e208741aa8f0c813303b40b68613017a07fc01181f50402005433082a70f7a1efc3b98099015606ac0c2810d021e08242588eb48133367c6da820b043e1e32049c0bd115e22d421183891115009e0b68235003a0054145400d82d2184c17880b9004e111c05e836d040a080c456896112861f1c1c483850a5e242417789450f52146c0b7873b02260ebc04e8093013224343f187dd0fb221f48d4913b0ace1d6424f865f1e2e003487441698406184c0b682f102d2008c00a818501560f0c05e8351071a08d400e82010452087403a833f26a23be418e895c8453080c309816d05e205a40118015030a02ac1e18235003a08a2145c15100e905a60b68613046a00740ff8201040600540b4828b04ae3bbc74d821d046e01d478c888f067e25ea145c28b121105a61788613017207840b4809101ae1d9c3b487e1051a1a844b04169817a0d441cf838d02da184c11a8205003a07fc1008203002a05a47778ef71d2e095c03a81510246157c71e847105460d5422d8f0c82d305b43098235003a07fc1018015043a05a474d8257045301d40a8855e82d305b4309821d05e2078411a80bd06da007400a823707421f6c3e78075017a0d441cf838d06da184c0ff820302a2223c091855f1316095c11491b902d2261428a8cc685e30bc447080bd06da184c0ff80230406005446082571192108c1c4838511b622ec05588cb0dc6146c114883685e305b411a801d0402080c00a8eef07ba063e447807482db063c0b688e0851b095c05c87b70fc60a32177c1e103b2244a0b6c18f017a05b40f081d9136e0e2c494416d831e02f40b6899f08460e2449489610c2602e44518a07125205bc4b0809b017a0db43b1877d0fce064a0b6c18f12c21134177816d02e224a450393ad05e10a3614687132a190bc6340896085df184c12b80b904060d5c3318613072a081410081c302620bbc386898a85df080410182f1026e0bbc179890306863bca1abc61304ae02f41b687b70faa0a3438c91d485e302f41b68613072a0814100820306ae3bc43ea81c3026e0bc448183431e4d0a2e14580bc831f11340c783a511ba184c05e85570aca080c46086150c021dfc791838904ae23221d2c5cd004d063e22680270ac60e942e6818f08c610aa2e6c6a50e92474a1d2c6a5004e0e943a59094874b02f4309818f23fe118c1c583a48ac71a94a8a87788857184c31180bd06da1a044a2842b12910e9605e83a5070a184c484917d121d0e96340894512920e94484444d8ac624ac30980bd040a07fc100820302a2223c496844d120e0e24091892f04ae390474d8eef1e2e03b417694e91e3215fc1678f24889b223c496893d125622fc05e8613040a008c1008203002a061404d80ab089a0e1419f892f04ae36ec6d982ed1b79158e00e801500e911360c280bd12620e343d48423126d0f7630988bf043a23121d3c4411eed0e963a080bd06da184c231809d23810de6371851b089906d63a094fc831f1a044ac40bf8bfe2e1204ac745250d009e01385cd036a02544ef845f1395009e05f8095036a02f40c7838906f2184c04a8027134e265c4a686a10fb61f3c8dc93ad13b9009e04a81b5004e0074011801508be23d44c9894903c21cec1d3418f812a06d40c7891b08be245a0c7c095036a063c1bcc6dd13c9063e05f8095036a02f4013801d004600540c7845f11ea0e3421189c70d5625220c7c095017a0e34211894d123627944d386ab13b902fe04a80bd004600541c58385015602fc05e8023071600540558095036a117c0a9c6a50ef102fe2b18996812b02f430988d311c2025405f88bb070a230438788c8812b025405fc5cd243a237204ac8bb07ba232c32388bb11c21cec30988d3017e173446e81b5012a02f41b683950046159420a88cf284e22dc1bc88d50a4e236c3e8816f107a210440887830fca1e240c7815307490de6a3c88cf0a2a22ec4708557002a124408591730a5a36fc21185f706f22322323c5cd2a4223721d3c0bd06da184c12b924b074d17360da8647119e11844dd442b8bfe53ba0dac5cd036a1f4c21586390d0117360da85cd017a0e2c31c81ff0aae008c2b28203002a02ac3a389088fa706d431c8681118117360da87d30b9a2324460861322fa23822e6c7d3036a0764407809b0b99203e0da861312c247fc4a447d38fa625843e988e103b2184c211809b23ce1d8440689e5140e47ec4e847d3884606d43e98613036a188c05c91ff246625223e9c739017a0db430988db11821b8c28d860110d622923e3c9430846255a387c2570fa643da2b1c6130406246c1e1894c836b158c0da8a0b11ba24940ec8613017a0db43878a010846266c372816d12b2026c8ea941323cd1c3e46e89250c2602e405e836d02de1b8c28d870f13621cec48889588e1f02f41b68613070a25644cd809b23aa049c3ea45a3813a37520dac5a30ac6) (ReplayFast.packedGroup 6 0x26363358104811b0234209498b9c6e08e471e43118b9615aa155d44301ca0c440608205055600aa4c4cbe517e102a605380a900551ef65908be706fe2ffa3a1d4c31e911b463a185d116b6195c2e887430f7a1b4405e47e78ba21f9a3dec7430ba21ef432b498783b60ea24c2cb2d06fe30624c1c3712619260655a8373154d25fe80d8e03087e40124b9c9731d923a6411d8ede92e725cc11e82371e2925f60928119005523be21884391bf91ef6313862911dd1cae0e687bd0e560b9a4bdcbd317de0c545ec497992f22fbc1908ab292f30c8c1938aa892af23ac4ab46d38c4e18a43694027804e2b7a4bbcaab17ee13bc5fe49759e363d647af8efb1eb617847ae49739e2208e47eb497189163e6a4b7c2e724ba0ad24b6ce3d1dfa529c786496ba6fe005e3a18b5b2832005a4b4c38d12cf0aa4a1646af806e362223cc6af08f1259631694d4879f372c7a78f531e9253141e78ef892c353446cf495f9d623c0c11b8f4e92bb373c75582711e391b4636882cf27c909ce7948ec904e63f6245cc0f501fa133a1b5c38d05520daa23ec0390b4211f241ec27304fe371223ec239107909ee0e68881014e02a445c88b3069d09d6770847d04ea09ec75149599c523ba413d901a92af1c341c649439b5609f470146ad8a9e156c34c45e1883601f62f0807d0892420c9b8426f9e5609bc7ec4671916600ac07a816686eb0dd44a18b3906ee2d1a0a4c39b0ad61ab4338814892ab52c4547495384f637e24a8c27d04fe37a24a7c94f279909e66d782791d41253e2169002929b3c647aa82771e8d252e6e58f5505023d1a4a4cae9293644724a3d49d1eed25167ba8f4116da398a4a1c36f06fa2cfa4a0c11315210dd61bd838106ea316249fcddb05023e8a0b4c5a102d106de92781b704f609d474d493d91263aa46e6827f1ecd10162f08404926f051449249338d4210cc20d8dd2926315cc2b78f76925f00dc71b49298af652fa493cdc907763d0a492d2df0d4a523456546a58d4a4b72491c1d1180924862c1861a923f008413245f58bea15aa440c8810719246e2be8581294a3bb236ac7310e521b5248bd2d301f904ce0538132922749342f49421011505ee15f836b02fe05ec472490f80fe02ca463c019118d20e6392883887330e640e494210ab2490247fc2a911fd243602e8230920f0ac41b54903873a18c414a808b04d5192600c864891eb0c3c15b831091df024c9e948e1a05a0fea33cc72d283219e2440c2b706d519e62f286eb0ad5192600788808b631924648447987d616c20a7c67901fa11e40a748dd89e633dc2a048d5808a4f22337c66f01fa449a352c6a511a9236ea338e8e91af36446cd84251b25235618f8c328833494420c48d398fe2bd418b8c4a919f12a425584a520651ab635886ad0ad5232e2b082b4837706ec9e946cb8aa24e7a362c6c50d961cca464c5e90ad5231e010814e918b37dc35c8dfa91834df445fc55121b922ee1c08ad88c2b178c30a48b191621afc35e9020916f0b14a3a48b58b1e194a458cfdb0d723f5a20ec6bb083922be041850104c9192661f831f15b116b62d68648915b4e6c56b48a5808a49ca447c23111d622e40e94881803623b208dc881190a046a445d3bb06f60df458d488786a24dba440c047015d1fe605e87f890d70ab41a7485f848e46ca41ec573277920de0b2815f00fd0f3e2d085730b7a0f3a409c03b2791203e20d92e28ff3231c1b447e78e864f9432b46d381261b4a3eac07f015d1f4e47581d28e071bf43818f688fa3015490a47c79f0a3dec78082291e751dc645987708f83528c7c947bf8e4e1cc432a474782ae1d1a3dec0fb029d06e661d8ac103711ede63c831718911e362bf92fe8f1349ac7aa477f910e11ca271c61d09c5065e2ee81968ef3023404490a48eb3375475882711e3d1d5e6d283a88e8f0bb454a470f8bba4c42386c17f0dbb05ec0154663808605740b0807f0cc602b40cc91228d5714e429b81c725151a9618b832518851a866e78f6f08423db2347d027293e3e2c20d8f768d03046409285f88cc7003403f804311ae02b2323c5210845185e0f6814302cd184e1c28c888b9b15c483d441d8ae210722b2c58122b1158e2598b588abf00fc3d544b18afa45a2204c4b30812440c9d9447181a2442222dc3450dad11362bf8035253a4414440879b25fd10ae2bd820e88471cdca1142a38ae20a8c34343dd8d7a43aa1e1c24b22490e961279170873f00cc875439580b209248d8435792020ad21aac6b90ae213540058caa85e7421c9b842f1a6e211249b487f885df154c2ec42a390a621e2146c66105da4edc8489304851709fc21f929084b3055c5c5422989aa082496d92a6843f00dc575420b806e1d5a104c4d5218507d601892a4831f24542c091cd27f505e619192f282db02ec3108601221505a601a94b482a715f48b093fa8237163430b4113a6a62a141b98a868117004400c808b00ea02ae0b294d8813300ec90c40938d2a1a3c2b54027a7ce48ea011c6610aee1bfc2ef868910ee42143dc825a803b032c067811a802b0934880400d82d205b417880bd03fe008c1008203002a00340138093003a0e141c588ef121e02ac3e0833f248e36d411b81788127009c006816d017a08140ff820104063bbc74d8f17116208dc1058f1907f20d541668f1d1e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x16b660a93d915610a46a7a829082a70b341678eeb059642d415b8152852343941484535a6ce2272148c2b7069e0e740208290873b1efc008807511da1cc49f14291859e0b34148834f0f7e005c91d83fb05df1eec149c55b05dd0a461a782eb059a0adc16782cb0ff2016c1fb83f500ea3114775802d0dd60a4423e815392e2054a148c2cd059e0fd477583f70ff20b2c62282b7069e0bac02d8075005a1bac74f8011002e16b41818eeb073a25ac1b0829105261ccc46184d124b614d4859838c92d740ac138896b0d7218f460a49ad86b626664cc8b7493370e5418e497992f2536a4c9d1851ead25e625384a31ee507d60fa8d9f1d760e7c75541f5a986373c0fa8f7892eb3c0c7be8f3d04523e32326cf071f3a08e475a415382a619342df88590fe20f2c6e794891d5525c646c82b7059a3bac0a983cb0fde219c4b882391d764a7475249719c7a3c3496a8ef691b323647ba41539d6e3dd47d28f410cc2054a4b6d4951ea61ae47ab42719d763c946ef8f7904e2530a4b5c75912b5259646f8458919b233414e495d9b9e00bc72b495b9d62530c7b7447d9dd611f2499c0331b3d248675492e31eb111f623e86b90b723de49038eba92230c945e349079d52530c7ac48f99ede3cf47ca84091cb923c60d9844316562cb42dc8b08863b0c74a618f6b1eda3bf47b7807d1e39236677e82391d55230e6518ba30b72328244ecf7529863ada2f0cf4f1e923be47a58f190bc23d32435d4f5252d05268c0939d0e4e03040a4429ba532016494b80c50535192e0f8806323021c9c9ce80c500d20fec9f382aa88fb192c35c847c908f32dc637837f16a520e67ba931d1d6d1fe600b86188fcf286452d84ef14ad1efe009912e8f771c7c3d2c4d1099e149c247478f98ba316c2dc8b8e8dd73e947ba8e6325ca3d02369c6611d491a365fd8b770b722ff233ac49112e1184689f86108c9719343258efd1d5605a472b464d8a9216844b6464b8ae61e3c1e8461b92ba1e92308c011007a01d447482bb27c517a60e381ac8bcf0dec4884569868e15a2182c1db0609149605e852487330a441cc4409806e10222f1c51711f114be8c0800c8a2712cc289450f8cea23c2142c38105090ac637582b088e311848c843cf8a0a12d42a884170042154c24643af80da019c038800d00550dce2308ad0860b14bc1d74301893e29c2005c5710015099639e917a836f0dec4ad418184fe143a0a4d43d11b1005e90b8011278a01e41329217001a05240db80410b1a45cc03a805700b2005c3a490e510d6060200bcb5b242e00341e2868d002d06de872921700f206dc006896b04c906de1808405060a01e490b94f916b620e4334801128c618a40a4834f04ca41ac88a87bb038a1fe40db8bdf16ee2f9c5ff8373170d0c1603c896529f10c0603c8265242e0044a7d933a829301e45ad826520d6485c008814900821f9c03a805700aa484402c830f26761844a62924d2256223442386a116ed0526895807904ca41ac90b8011001a18e40a4862b12ca51941e784050da641b20a4d4f900f3485c00893c500f20fe41fb826520d643942e885830c9a0d3c1cd861b0bca17a42f385e306020c142029115235a07144408363036e4f1c4ba4079a42e00449e290e5242e0fdc88a81c9221209941fc85d120d600440a4933b20da24842f48078829317142e8864b0b06193490b800d080a4cec2f38471029222344c947bba22a071c0e488f522ee25941ca94f88e8731bc638867f18cd1a864cd8f4e884f1d0c753440592661a847c184271ba901e67538dcb1e923d2c7a78f191e9a01e42024011802243ca132d42704c91d2e4c28bee8cab3aac7bb827f1b9d172e71b8e6504fe36322c0ceab1eda3ddc0518dce84cb485c132826780764b5c03a42658ca64a6c1fc8265127a099c4d5839521ca194c2e585d1242e003431c84e7134e160444e834e8b033a9c6e58f551e92160478c44e792f22a4a133c6532536099449e83f907ee17443df89ab121638341338bfd155613bc5fb923b09ce0d3c0e391f68b0316048f490b1216d099e87287ba84cb099487286530b96538490b800d0e9246b488a8655071a071448388c284cb194c90b826713560e543a58397070a021c132474b8ca617443df834f288e23d2133c65307f20fdc2e889ab12161eec3a5838504ce19524d5c7bf29c219a23ddce0d20da1eea4d4c9a9086231d24d4cfef08363fca467c8cf17d51eee6e58f4f1e923d2c7aa87bb1e990c767568eaf1d2e3ac403e8e9a82f33bf411b8eaa811705e461b831d1901021e043808a931b1a04491489d8e92445432a81c7055a230a3d2cf791e723aac44e8e5682ef1e940bb466d8cda26324ccd0c51331199e19a8666934f269c6ee918b1ba9269e4d38f6f087e3e4a4d3c43908663dda4d2cf49263a3a9a4d0c9411e9d267e25a848a933b2ed45cc83251535266e7a684211b95127639b849c91d350f447449419eaa10c47a445ab976a16ac5cc41138642044c4a0499995960c5455d4997968a0c7459949959df608ec7b249939e9e3d242198dca91ef264c47b4941864225045644993971a0dfc1b88b9491ef2c6c5858b0c85630ac41b2447d9f4a23dc75d8f0d08fa3de240ec73b1039264690481948c3b1874272494186e225024c7d37f030126064c08aa881cb0e6c07281e5121d) (q (ReplayFast.packedGroup 6 0x99c00b45038e8a23f2244c8d711b610b421f8e7c88fb1daca8543ad95c632a42778cb2874f0eb46e783a71ee50eb61d6843b087a37721d6cf9f087e37621ced02b06ba24f21a0c115038e26b2187c4a91ca50aae2f586330375044e0208a68818f141424440c192ba00dc0198d8c80b72e845d384611469015611c8f0c804f226477b4017804e1fe402b80170d2a0fd41fc946d273a1424060805b018d005e34a80410022009c1fa83f90ff201d402a801700ae1d1429b8a6927a6116420a805b88261544293872080af015c02d871b1bb9016e21c841f1ba5015e6ea8f83085a3e4a00bc69521ca010403a80590ff20fd41fc8027002e016c02b9101022506d66e584391ea9044ea6283ad08fa144a02bc69522021a54020807500b2439402b834f055a0fd491d802700b6015400687f907f2005c08984590e621ca446f8ca711ea184429b91ad0b220f541e7893d05560e741a041138d2a0fd402083f90ff243941a7923b00b600440138017082a104c2a88cf30e42140c0da405b8d2a4394020807500b2015c3fc83f9004e005c3e8805b0d422234289830f06121c9c1548537235a29a44b685a3298a0afc1628edb132a0aac089823b14a2118c78145a3963228dc2d18a3a80b71a54880869521ca0d3c01383f507f2016c390850324b648ec3fc804100ea1f4400b81b5869e0bac0da85a48a07130c28186108b4b24f42e18a69096a0b9c15582a90b5a0e762e38630836b0b3c16682b7124e3a7c2e085a480b71a54020807500ae01541ea81b507ea43941a7923b00b20ab43df91270b2a16442a882eb06261fe401387d100220fe400b839d04d240ac1a0864900b506d689891ad20ca4ea202dc2ab0dd6016c0da46eb946e118c9ea4649859a0adc3758e9e873b01d402c864922d6240c154839c8e3710847c541538072054a273c71923bd11f6273936708fa180c35f927d17962c6451d91cf17391b6663982908da74e2c86146cd903e4cca0dacbcf17d2290460380b903691ac666592508d5f4f9c1fd4695804e1fe44d3463197de291459691cf1831171e2dc86b911ee3da22e1c443036623c458f8b2b144e542459145c1a6ce41a48b185ca8b4b205c2d685ff156a13bc6074149807224ca034c6b12365009e034802707f20524138ccb90dae1a5c94f414984e20522289c513153e24445cd45138f2a1c6a0a4d06d002e1fe40138069029201041fc8f551e9e3d4c31e859522e6170492d896d16a229a426382d908850526289806907ea0fe401387f9029221ac44694c50759052603180690082009c0a4451380d201041fa83f9004e1fe403a8059298a41b41d6cf551b963d3c7a98f4b271e3a9a1b0c3ad04760d821d6ce631f4a055c4a243619dee3bf471e85131e1901a6013912b00d21ca48c0836125360d841fb800d00d2169401387f9075a1b5404985ed0bd618c4815899a86c301a401393e50ff2005c2e18069004e4f943fc836080d301a4138c027225501a613894dd075a09c403480270ff2005c87185c38abe25b42e0d06d196616067aa8f4f06b718f47a94271804e1fe41388e0f06b60eb229ac2e9190e0b9223ed02b127a0e24890435b804e04540e381c9039626643a286a906b61b6492f83950b8242321d6c7f9004e0d868368e0e84e300fc94d81c1838201d20fac0330d5d054e01880351b21028e2488ad680b739742558f94804f009c35a87f9002e537400680110f7e016c1fa83f90082440457f86d300b201540fa893d04e21a5434b82bd05aa170c1ec815301460d0431e8e5d1f1a12644ba4271a20224f49e9845904e107d688087450a6e537435a82cf056e0b349e98459053a07d413843419562302c2768c0682a73e8c0a98e6484e328fc5fd8b7717e61184a6741f5a20240ac3e085cb26ce11f430682690aa2054c31e910122e612d43e393971dfe4f020a9ceb902d23c2a02dc02729ba00443a28341066a1fe402d929b0a6214fc63183ad0396054c49e87bd120d054e36694dd001a1ad415b82cd1dd609c41b090e70bda518c2e392370cb618340fa85810b96529c834405b804e53741a083350d6a1fe400b8c6307f6016c816807502a600fc49e8535075a241c016863d0e6750c45f646d38d4e53dc93b94430021192e31e861b9e663ae223ec5cb095641a2138d02b0c3609c40fa94c30da50eb63e0895a82a70fdc0a943ab8a622382148d333103e4b820f8c68d15562c8441c810b1cc5009e01387f903e2440449e83f521ca0a441a742ab9f4a398c7b28fa31bb642847cb41f1804e43ec1a781f1007e438c1fd805b0c9601d20f8c34f004e1fe449e81f107ee0a4691d897683e3005c1d5402d9d72530c7bb4027a1ca009c148802d069e4ed4031804103e24604080939d0e4e1c940608881266a0aaa013d0e5005a0a4416682b7059e0b2c3fc8027069d075601a9062804f010403a805507ea015c02c88f50e6211641fc82eb1d3e1c9c01380170a7e07541d6847d0b591bae37580a39d6e3e446ed80a31f111bae31e8e5d1f2a12ac4ba447d97fa2ddc5f9877b147d0eb62e5906924da458c35c8ef702d23a921d5c68d0a6900b601683ab075a14fa016c34f005a0a44a21864b072a23d4393918085df242c815402d8f7e0d3c14882cd056e0b3c00b802705de0b3416782cb0ff214d41fd805b27ce01d40a9802d08f9) (ReplayFast.packedGroup 6 0x2a1a2d6c37b1175095e617825718c10fc61f894f88b4b2ad45ed8bf08b2f2aac5f3831717a916161be8a9086170c2c587809b1469151e7b48f670dfa3d8a297c08f0db10c7e2a38b33150e0c7c5a2443d87020dec2d8437786ee10f421f8ff886ef37e421d8df482f705ec1c6429b9fbe4b8c76742739fc64b8c76941e583ca0a6c139430386062b641bb8ac68a270ad495d8c02815b01fc05644f997622a6c2778bb4864f267457b8acf064e320226fcdeb21b61102170c2e125ea0ba2235c06111d111064d48fe51fba3f7a219cfed0d723fc220dc97b16e510069e88b78878310b47f443b797f6099c5f943b585b2252a196c32d078242fa1d1d4dd257e45fc058439795c60e1650c846115b50d960a1923b227208c2197c2030086020c95b88b320fd0c7631e85408617028404f8a24853f18dc068829e86070df41b78ac885ff3ddc7ac82811b9d0a6e13b827d1d3909ee7298f491eae2db479a42758b0a1762137c601160d07961378ed4833b06740f289531da903ee07d82b484cf07743bd419d83ca25440ce420b8d16151434241f18c021ce448e41ef8e3220720f2cde91d9209fc7ec41c1a7b64f020d8c8df08a506961b2836704be1b720cdc4411c0506362199008829f11742318a5e8267293c2308c6482373b740b48f12820300f40d0819b243103f607e8c6881ff13c454e40fd959613bc63740f592b2250c13f82811db903966ce827481c71ae40b440e1993632542778ada818b324c52a84611941029e0c681871d0501e6999908e80c707342f4402d817a06942004017802e018c08a8017005a018e0718266805b00b403c80c501ca0a4c27c801704ce018c01680790e2a031407080e507ee0fe401d80a726fa1c54a4880c50dd2437c07a90e5069e22344c989a10362269207ad23b03ca02cc042868f0e3d03860e780e10131029e053802d002e01e406286e90e2a437c01d916b01924f2413580b300c603841d19257071204cc39540c5872e0e6c06240e5802e144c07080a7005a01e437482930e2a437c1fb83f9292203942c288cd12ca4df483990e50d1e41b418e81b1059e4152072c0170a26038401683f700f21ba403183f911721444053803b0056020c38a94910526437c07290e50d1e0c748369055059a06c2072d0e50d1e0c74836905503620adc1a78adf0f4903161a785c0814f00b400b80790dd200ec94c80590a620e5403a80c503ca525c5af402d805a537428940818c7a3992016d0e5002e144c0708063005a0fd401d80f501ca485c88094c5010222347a98f4f1e963be405386191ea9029e31e92af27d62144269937681034404a6285c101fa020404180a7220246042848725151a29a41b582e881fb170c05940e5840203d42e080170a2603840718063242e00b401d910101ca223494b829b225a3d4c75386b1010615642cc85750056046c135907301fa03ec7aa83511e9a3d443878f3481cb00b428980170402018c01d80e101ea17040f280b30106038c07281cd220246042848725151a29a41b594c081eb00b400b851301c600ec0809101069e0e6c059890f2926020c17f80f50a122a3455640f5a3021c9413d402d829e070403180ff005a44ac4468107002e03840718d311e92234414d80f503fe02f445581a50bd607c207ac01701c6038469880f511a23d3c7a99217007602a4288812f1e9a124420d85a50d1a45c416b894c829f070407f802d029e0edc9eb81ef0e4e0b04357830a829f00b40a7943d0e4e14ba0a7c0170382038c070839b005a018c90b803b03ca0c0c2d6402d81fe005c0e080e101c6018c90b803b05a20b3415d82d5017a00b41a78397076e0ed446880f5252e1c9c3928729015200ac288812f00fe231c0a7861908f2165c2fa402d81fe0b3405e82d1002e070407080e300c6485c01d839b11a203d4015851100fe05341b1868f005903fe10580ff225507c6495893b11ce24b418f81b081ff082c0f890fa81f703ec07f41f18382082c1db832f072e005c071921700760b2c167838507164ab418180b3121e0214463868f03e252842358f9b099e230a235c4df07f50c0e1b181c084170c0c0e080630416005c06985c7111a394c7a98f491e9e00dc2f58f55134218f423590ee8bd73d3c90b803b22e246347538f4d101e531497b912c8b8f0c0c0e080630416005c071921706c616b62e0801700764c9c48794930a22053434783ad20da16021b1d2170c310c0e0e080630416005c071921706060d8a016d055113a00b44ad863d0b590d8e05e834f0736005c01d93270166243c288808101060bfc0a683630c321a3c2e38e250f1e3e8c13b8f208b8f3d7c82f83ac86070adc1a780170076038c070830315be0b2c1059217264e02cca4985110106186434781f129420eb417a89470c7a192c9718eb88607080418180e48417005c07080e30076029c2e385c1041602f401588eb03a603ec171855f05bd082e00b803b01c2171c2e080a7030a038c90b81ab071218642f5820b0b8622347a98f4f1eaa18f49e045c3a802170c0f2420ba98a07fc2af82bf005612bc47c836101ce2504729820b1e9117ae100888f03ca1564135829a8b8f0d3c1cd81e50402081405e8adf03560b3c25787fd0b8724ec47384ef126917061cd888d1a611696a628b591d4d168e0f088008383005c01d81c08a27))) (q (q (ReplayFast.packedGroup 6 0x2cb41a280bf165a024c593875d165a1a5c2768b2483971aa41d940bf82a2005a049c093017e2cb40e58b2b29ba06ec5138b23017611845978739164217fc23e88bc839702fc596809312121a9c3a2934d0ba2445440a95210c9e119c0e381cb0d8a141c89e8678817f02fc5958749078902fe87280bf163d0f168c08a27012606ec59190e5163e1cfc05f8b2b11ea02ec049863f16120e462ea94f8817f024c0dd8b23017e2c820ddc3e508d2436422c40bf864a077c597862108ba02fa049c09302b31ca48c340939502024c1e28b2481272cbc54081bb16461ca48c08a271642117c049875f16561cf430f85ff0c8a21cc43a81590fca2ca41c888ee8ebf024c54081bb1646485c3168a27163a1d7c592952121ca2c845978527163e117c39b8b29064a512c3f6475f95020f1627880938e622424596875f0c4e18a404983c491eb117c590475f965a2cac3af8b2d0e521cc49768b2b165a2a04a6e8a2703762c8c23080bb165e2c8430f87390bfe19144398769117923be9f78b1e8ebf1d7c59181bb866e06ea3afd4dd144e16cca8490e5163d06ee31b8b1d0c562cac3178633164e1ca44849187150223bc3af8b2d29ba43945138b1f01721d0431f8b0909da175c0dd8b2491df1ca43158b2b11de23c62318b2091df4604513475f8e52461c2778a80866f0f9419b45f180e62c2219bc729066d0296019875f014907d60a981f48a1b143437745b58b6a1a0a29ec2511175108612388ba8803149c23b85f10a7a1cb4a0543c7878e10820e0c1c1080123b630e8c9107022d12474c7a91821206640c93e880c7018c4ea806324ad239e40b8cb70c0232ca381c7010e063e9a470cf9f0dfe3e8246fcf611ece3d6c7b283551ed123765ee8bf091b715dc2b78fa4919716840fc4717827a30e233ac7170d810c2633a82e480d30c2403491c2913b246c77340618402018401548899166059a41ec889107a40dc2bb9034907b15bc2b890388563424c1584809a4fa3d52374c94f279518764c2837d06f62dc21aec35d119650522edc9291d7215bc75b42b1856215aa13cce1504f220f470a45c79eee3e9c7a184091cc912667bb8b591d71120e0e881050c2111e6a1382030ca6175400b43f1901225220c6c8ef031a3822101c6190b8e0944125824707e211e42418235001a0d142ed82d5040616f430e8e5709324bc47b8461d892a12a43748b5d1cbd16f644e8f6e840718e423c85bd11be4dfc10145db8b8e08d4128824b07e218e42418b5b00da01cc00685db12f23bac30e81a12229132e2658eab0aea3dd236ccf7f21863c2223cc62908f1176e26985db11bd120e31c83f109a6171c125824704a208d424883fb07d616f42488639046a003446f84830bb7236c35c88dc8907124434882038b160af416782d5090615ac10186e90bb61b645ac803711c22d64a5448e196c23a5a2decf911e063dbc75885a1099616f494048df9d6e2d647ba48db9ef22d6475d43f18b8e019c12883fb07e218620d1c0b103461f5246bc573079520761be881c91730df48ef46d99eb21b6478e46158b064b4c30a45c78b8e22e2466d187002d22e645c8618918f509c00b48bb82c6005a45cc3311172509c1a748b9867e005a45bc46f17851ef6007801b0f7922ae5088a86913b12a472e4899868a1d72447cabd1599223657994d689f3167c3db40ff81fe13e2440cf911d6208f47a7485b847a3aa20b5c1e102d6035a3dfcb6905d10f9e1f389648f6f15d442d85be8ebb175c36b46af997e29b42308ce08bdb1efc3db416d8e7205b22f2c75d0d5d008e13b80228a0f179428345c38e76543a1ccc1cf07310a562f6829486630cc42e1420384062322435c00d242e27b241cc00d242e24e2400d2170c290e6e1cd88fe8cf31c9433c47fda3c2244a3fcc4c7116d0966254825882db11840b640058afa00123e3c9951e8d0ace0d88455056618423dfc32518691ef61f486ea853f499c4b7407980f20a7a3ddc1871b950a5614a94208f4b01ac3cac06500551e3e8aa820a818b053c06240ff81fe2ef42768aa081ff13ac07f47198e32118c22f8cd28e3332d42308c9c826704cc636442194922d021e3c4210e322d1a1c2c3c707091dae80c86b9203911fe3958c9b14b6118465944178042041423f8416819f423c9f380ce8e371c6c277872b8e56118c22f8cd08e5729e422e8a648e371c6c231845f19891c6e539845d14c1108628c85231915038e72e8f951d623e440718f0280fb108403e46ab89ae12d435544d789ae138238cc51716851c3e1a285c68dd7184422c46e99c6e395c4078e5a8c3b0f7c2d4861c8dbb3dd47318fa516da3d0236cceab1eda395ca4c8f388a23184428884548d5f0034984851080e301c4350c06f002d1a56678846119a9053e0a78a6b08be32f2345c5f9052d1a166a38b6d1a5d19ce29584d0866f0cdc29f464b8d721a0a17cc4d305f1192671e8643830e36d2067c45508a6033c86b41ad839e07240d646318bf24232308c0cb1209181e951820a855b071c15645078ce6141a2fac46118f517ae64b8caf08c2296228fc5eb0a42147c5d545eb9636147458745e98b72190a2ecc09d01b1171e1a380168b870ccc00b45c18a96181a2d5c65f0545022e04585aa862b265c1918315166d16c67aa8f491d4e0a2c6e545ad8c0a1a222c2c5ad0b0a) (ReplayFast.packedGroup 6 0xaec5ff43cb8d4217c21dfc6ff0aee177c228885d04b742143dc866104b50d362ca831b84964372027c2d305a2399c17082cb0572013c56b831b069a0f2c25783be87970f2c12588bf25890f2e15c82cb06360d340278ad705a60b4473382e105760f2c7cd802287972b5c7338e451c8e3924218849b17e90efe37f8023194a392c21d8e44869b0b4416982b9009e0b2c15d8e6705c21bfc1a64365894e399a1a6c31b1c862b5c7348e670aee39bc218845110ca1fc42538ad71cd239bc2188e670aee0f2a027c49105c20b4c1688e6705960ae418d804f1ca10c6e2f986cd273d0c1e2f880ae85f3092c00b42e185960b4472a42bb85a20b2c72a824b05a60b4473382811b1a437c86e80051cc506b672a82771c81018e0d6806284f30c6c10e823e84531c4433a42018ab650ac118404f8046390200dc2350545001600d8e570ada129c002858f1cca013c43f87f1079610c472e404f800a163c73286b90036395c253856d0451001635c801b1cae129c71b92810fd61d4c26c80051c79006e2a785951c6e006c11e82391ca6193c71e401b8b1a39942c88e670d72397431e85b30ca6006c659845b174d006e1eb85911cce1634732801b1cba1ae42ab8551086a18f421c841f1cc215046c68e5b10a24b1404290cf1042397c01584fd092e039c1f7401b87aa1644733858d1cca154400c801b1cb20fa472e8415083e396a00dc01b009e1ae42a9856d0b3e002c9978e5f10a2449c3a882f8800b001471b8039079219ec77592810fe61e6c9b68e53048e09e2002c3c90b6619ec00282bf05721ae472a86d70572091400b82bf24f2016410083fb07564f9c18382a902422cf2002c3c90d7219ec7288eeb000a0bac8a142798792005c2d9867b00de38dc01c92810fe61e6c9b68e5304063994731801702a2399c2bb805904f2395c1fa8e591cba167c1b2863d0d7216ec42c885710aa20d4433886109ee170472f8e61096a122c94e8e5084f338dc94087f30f3609e48568d8c84f34a0400b80390fe61e6c9b68e5302ca057c0378d0700761f52114d29d0416394437f82bf1ca903de07884391f2103c607b8daf009a2b5c24882bb1c560b846f3866504f229a471a83cf0aee07f41df93910452135441388211b6e03c443b82eb093e17f412287ed0a990b8607b8daf05c209e40268a691c6a1bfc1a642e185c20f3e1fa8e1a869b0afc70342e1857638ac07b8daf15ae124402683c91c2609e48ba8a691b3238d407785770cbe13541a68472857703dc6d78edb04f338c421a8e2681ef16b471384351c6203dc715812f879e119207bce27086a38c407b81131c6903de07b8d99040e16b42fb83f309fa4ccc13c8829107d03de1fa8e1b0096201c71384351c62130c8ba85ad079e03dc6f38e2b0a9e38d445e8497090a08a49c880f11b6e20ac175805904621e6c11a842a81ef081c1608e0704fa16b471384351c6215442a9855705820aec7038e350dfe0b8407b8e2b1bee389c21a8e310376119c457812f0a523024609846f181d22bea1386bd102d0b86306841126aa0b844e185291311022604486110829121626984d51c5612f48948553090920a62bd88288ccb198433288ae917b081c93648af9c6a12ec71548758af608522d6c5ad083e3e422d6c8752081127e24b94ac87e715dc32f849f07e620ac410879b10ee16b441f48298f2e219c3cc80350cbe20a43794875883e3e223fec0710ff90f960ef83e4865f01bc1974117827a045a1c8c62d072107d61e481f48e470f2434742b3840a0aca288c03b0a21192e2b8864a834b02f40d247038966195a2e4c3930e6e1a7c39145af934609a20fbc7f321d21e6c7528f4303ee37222a3c1d703b2076c50b4501802e01ac0328afe895b12b43a0873b196912b6636873918e10dbe91b85af24a1095e1728cc92575060692d8cf3241e45ca095c5750c7a10e48458180819b00ec9f640998162066416282d70132140445782d1034e0b74095812d15ae447c4bc84ad18c2320c604836f04ad02669698199033e048c04c82c505ae003412280cc8257069c8f18618823b12cc30c40cd823a067c0cc92d3008604ac06688d10d1512b62a3870311c1095e78d8f591ed23d8c256825686070c0c4c040cda0b603342e4850e8cc74b4c331483784a2005a409c74922dd1d7e3af81e6899b070426684988fdb16648964047808e4fb23afc06f10250a56229829508a91d764928f46891b05f424643c192aa3fcc1e08df081f708c42ad80fa831b06344bf421984320992379c65f270912ce2ea88c6896312cc25846c5848e005a2c3c58709091a8e11e8c4e8cf3061c049418b894a062c08745c18c7a15bc37e84350b824dca327c331270119164c6829c8c7f093486f45f1906e00420b9d09b021d045e08b81728bd3078406b45079cda1094734447d84a6005a23cc235002d064e0de80d503250cde118923683770cdc0dd4469a42e11e2233c6f319721a8a049c093150201bc5138467165623c423e8093150211a458f8507165a0c8c2f8447d88fa3d3a283c09329be2a0223ec47d0126461c540447d862611f43a28b2c88fb024c5408b2f00de289c2348b1f03c2119c595948f0fc221bc59084630bfe17a42f844698126512454043ff87fe11c2233c093284e2a021f2c32107510f163ae80168127024c59384ef017e)) (q (ReplayFast.packedGroup 6 0x19dc5c3893d053e19e2073d2d3009e0154064808b12c200bc11a801702a2531435c84ab00de021c07382b7170e061c087876f105e13ea073d36f06a243a475282391ded02cea638f40804f08e413f802680ab022c75d80551f49018e064808b12c200bc0278235002e05442ed80b300c63e947cb93671105018e11c8f0d00c63c12059ceb71d763acc031c6b90601013e064804f006a0432027d2d30166022c0d18b87046a005c03794c5010e03240b288bb1d6e0854926804f12c2018c0c388930125013e01d808b019208d400b806f001a0544032802b01ce08ec02788d8847708d400b808b298a059495f8538842b08d42b787fd1d710436969810d0166022c0d18b87046a005c03794c5010e08e411d82150ffa0a4211dc27d249a3e8a10ac10d0472022c0d18b87019208d400b8151042a1e443cc87510ee61fc40c5864d047601041fa859109820f647bf8f8926e2533a11dc0c9011623642549280821b4b4c059808b03462e1c11a801700de531404380c91d2e3c2401a8575047608543cc8773021a03b415e8ef6847709f49268f0a821b03240458e97006a08d400b94c5117605440c58111021a19342548649257e3bf2059c08b046a005ca628347011608d400b94c502ca14e40598729046a2332059c29d039e022c0d18b87016627dc11d859109821a62059d2d3053a022ca628235002e068c5c3806f010e22ec006823b0082164426080b30d3108ee0458235002e032446c84a9099605445c5821f01ce061c2fc803b12c1068e04582cf2989032611a808b298a22ec4c58e628117000c0454005800a398a045c08b046a005c06493e50c8903261b78235220208d400b81ed007e08d400b808b01921c5c34540c986c21f1c01f8235002e022c032823b034601bc00688890192097c292896d167908ee969806f001a05740b0811912fa268c34541a3846a005c93c910106c1022e11a9101046a0c6c162801700060dbc1b092790f8e00fc05a85530dae25b40458b3d03c61c5c1ab408ba5a608d4001836506de00fc89280b506c20c6c162823b11823bac4b686d7002e49e42a9806f055e0aa49aa808b09a2133c2478143034508ee775896d0dae08d400b92790f8e01bc0f38b3d06a20aa41c18255073e24fc4a580050476190c18a439f88362f445f78a4521f230521c1c94908361e9a18dc235002e000c1b7836124f21f1c01f80b50aa24494037827b013205740b081230dae25b418d89490e950d8616b82bf04f708d400b815106c209ea1b7c2350abd0d9611a803f116a02d2002c0051ccd0d4e96987d4869b078c29242e785ce000c1714295a4a2242c14a412b825647c4980431ba5a616ba170c09b16f10b2e11487068577319c64185ff18fd0ae65378a6b0bfe2952045c08b176a313422b8c2c854f3e442cf8f7c852315ec2ba8fa284db496c8b9425ba112466a126c5ed111e2bba121c4eb255507f62a38a29115507ee076825882fb1d044c340b38ac222cc136850f053a073c33640a78c221152027c4a91715008e0ed930e8007092c00b816502be01bc0a8804f05a64a6c1259101107a00fc00182cb05720b440ff80a700463bac3ea83f105fe021c5c5806501ce00aa053c16502be092c01f91012536013c00182b905a60b441a3806f02a211a401186dd0faa269c34640a380e201d2011c6851a6d005600b81650a7d000e12591010496005401182d305a2399c16582b9009e39cc73d8e951d0e20f433086b9296e4a748758877000600cc3dc82a71b361fdc1a88e4f0d964372027c03f078500560278015049a16242598802802b013c2c482d10d8e1b3c00a82031a0e2002047c4a7073d013e01182d11cc9008e16982d11cce0b8437f81fd0046013c25385770d12456c1dc404f85a2013c6c6402380460b440278d9105a6399c17082b91b1e028c0be8d8a80c34484485881f0831008e05982d305a2399c17082bb05960ae4198802300c23a14298808f0a5e07ea047c4391cfd018616882d305960b8473386ff009e008c05382b91cd207f4059864b10ee421441092551c8a17cc04793b126663a047cd8bae80470fe40fe80b305a60b4473382e10dfe0aec2bb82b915ae1244344887b10c20184121825b00460eec228425b9c8e18f472642438c12150c2ef84391c8d05f603080b2814f06cc46780a709a22d9a030c5f315ae013416582b905a207fc047860d26660a44297836f0c6e1ef4928817d048601849f0841683fb0b4c1688e670572198472840b3809e0b4c1688e6705c21bfc15d85770bee0ae4059848903fa152c330860f1b1e39b4734886500661fc443841fd85a217dc02780b309120b4c73382e10dfe0aec2bb81fd0d1221fc43d87f110c2183c2ee8d93077239f20fec2d10166395c16982d106c907ee73483bf1c89028e051802281670fe41fa82d305a2399c059804f05c21bfc15d8e5b03f610b420f8d9483f717741de866103fa15dc85d860f0b322174431864f0ea2219c34486830c9613ac74590c31c7d02ce16882b91ca1013e1a6863f009e011416982d11cce0b8437f82bb0aee0ae41e785ad0a0e07f433081fb0106235418d80b3242e092c2a88185273e0d441c18b7d12c6305c3eb85fb0b6d07ee33086ff0aee0f5c73e8e451e620d4c12d81fb10ba21dc2da933c87af109472d43cf85a60b4473382e10dfe) (ReplayFast.packedGroup 6 0x18040598071143202c484f428f8a4e54820e2cbfd184632dc14790890e1502ce1b281c5169a02cca1382cb838a2d341b28b5109de13ac5448b4b16aa51245a0951b0a2a149c19c86e3169d07168728365038a2a242788b4b16aa0b2c049436596a6537c23c8b5306ca0d14587436596a62c3c2eb94df15121d1457d8b4d09da4e6c5a5433986722a240378a2b03c2024c30088b88673077c19280930c022072165c1bb16920b2c5a89217284e504488a95210e9228ac0fe8a891682071c28a85270e1602ec1c7873b06fa2d3c3ef87e30fb61f7437191dd0f461f6443e87090cf620545a983250672052c30f86570b661754587824104fe05aa19cc81516a6145434d869f09ca2cd423684b50dce11a4a078b3a859706ec5a490e516820714544860103be0df400f8a2b0a12145429391dd169d084639c8211110a0b2c36088970e3a521a108c73910da225410841c5838a537c5a941c5968207141918073161d07160378a2b038a06ec5a441c583c202ec0e2870521721574389876116a620348fe8786838b111c069942706c906a60e281a883d707ac0a08338877b1ae401a878d25b21e5c2a4886725790ede632826715950e26358822a86a7006423540e782c2039a185c1ab0f7d0c2684e851285772d5c1dc41e5833a079404192448027298c00992fc856b1bb42e442978dda434a149c6ed109909f6376878484f71bb43c541c38dda070a0cfc6ed0ea9066637688a082971bb4425413f827e24bc755413f807200d472b40438616010a061c6b9027d02a61228eb080870274049402d81f2010c03785a9005a06640cf80a90186052c0e9427580de198a066c0710199089ea57806f044d079e200872703cd009601284e083cf1c9413e41e3813e024a0b9c57307a1059e038809882030404898415f8d7604fe2be93b321d61fac2a48852822f3b3c6d184391da903ee765843f1da903260f094ea8113048c0f18089019203cc0f340c98112509c63181e3120205cc30c813f027a050c0af925b00e61ab497e806b0462298c26682752989022607d808902be079a044c0fb056e057c0b3806f01f60d0ca1381e3120205cc30c800d00ca01ac1fc83f5019223ac1a991ad24b633cc39087270a9e15442a98231187a038c01381170906016c044805682cf03ec0af81e70ce6059a0f3c1e300de019403583530699059e03780fb284e0cfc77583130c320614006836d056e171c15d82b903c20e843f1876902be019403580c9016e037406b8439108503eea138c6303c624040b9925b02ce185c039871705d20b94032806b03a20e2415a80fb0aa60a4c4b694c522e60c245da417382e64a6c0f1890100060b6415f925b18c601cc56b914304f625b47758bb482e7509c0f1806f21f62404001816700e6079c3af9143253607442af8091052e009c0b9439f873e0c4c1de8ab7076e439460f83170642306c0e58b7e873f0e7c8728c1e873f0edc0388a47077a2adc0ee839f07421f7443e87e30ed21e041df83c30a2a53ca1e1c3c3166201c4523891918410f0e1db874503d2227c88a8c2f184230a42f18c2a877f0ef455b83b700e2291c0ee8c6329e62cc428a81931842027406b439f873e2f3a1ded4df076d0eee11a80be876f0eec1db9411183d0ede0388a47076e30b41dd9427077a2ada1dbc0bb076e117c61043b780e20eec5e78749185a1cfc52385e7076d0eee61690e5183e0eec1928323156e01cc5bf43bb984230ac8728c1f00e2291c30587e30ed2118c1dd43bd89de30940dd8c26877701c452384db179d0ede8d68b30873f0df461743838c561d2438140558b6601521bac09303b6076451e436f95562ff41db8a3e86cb28ac5a4846116a10d8696983ca81574b4c05540fba5a603ea1abd2d30ef10c6e96989a2815b4b4c0564101a5a6040218ad2d32431021e969808680ff4b4c03f4307a5a61f320e9d2d303a50a7e969866e84fb490c23b94d284770a8433d810705cd08e62218949012508561ba821483cf048c0f342158126260c46e41a3a0da11d4a6641738dae25b45e38ba9173a2f2c5c085a3147505963d2847882434b4c2f89244821b07640ed8acb00de293a073d2d3134619c2064d2d303c61f4a059c4ef1511022e0a0812080fb51546374063868a2bf2027c43b2639009e04594cf00aa018c7d18027011610e40278960804f009c02a806301163adca5080c900fa2364254931c815f01bc2308a3e80fb015411a83f51efe009c045806329423adc78480c9002e533c329806f00fa28fc2308bfa80fb0a4401a83e126361ffa031d2d3011601540318f75299e08d400b94c500820fd47bf80271e423c240af816500de1f544b0807d11f63e22031c08b298a08d400b806f0792080a02ac2350116005ca6281652682022c02780270c3640ac4b094cf0ca618f421c8bfa809f4b4c01d8235002e01bc04583072989009e969808b004e00ec11a8017298a01bc04380ae804f4b4c0458235002e5314064804f00aa12ac037808702a2258401780271d6e018c05982b7170e061c0b986f881673d0444390e880c7022c0138eb712c208d400b80c9009e0154255815100c63e8c08680b2804f03240458961005e08d400b804f00aa12ac0a886b90ae2039c031861b021a009c752929d01da4aca086c08b298a0cc44b080c9046a005c0b288bb056e)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4416280031e7a3d3c20e93871e05012e16e802d809e3e4401686bf0d723d3c16a8f94805b01ec063804f009600b47c888071f2a055490d84bd1f1a197c15183f5054d055603d80c7100e3e549b18f8f0bee013c025802d1d623e442ba8d3d02aa3ac46ea8031009e012c1098f9082ab1e5c3c988670ea641bc2a085bf0df61bdc0f140c780f6013c025802d1d623e442ba80c71f2a1ae40aa8f3d253a21e43a9818da65e0fd47be4155809e3e440638f950d723e4c025802d1d620b047af92050dfe181c21540c7900e01ee0168f6f1d62013c5ac804b846a22ec440402d9d6200b47b78af3094212547c78f8d03fa00b45798f6f092a3e34974866b009e124497782d515f900b6248804b005a3e3c2518a631f2900b60aa8f8d009e031c44084911d624d8c09788330aa613d447984fd00f6069c01680b080f73e0c7c98dd500ae4c0403d819682ab125c4038f94818f013c7c882d51f2a0b3438786b909463d7c7c793631f26481495c404f809e3e340aa84950926031c7b74155809e3e34758853d1e9e05547ca865f0afe1af4343887f07f21fc49408f6e82ab3ac40278f8d05923cf41fc8f6f031a0fdc7be40c7a5923e3a027ceb1018e3e3c0aa8f930a7a3d3c0278f9509461af437e820b10fe1fc410b80392615013e0638f8f009e128410b404f9d6205547c980c71f1e0b6c7af9205009e085a0aac155018f08540638071044e3e547588f4f001a4d8c7b7803915e6160c5ac83dd111a4d744af865b0eb2169c4644227a6c6080a063c215018e4b247588f6f00722bcc7c98f9525021fcc3cd86db059a3d7a063c0c7042f0fe47b740c7842a3e5475884b901f20f2425382170e46269c063802d09d1085e0c7931d046a257c3e082f5002e00f42d388a9065d08567588215100e07f47b742158cd612e497784b3078507f65528f831f26177439184bf09fa47a43f487f5080e01dc03d82271ba907e67588f6f134e1f04a6141e38b36167414b41cd858e04440768f3c82bf005c0c8824b1e063d3c20e815e80a722040298e5c82bf0b1479e40019ede073472e857316b23ac40018f4f02be3e541638f3d01da2e2c0a880170322000478141cd9ede15cc1e88b590fde3ac443382c505ba3cf47ca866100064c147a741b782e61ae488d40539d623dbc9c48f9080033cf410d8313046a014c1298eb107f20bb407681071ede24543c887990f3a1ee43b982a50a9207e42de81570001014e1278f910b660c4c10d82531e7a0bb411a805302ae1afc19587c50f961e743b980011195014e1228f0304963d3c79e824f1f2208d417681070b7a055c35f83f506563df402987c4832301c489b418da722454c94041899046487c0b9417f8e4e071ca354155aa4218620a3c09d03c5042608e8f54811b05bc0db40238d2e01c404681fd222a079c0dd811d24b6439429f85390e4e1c9425b84c509ca427488881cd0212008c0aa817f06d2051c05989251ca602c43dd4147a666051a0bfc69106120b7a0aac2bd06ce0852011c1090a7e1c9c29c84b722224274872925b00e202340fe811d00460d3c11a892101620632084c36d059e008e29c84b70a7e1c9c27281312222427439a90e524b601c404681fd0cf644540f381bb023a134c24881550166249408483f3004631b45278133076e0a6a011c023196a32741b98a5c82ab137c0dc81550499051e22081b9049a0c7c285845d0c0610f480d408d80e20234001912a811b0b642c9819107d6079c0dd811d02fe10440a3808c82ff0b1c2c981ff03220fac1f681890a7214ac348856b0abe085c0bf4189858e07f408e84d309223d7479b8f591ece4d243f48821254e06247b041fd898214e2046c5ef011a104c7198c4703a505fe10a817f056209843868bb8828f0b740c885390982496c34b8849028e000c30b82d921fa0fac1f681bb023a000c16c859303fe02c42af88e502fe07f430689490a163d1a0fec6e90eb9064626b8189896e14e20aac621142a02ec0fe81890a1504265658ae706f22b82011c32500461f7443e86b506fe055428d81090acd05560f381bb192e0c9401187e30ed2075c0388a590bd642e2084c49109a6439425681e707e619f419280230fba21f43f187d90f021f6c1c7941b032246a43d486e3247e04242398825100a42a40aa86b7060a112c0a543f3830a31bc65b88470dde1f8c3ee87810fb221f4658851b0322506c2b386e30212197c840877e83cf149c0f343658e7e1cec678436384fe3aba0e2c4ab03161c043c740f1887203c208ec61906c60714101858d023a0d920e2c11d0c3253e4a90911529f61cc431481c7038a23ec906944f0a0a13920e2c3630c3244540f480b1023a0fcc4b6881329f6509c36b912b06ca16342c7840508fa31bc52d8c9b043607121f9c58b023a0d9430c43f191da1d2a09cc13909e50fbe44593a687af02cc09985eb0f521c6452e40e1870a1c6c1d680e108c21f9a1cbd25b01610e161cb838515da117c50f41ab83564ea21e7c31b0c6107de7bb8e571e723aaca638dce827f0d4409f839d0caa172c83481f707a509e631287a104f10a0e04d828321ea1ec21e5ce0d01650f0e36486c30c290efe26e8cc084c7148c4c886ee844b0874448871d0449023e330808e82ff08540bf89f70ad6098c8f743658e92485c006898f0ca50ce631c86191556) (ReplayFast.packedGroup 6 0x382008c015003a00b4261807102520fd425e8041017a01d4008801909c6038480b40198086047400e83f9002a00b426388b107ea01c425e8041017a006402c806509c625cc0708bcb203a1bf480d4043802a01c408e802d0986131c00e83f91162026432994e300f6406c03d8cb30336405a016c3f51caa00741fc801500e200b402482e909821aaca90951b01c100b600e83f9023a00540388043005a02a403986530d560382054c3f90086005445884c12a36005a021ce55220201c400e83f9023a01cc32994e3160601ec0ab8fd0803b047400a8041017a0fe41fa83d5018e010c001801d00e6194ca7180a91caa033c0728f47009e055c58140cf87f2010c00188ad008202f43088015023a0fe41fa83d5018e010c00180a9019e12ec08182e2819f010c00181cf002a04741fc83f5017a01041ea80c70152120c16388de8153131c25e86d711bd00760218003017a010400a83f507aa031c03883f9023a22b400e845912ca02a4398872f0ff100760e781c9003a0c52054c0bd08b2259431786330d220b9c32c88de80870fd4071804302b21162021c0bd002a038c00e80410c2207440e7806500e602a41fa925107f2010c013885f019e0e242ac82fd082d010e08e83f929c6194c00a807101c601cc51c8ba724b602c40218dcc81cb1154155845881c702a472a801507ea01c41fc811d24b6005c05880011eca3d9c7548f5b046a24f40ea40c7890e238c23d86ea8153005426183f5017a010405486eb0e5214da054c11f0029023e0e4951880a70474329404f9e8e1afc7b24015809e45440278071002a31dc058401587f2005494f85910dae22c42ca8551009e0fd4038805301ca03d414a847f250a1944a9094270cd2445413481a107bd01ee3958cb280a70fe400a929f0b221b5c45894e30ca63052027cad7002a010453182e8809300b480c8edd201e013c01a9404802b1c3c08e800307ea01c41fc865329c6012400b801501121c9c90080b1127a50e2024c3f907ea000c08e865300e6014c12380710082298c058818119e646b463b87270e5239542aa845301c21dac0244053a9c624f460394331561013e80c8edd047a3f42024c11b2031007600e8922805b3f4435f9018800300047ca804f0abe00260008f9500a60af400483f51efa00b472e8eb1006a01247c88f4f11021afca0240539e7a014c0008f9525420022029c02d1cba3ac4076804f001200047ca849109763e341fa80171efa05449c8876d2705013e0248f91001200b472e823500a63c0c0278eb1006a0fd47be807b1e7a084c0b487910ea2430c277824280f700047ca804900a64c0c027c04f15ae0022029c2451d6200b472e8035046a01247c8800907ea091c1538f4f0d7e4b62027c02d1cba00047ca800909763e340778491046a01247c883f500a602a41238575009e3d3a029c0011f2a002425d8f8d1efa13540168e5d01de12440248f911e0625d410487fb0ea2209c42884730a8a208c15e8f4e809f055c954404987f200260168e5d001201240a88157002e09447a740499ede0124758802d0b7a00047ca8e5d009e0af42b28f3c809f012475880011f2a00240168e5d1ede00dc2de8f4f009e426408892c301da3e3479e82c31ebe062c7c784b709160fdc91d8b590a62257a027c7ef2501012694d8009805a39747b780370b7a00047ca8f9102e61fcc3ba800900063d3c0ab81cc801300b42de8f6f1cba3ac40048f3d0aca0eec5ac4009805a014c00082bd1f2900060278235002e01bc0a8804900123dbc0008eb10afe00b472e84ab043e0614058820303f1013e0048f6f005a397400085631d6101260048f6f00023ac40168e5d09562d640168e5d1e9e000475884ab0d7a113479e82050012014c33d823512be005c02c8531072a07ac045853480130004024800907f22202004c02d1cba0004758803500923d3c0ab857f0d7a0c047c6867b05ca0a842558d3d0f1a0cb495487910f321e5c00480eb01d242143b988670f92043c1058687065614340ed86ef0a96197417587df0fc6095c3e181c31e3e0bec144825c8093000401680490cf60fe412380e280930004758857f005a397401a867b00923cf415b8f5f07f20cc400b8f9102a21ae40718301038a2b0c7c6899f1f1d01260168e5d01da013c3b9887f25aa0122027c02d1cba000475884ab017e4e0a000c0011e0600b472e80031e9e055c35e84ab048a013c7b783ab0afa2db410f84b122ba0bac79e87f3057e1d6c7af837f0651013e000938d1e0500060168e5d00063d3c0ab86bd0956086c00080371ede0fe47c88027051a168479e82bf1ebe07147c78edb0b563e32000c21b00024a6c0134001805a39740018f4f02ae1af43a38f3d057e3d7c0e28f8f0956013c08792c3030e3e346ea8edb1ede00047c883a5174a3e4a027c02d1cba000c7a786bd0ede42643a987ef096217347b7804987f23e42016c02d05ba0122025c24b117501260278f911f2a1ae40258f930ade00b402481ff05ae0b147af8f3d0dfe1984341887710fe21e484287f10ea601ec0b38dd524aa3c7c0478017023205840ae831b0f29023e11a818c80f73e540278f91009600b47b78af311ae057c13a89a6809f00b416e82d100e20fe47ca8f4f01320b147b786bd1baa023c79e404b805a012c127840e8097012c7ca802d0b1e)) (q (ReplayFast.packedGroup 6 0x46c5d9800f1776537c2758096801f537c87281ed0286046c41c809702a60c4c5c48617247650ac3598693213a003c09286810261054e0a986a1147243945cd8bc902362ecc290837f27ee1f8c3c082e10329054e3508a3903b243945cd8bc902362ecc290867f02a62f041bf873b03da041c30b8313093a1b945c88183060e02dc8cc8b7882a70dfc39d86e30ba6127408383130c2d046e08d815324b62c5a0a9d0e517361a8451c81d90c3207047cf8527174e2f245e0837f02321ea421692588237046c5d3411982321bba0a3cba30646328a0a2c727230d007e044801e80d301a494b413183a6245c24640299ffa1b5c04b401b8af652f200cc01b156200a460380191816006c5588c7d0d2e226400d801680530064853401b8036301ca6f8c15003250da00dd44917da305c044809300de290ca8d81310a4e23a200cc153156201bc52180890126006460381e7182e30448728bed02621ea200cc153156200648f285150e9a01bc5218089012607640f6833f0c26322460b861717c20db42b481070dca00a460a91bb0c8d00660a98ab10032537c60a401997da054c55880890126305c37787e30f021f6c3e787dd10fa051400c83130632051a00cc153156207b45f6801b0112024c60b86ef0fc61e043ed87cf0fba21f40a2806f1486076429087330cfe00646088183060e1c2437887df110a050c11485b3228a01cc5bc8027073624320a9c15324b6301ca198c6302a7024c0eb8c1721ca2fb439986ef0fc61e040a98c0709e230543a29181148614840498131282d054e0a986ef0fc61f643d4851b23ba46a42168bfa82a7079c6084147a81e2f5a0a2c093182e14845f6873b0e66076c5f0838d0dca00a41ac823b0e1104c60a3809b17f50486581826f1565034640b80d0823f206460485ff17e9046e08d85152751046e090851502362c6c28b811f1629046e09085150a46146408d94f30a2a025ca8d84ef1545048628f8b110a462eda08fd51b14fe53cc27e811f09de025a08fcb1303ce2c5208dcbc503ce2efa08cc83b235104463548697066a497a086c52327ee0dfc90541038d420482072c54f01c900760fa801c81ff1d041b240138976004a007c00f06a503d60eb810c81df1d041f240eb83b2064a034c14100d103962ad83e681a7080434c4079a4a240b403c40a1828e29140508a3081a3239c5fe409797522dec04b80d3170250445e38bcb0c021a8451d81f30e9a027c231861901ca2c64044853b15422ed40ee816d175a034431b81bb053e227c5de88b72099039604b94110c321a8451d8bc708c62dec04f8bcb0c0206140588e2881a7025c3a680d3230228ea069c09701a650445e340d39796025c069863916f61d345d480e508c62c648be83871725025e5d48b9d012e03ac0448aa103be2f2c0778bc724b62ed407a837d16f503d62ff851d09ce522a077cba9012e2f1c23180711475025e04b921d1631025e5bd8b9d1796485c51d8ba903c2170c3ee887d0f5e1f8c405878101361ea41bd860504c6148c14291df0a66049c04b878d0dc21b7c22f8791294e1fd41f1844481d72f2c58c80f500de2f1c5e58b9d16320dfc0ed80ef1752148c2ff80ea81eb2f1c07a8b9c81df2e7407780f59476473c5d440ef973a0dfc37787dd10fa14245d485e308ba2f0c5d68527037603fa075c4e7233902360758ae7011a0ce457140eb81d6496c56e40eb98c603bc872801f153202345718ae50b7203ac55540ef95ce19fc6318ae4803f007c27f8aca803f02345718ae7155618041be80711432007c56d81bb18c6496c38f40eb95ca2b9c0468ae30c022b2c836837d042103960c28601013648f2046d41100a617442ea921714322b2c572906d0e7e03945708aab0e9254848d68515011a02ca072c5b3242e28640f08ae5261e1f7443e87df110a2aac9d6828f01662b741bd95210a2a2b9c211867f045103561fc80cf819e01c408e86530002038ca8d80d50082044c8b9896d07ea01cc2a78cb314b62ea42308027193649448d940d5819e546c04480b3225601c400080e3098613042938c5712da32c40988a5b18de32dc18280d50f51033e038800d023a194c00080e30082005c1fa80cf15ae091403380e521ca496c35580ef01d60382077cf551ea618f41d640eb924a051414a86eb12ee1cbc0bd894881cb0e5c56b40cf80e20fd4020800d023a194c00080e308fa016406780e512da32cc52d846119361444984818101d320c48d640e5a1ca02440208591257e09b429b81bf231e1ca422983d6819f005c11a83f5023a00040678ea71eaa3d4c6e5938f1e95033e038847d21ca086c00b811d0ca6038c492879f019e25b46598ae518de308c31180e514b6077412d889081cb224c5fe40cf8082201c53480cf0a7214dc161817e81c70fe413840cf888606cc16540c797fa2fdc2758bf4817b01c405840a98d4202c204cc573031101d60f081dd15a9012639682c10619010e2e28310805b314400680a6804b0d5c4be401d82a6369c0178e3a80371cfc39e8bec80331cec40d82f6802b0d141d94011a7ce08b422c40098022000c00e83f9023a0054038865329c6002492d80b1127a3002008c01507f24e6c00a802d0986548400e83f9002a00b426384c311620fd403884bd092204a40088019201e407480a90190b3e197c00d4019804a) (ReplayFast.packedGroup 6 0x1dec632419781362f9a0cacc6d0e7a537c637419388c600020c6c695023d056609181588317076414140af88ba02ba092d4731189028605080b317fa026c09240819cc602040004189835602f2071cf7908763e82006c00d01c501c603893c480f701c403d4025801a0092050c0710141011e0388046830f01c40f2410180e204020c1c07106e90606038836e82ff01c41c2417b80e20ae2045c00d01150596006816482ef00344be417580e24d720b6c0710d5d05ae038872a826701c4099414f80e2053a0b4c00d12ad057e03888d482b300343b840df801a037a0aac071143d054e0388a32828f01c4509414580e2293209fc07114cd04c60388a22824f01c4537412580e2296a08fc07114f9046e0388a78823301c453d411580e2293a086c07114ed040e0388a5281f701c452e400d80e20032079c4f1008503be7f6863d1fdd03ae301804280bf25b436b805e81cf06d406740e585b6172a071c03d01cd0386a13805d002d02b605682e8819704744d540c9868e038a062c6d72736298a00dc57f003502de7ff8fe7084a3fc2056c2e51992247c1ae40a39d723e9c7d183bd1cc901863a893de809b16540269059009a01c41cb404d809a02b405180710002000c1fc86d712da23ec329872b019d013605688fb058e0b7416c80ad009a0fd4260947b00c208e2026c0ad0b2a01341ec40ad87f2000c067811d00ad028e2ca804d03fe028c3e88ad707ea114c22a81b10566032c34884808147028c56b408f8a6e023c29c40a38b2a4e1c03880012202000c1fc804d11f6194c872939b24b601cc06780a314d225b406880a11bb9028e05880a3015a06e2058c0b1087210dc7fc40b19bf210d46fa40ad942a118c49240a781f6368a051c5370a721c9ca3b409d8966008204ac1dd0129021e04e8af5015a33846718737014e2d940388a6b2892021a04ec0a300e2003c04e90e518fd021e63f837f0162021c98f81bd235d021e0538b6500e2021a058c0a701622d92056d4df0146003c0388af5013a513463f40a3803202b41a280b7018a072c46980a319c503161a580ac816f537c056c0ad15ea00646718ce127fe31fc19280a380e229ac63f870b0fc61da40538b6503b2228c0de80a2815b02b41a48c7e815b338c0538b65015a02c62918042815b338c0388a6b00321c2c3f1878119c2029c5b283810e6e026c09380eb235d028e0518042814f029c0448af4814f49d463f8ce303d201c453581dd00860064053837d103205d492c852919bd029e93a8c7f02a2338457a832500e22bd467084ef19b206ec062807114d62bd467084ef19b206ec65e80bb0e7e02c4064409d813a2d94535832103c2338c39d83a90fc61da43ec80ad197a029c0de80b9073e338c0f48cf30a72423c66f851507fa469a053c32114d6338c39d80b702d502760218a6b013a029a05bca6b0163006404f8042815b078485c845f0085021e0438a6a814f0c8453581e1014e1d9c3f083a106f6301a053ca6b03c202541cf85e9017632f492880b7046a21ac0dd80e507d233642778ce129e6145408a81c7014e317c1b891eb2412460a053c74f066d028e04e810c812b02e406b4087813a010a037c123069901b62d09220808701c4000806d14aa32842308c930376010c0378343068a1c7a037c00100e229540368ca108c2324c02189bf00de175c63193e529e60254233840b0a5901be038800100da29546508461192606ec02180730e3d01b6021805d823a492202dc4612171010e280805d00a6017402d921714aa01b4649942717460234381862d073e189c4df85b3008609e4620853f072a0ab2036c38300bb016c8c3805b1746328c0468ca109de327c02e81bb19250176133918114a9016e3a488c31942328c5d1874d18ce0174193805b011a1f8443784ef193e32840dd8c930c42047ca42405d994a3284633814700de2954461935b19261c9c651873f03c20ea43f0886f0fbe22143f2838f011202cc1bf80012a3614549128c9f0d3a1b0402e81ef0c81017631d86f503310046358822b00ba004202fc027012d00ae3ba84a9021d008603880210056093c12885d70b9e02c492d93a9034e0c2a015c0170042017c1fb811d07f201c40448103248a179404185e10d1e00aa02fc03b00e2169c02c8249014602240f6805f0159016e077817d011a0224059402ba1ca00ac0d1814520d900ae87294df0681008687283f7023a01c400683f90b6601b400b808900d601940f6918729be1cd439287290e2a00840158087014e0c4c0b183310a62016c4d38269016640ac07a8be7179a2f545bb821d0ead016e189800d116600ac9288c730532015c1e5800101ea016c09983a90fbe1e8c120826b02a20abc0d280f3113a3bac09f931d03ed029e036801700d607b40328071001a008438b802a810f000c38b402180da005c8c387290e4e1cd4a6f81ed00d6022487283f7023a01c400683f90b66008437580a7010e081c4d38001034602cc02d8133048203d40bb40a78042005c2d3839500be0f3a043c9a70346000470780872056006451f846117e501b687283f7023a01c400683f9046a093c124825100da175c039811b0042269c04685b100021a94a00871f01c203f492d80a7081a0c9405983fd1962046465b411b80e608d487283af0b62269c49b400f802e003c0448b16801f))) (q (q (ReplayFast.packedGroup 6 0x21a01bc0cf023a001c2d6804701ed00ce07088e68063376421a8000805310e400040219bae376c02e8dd0802303849e7400780423ddc00383f51f01001e0108f7707f23e8c0198fa70d7200442cf8029092212f47cc865f09aa04e4279800727ba20b2014c0e107b600cc7d3800100523e7c2518043011e053a014c0211eee0fe47d1859f00663e9c35c80291d72004401b8f5523e600c40ba8ddc806f00847bb83f91f46167c0198fa70d7200a475c801111760b3403a8235127a1eda01ac70f0dad00ce01080371eed00860148eb9002200cc7d38035004212542508f991f3e19ac2018f8b013a2024407800080430384010803500523ae47d18809240d00d60198fa705aa0042019c0291d7200e400884a700663c2c01a8f55117614f411a8fa30b4206da01ac0e100663c2c25380291d7200e40294033894e03840148eb90022108405c8b588053004402581671eaa37740268f7700660b747d380350afa1af401440538132029201ac04d1eee0044253803480534ecc3f78867005100de4038010806b0b747d34029a53a0b147a140119cca004400b80291f4600dc1fa8f810b3e00d47aa80b3009a3ae201ace650022005c0148fa3006e0fd47c0823505f21b1475c8f0b006a01840298213280a13ac36940618022399400b8029046a0be415e80a280a7399400882f91d7200d43628f0b002e00a47d1803707ea3e0411a8f430426501426480610f2100de73280111eee12a404a402984a2093c1fc8f551d72014c7bb401181c2008473280111eee12a401b8499006e01cc0588003005100de039801102a2399401b809d004e02ec0018eb881773ddc25485651e8643841fd403781c200847aa8e6500223ddc254803702a23e8c404893102e61afc05887f30fde3e9c36b877510ce4a740878f43030a0afc7b3927907e102e6010880880a7038435180a4802303841fc8fa300820544732807300ca0fd4000804d1f023ae42cf8035052202cc7aa80c900a63e9c05184ab0d72009c18083311f3200440b684b52a35014e7328fa31d723e042cf80b31eaa164413690e52a360b3c0298f6700aa0fba059c0350d7e47ca058c0b1009a3dda058ce65058e3d0c0768151095203841e48b8b126202960108fa2812b399401b8017046a02547aa8c4f1d7209141278f0b01323e8a04ac017046a0f2417c8498810b061405e407d861e016a03cc36100e101d663b80bc80c73e8c7ba85ad087e463c6ed405d8cf61b5c1aa405b9e92014602681090002014402d804700820fe408e805d14d202c4067405b823a016c1fc80d5086a107c7f592bf086501760928439019d016e1e080d480a7164426080d280a30424028805307f2047407340538082014c8c7808502b2005a029c05b1e990146084805b07f208d402e80511fda04ac6f7805307f20474077806307461b5a031c3f5017a03a403d4051821201740238063046a01041fc83f500e6038487280c5023601ec6598c8d08be01d49288c3101e20c7409588511bda1d441f088450442014406b406387f20d6a02ec05b023a3b3406a8047022d016e20f80d4803f06140524015817e007c00a807301f9007e3688c6d17ce1d1400a8c690a6e461c631808d0166007c08a852718e207c4635401f89da010a00ac015022a06ec91d8c6507b6016c637801f011a509c0398c6d02662e5c10c844e803f007c021805b0269007e00a909d08da007c059811503ce31ac1e38c7102de506c42087830335016e00a805b0222010a02dc0150676023400f80b301ea05340858cc30cce3154150943b18e1007e6318089011a31bc92d80f2802b045403c80bb183a02e402d81e9003e07740dd91150266005403e80950ec2037202dc05b18da017403c405b816601e4031805a802b1a9c00a807880b701e46378107186631c405d8c1d0c461b8c15a876700b6032a05dcc3301761d146378c710e6a01e41c8812d18da0a1c26981bb18ca036c083cc6b03ce010c278810681b7188434f82350726045437182b5052620443e1805b089e02cc1119271003d016e08a80f500b502ee03c8391025a045409b80b301ea06ec63281330176065c06d413780f2007c29d807d00c7175c031413589e231ba096c76910e631b463881bb18ca04cc31093a317cd041e039808c812b079c6358c6d18660e4c9178c6f18e212b434f86e3029618840654079986604545cb819503ce31ac0cc808d1332077409b8107012a04b460e80790eca1d8c3e1877d026a31c463581a1022904d6917853b035e31bc39481cf232a49ba03cc199011a2e5c4cc8115186604dc0ca81e703ba31ac09680791839032e0dd8c6480f3045403c8c6500b6032c636412d872602e492d80b302de09ec13e87b50f86089204acc330332023409b8999172e0454048812d183a02543b287610f861ecc112412d832a079c0cc8115011a0774048812d0ec230cc4cc8107026e31ac1c981bb18ca02ec0cf816f02e202cc62a81e90a5604d2096c11501ae02ec03c8c64820f04dc08a81dd020e056c3bb877d03ce31ac638812d034302cc1e3816f03374d145f34199a9be31bc0cc8b96832b2e5c00b819b068e2e5c00b819b062630cc1c98c6f0d3e509c0dd8c6d032a319409985b904ca18844368869029622143a18228833703840108afd18de066604480b301ea0454a1381bb18da) (ReplayFast.packedGroup 6 0x5840bb818700fe419c213402f805e001400c82c705ba4a6c169804d023a001c00080810b02003482e857903f500be001929b12da000c94d86d700470474011400d8002001400680188057001401b8018804300340004013800a0062006c0371ee9001608e800d000a004c82a808300e1004e0c4800c800b00140b3800c800b00ac01780130006394c7ab8f49000a008415f8f35010a1022010c0050026000c08e8020805f00e4006402b8026000c16c811d129600860af894c8027047400982d9000e4a6c01a94950065004e00383132536004ca4a86d70065004e94d8313000e003402282c70f5601cc0098e55009e3d9479b8157014a15bc076939b04b2012c7ac84a5008e3d8a009c3132536003402287ab000e01cc13b8021223e004c452802a8043003402287ab000e01cc010815f0057055c0d64021858e0c0c2c2815f109d004e18983b1223e029445286bf1e410036002800d023a010c815906900260cec1a386d70daa00bc49180ad0a620a72009c007006600140218013001a41a400386bd067e49aa009c005004219540a4800d20d2129c0218151000e004c01586bd24d602241c682cd056e0d442e590e900c100ae00280210caa05240069069094e001c2bb804302a2004c02e83d30fe61fbc433929d00c20e74160838d0b9606140154021800a010ca2480050086461c006800520d240ac021800700261c9c044838d12d20d7c1fc926d00421ae41a180ab012e0e64013402f8252001c01884a70b0e1952009c00500250036002800d0027047449e400d859e0b6c08e800d013a00140289351000e1e2493686bf00650036002811d000e1e24006809d24da1afc6318032801b0274002805100e60014028811d0f12001c93686bf0586004c0a190ab114e009c0064013800a014408e8789000e49b435f838d20560b0c0d4800d004e01a412f800724da15bc16185cb0f12014411e8ea501da059412c813d020a004c32a400da9be025a002d29b005e0544103803f009a000c039811d00ca157c02f80b50dae25b441e9143045e0bac0458141160226340068eeb000a014c15f86dd00ae458c0768f7904b23d5a02bc0a11b91014e06082eb05fe252c4a482e7043e0f4412a82a1055210bc3f98b3d0eb63da40c5832922ba14340a2400d80ca047400182d7001a2522017c051005e014c001811d000e1b5c4b6803280a74a6c028402f80a200bc16e8d8d023a001c14082d91ca900be0178051823a010a017c11d005e015c029402f80f6014c01781570006014400b805b046a4a6c0c8811d12da3d4c77c8deb00d901ee03d8157023a000c1da40518006014203dc053023a015e0038057013e0232029c11d0086000c0298dcb02ae002c0464053823a010c0018dcb02ae001c0298ddf0d7a0f140524053823a001c6e780430006372c2bc82c703f63722021c93d00a6001c32a807b0f12021c6cf80430122172c0ab82bb0136015e098860100ad02460438d9f00a61954003804307721fbc433807b0f1215e416d90690d7a4a741608ea48087014c0218654810f014c32a80870087129c2548042810f005c11a86550052063a03dc2cf00a6195483484a70292005c41b823501864d9a030cea504fe3722029c0530006001c00b83f907ea1b1411a93670002018403d82ef050e024413f8ead010e3a5a048cdd11b6a021ea0192ae80f70d8c6e940618002018413f8dd11b6a0bcc95740618002367c75682f11d2d014e00580d480972be4300808680870394834403987f200e2018c0eb010d00a600589a6804702c4003401598c60474003801500ba32da00ac023002a13bc0868031032632b2011c11d000e0224931804a802b318c93a8089037600540258ad902622c1c57880950e821eb438283db063248ec5624015837604740038c63002a028c011811f005201ec66a87ad0e0a0f6c18b923b18a5005693a80430206005463d80b903ba002c85c8761101a0ffc2388c8b0a5210a2011c1bb023a001c0ef832500c2014c07d813f01660f3400581e909e21ae4093852b0046038a030cc630146077c19283a90fc61da404480610e0a036464e809100160e9c29583be8173010c2fa81028167018422e8052810f0384043400f81c2003a058c0e101a1029607081208033038400c40a381c203fa04cc0e103010256070817e811f03840e0407b81c20632030c0e10e310176070881680af03840aa405381c20462025c0e11609010e0708c8e80630384676402981c233c2005c00b023a001a005c5f7006202740238043009600a46ef8057025e375c00583f51ba1012e0898030808f4afc01c4043813a03da018c031000210d420f80471f0d00c601480308073038408e80070002010c0c480bd18c6496c044817f0096014c01c905f0dfe3e92029c0e100f613c4043404b81c2001c0c6871909e205ea021c0bd008e46b439483f508a500b600083f5004225b436b811d000e014401680cf0066107c0238f891ef608f427c402181c200041fa896d0dae047400380cf0872015c21a816b1bbe37640dd812f004100e608e80378c7a001a016c04d000200dc08e80070c7a01047538ebb0d76236c36b83f51d5a167c2dd885710ce00b475a8435019d00b60708ead1d76000401c84c3010e125c759812f01f23abc016844919a100e60708ebb1c6e1bcc2558eb3096a)) (q (ReplayFast.packedGroup 5 0x1400c800b023a000c003800900621c3c005c0010022001400b81ed011200bc38b800900161afc006841b012e1874035806502ca0504480885b063605a4024836a801b1404000c073001a09440068003023a00140008018801b027400f800d00461afc0178008801b001428185a5000a006408e80070bfe165a000c009006e0002004c0091d6d002e7538009801200f40078009013a0014006811d100e006c10787910ea20274403802d0842002a006c00f013a002403a811d001a00a4971400f80120074189870f00260d0c19f800f000a004400a81530306024ca4787e30ed200cc5bb4013803a002401a80050032091c08e809d010208343c887510016313c010400b8026047438783f5000a002c0008bfd005613bc36c401d801200f408e801f013a001400c808102ae004a004c01d000a002401d811d003e08f4003809d1eea00e4a61401d823a08d4003803f000a006401d8207001211e40b1801d06260044199834710ea00543c8879901261d443f8817d0fbe1e8c3e18025004e01541fb8001047e02bc87783e11ed5009600c823504362b0c0128c0d02762f6201fc00908f20cfc01f804300823dd45808530808311e419f80050082010c1c5811d0012530c04e8062808708f400f4041991211e201fc11d08f20cfc01f803b000a00a4a61403f8012081c0bc805a801343941fc802708f2047402080090002086c03282350022001400c802b0e82022457f9187071a060c393896712f61d5a004c041046a047423c803b001200fc10d800500b201bc00090e5002200640c18aff00561d043ab832307e100fe1fc8026807708d401d8079003d00ee11a801700ca027411e82371e120c4c01d803f252e08c431a93ab02b202a201fc235002e050411a8313002e2dac054403d80e600d608e803480733dd421f8dda804b0c8c44d4015823a001c0448005003200542ff925b000a031c0dd8024806b023c003403388c61762008c11d000a00440034031816216e40474013811a004c0c98005028d009604c8b76803f016c00f8025000a4b1a012c02f1d4d007e02d83c9005e0474248807d094e128400f8fff04663b5c7fd803100ca05840ae805b079200940bb80b7063601fc4f194c28063016c08094af046a0a2c6fd401f80b61254250807d09220f24017811d05b600c400b823500ce007c76a8ff91fea4b8ca578aa520cd007e00b823505b6016c1e4801f006609cc97194af1da100ce02d842502ea03347f5401f80b615e400b82350792067400f94c30516419c1bb8aa51be5007e01e805b07923b440538da301be16a403b801e8063016c1e4802f023a0194091802502ba) (ReplayFast.packedGroup 0 0x500060cfc00040058002000c19e8016800744ac000c09d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28001 : (runProg 6 (evenMask 217) (s28001,get4 s28001 0) p28001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28001 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,Z7688,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4698,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1892,(R Z5394 u86 86),Z1892,Z1892⟩,⟨Z2768,Z6984,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3849,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1096,(R Z4905 u86 86),Z1096,Z1096⟩,⟨Z2119,Z5736,Z2119,Z2119⟩,⟨Z2986,Z7131,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z450 65),Z4116,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R Z5046 u126 126),Z1371,Z1371⟩,⟨Z2318,Z6091,Z2318,Z2318⟩,⟨Z3196,(R (R Z7312 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4444,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1520,Z5220,Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z6667,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R (R Z7537 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,Z7731,(R u65 Z28 65)⟩,⟨Z934,Z4749,Z934,Z934⟩,⟨Z1928,(R Z5474 u102 102),Z1928,Z1928⟩,⟨(R u63 Z2814 63),Z7010,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨Z1235,Z4935,Z1235,Z1235⟩,⟨(R u44 Z2147 44),(R Z5799 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),Z7199,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z496,Z4166,Z496,Z496⟩,⟨Z1411,(R (R Z5079 u86 86) u102 102),Z1411,Z1411⟩,⟨Z2367,Z6211,Z2367,Z2367⟩,⟨(R u63 Z3244 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z710,(R Z4512 u126 126),Z710,Z710⟩,⟨(R Z1627 u24 24),(R Z5277 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z6904,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3508,(R (R Z7563 u24 24) u88 88),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3741,(R Z7800 u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z996 u4 4) u24 24),(R Z4792 u86 86),(R (R Z996 u4 4) u24 24),(R (R Z996 u4 4) u24 24)⟩,⟨Z1944,(R Z5618 u102 102),Z1944,Z1944⟩,⟨(R Z2881 u24 24),(R (R Z7068 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3986 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1320 90),Z4988,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2179,(R Z5822 u126 126),Z2179,Z2179⟩,⟨Z3093,Z7219,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),(R Z4262 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1433 90),(R Z5139 u102 102),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2509 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4596 u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5304,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),Z6937,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,(R Z7605 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1064,Z4877,Z1064,Z1064⟩,⟨Z2040,(R Z5692 u126 126),Z2040,Z2040⟩,⟨(R u49 Z2921 49),(R (R Z7091 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u68 Z380 68),(R Z4046 u126 126),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u90 Z1336 90),(R Z5024 u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5850,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u63 Z3126 63),Z7246,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4310 u86 86) u126 126),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1482,(R Z5171 u126 126),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6539,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z7516 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1788 u36 36),(R Z5360 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2719 49),Z6959,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3617,Z7646,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z7695,(R u1 Z12 1)⟩,⟨Z876,Z4724,Z876,Z876⟩,⟨Z1897,(R (R Z5402 u86 86) u126 126),Z1897,Z1897⟩,⟨Z2775,Z6990,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R Z4912 u102 102),Z1141,Z1141⟩,⟨Z2131,Z5741,Z2131,Z2131⟩,⟨(R Z2990 u26 26),Z7136,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z460,(R Z4126 u86 86),Z460,Z460⟩,⟨Z1388,(R Z5057 u86 86),Z1388,Z1388⟩,⟨Z2330,(R (R Z6115 u24 24) u88 88),Z2330,Z2330⟩,⟨Z3200,(R (R Z7317 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z689,Z4464,Z689,Z689⟩,⟨(R u90 Z1532 90),Z5244,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2571 113),Z6884,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3463,(R (R Z7543 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3704,Z7742,(R u65 Z32 65)⟩,⟨Z948,Z4757,Z948,Z948⟩,⟨Z1932,Z5489,Z1932,Z1932⟩,⟨(R u127 Z2837 127),(R Z7020 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨(R u90 Z1262 90),(R Z4941 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2151 44),(R Z5804 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3051 127),(R (R Z7204 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4186 u126 126),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1417 u26 26),(R Z5083 u86 86),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨(R u112 Z2378 112),(R Z6323 u104 104),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3250 127),Z7423,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z716,Z4524,Z716,Z716⟩,⟨(R Z1631 u24 24),(R Z5283 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2632 113),Z6908,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3522,Z7567,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,Z7813,(R u65 Z69 65)⟩,⟨(R u68 Z1006 68),Z4827,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1978,Z5630,Z1978,Z1978⟩,⟨(R Z2885 u24 24),Z7076,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z5001 u126 126),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2183 u108 108),(R Z5827 u126 126),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,Z7227,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4278 u86 86) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1437,(R Z5157 u102 102),Z1437,Z1437⟩,⟨(R u49 Z2515 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R (R Z7502 u24 24) u88 88),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4604 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5311 u126 126),Z1712,Z1712⟩,⟨(R u100 Z2683 100),(R (R Z6946 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3585,(R Z7617 u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),Z3826,(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R Z1072 u86 86),Z4883,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2055 u36 36) u48 48),(R Z5719 u102 102),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u113 Z2943 113),Z7097,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4058 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1340 90),Z5030,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2241 u111 111),(R Z5856 u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3162 127),(R Z7276 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4328,Z618,Z618⟩,⟨Z1497,Z5178,Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6563,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R (R Z7521 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4652,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u100 Z1798 100),(R Z5366 u86 86),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2733 113),Z6971,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3632,(R Z7660 u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7706,(R u65 Z20 65)⟩,⟨Z887,Z4733,Z887,Z887⟩,⟨(R Z1918 u102 102),(R Z5409 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2779,Z6995,Z2779,Z2779⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1167,(R Z4920 u126 126),Z1167,Z1167⟩,⟨Z2136,(R Z5752 u126 126),Z2136,Z2136⟩,⟨(R u90 Z3001 90),Z7159,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z483 u26 26),Z4144,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,Z5066,Z1393,Z1393⟩,⟨(R Z2345 u111 111),Z6147,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3232 63),Z7332,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,Z4472,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5255,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6891,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,Z7758,(R u1 Z41 1)⟩,⟨Z967,Z4766,Z967,Z967⟩,⟨Z1936,Z5506,Z1936,Z1936⟩,⟨(R u127 Z2847 127),Z7031,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3931,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1268 90),(R Z4949 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2155,(R Z5809 u102 102),Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z512,Z4210,Z512,Z512⟩,⟨(R u90 Z1422 90),Z5095,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6354 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),Z7445,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,Z4542,Z720,Z720⟩,⟨(R Z1654 u88 88),Z5292,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2645,Z6915,Z2645,Z2645⟩,⟨Z3533,Z7578,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7842,(R u1 Z101 1)⟩,⟨(R u68 Z1016 68),Z4857,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,Z5650,Z2016,Z2016⟩,⟨(R Z2907 u88 88),(R (R Z7082 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4016 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1328 90),Z5006,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2188 u108 108),Z5835,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3118 u108 108),Z7232,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z565,(R Z4288 u86 86),Z565,Z565⟩,⟨Z1447,(R Z5162 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6439,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7506 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4618 u102 102) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),(R Z5325 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z6950 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3591,(R Z7636 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z3830,(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1082,Z4889,Z1082,Z1082⟩,⟨Z2104,(R (R Z5724 u102 102) u126 126),Z2104,Z2104⟩,⟨(R u113 Z2953 113),Z7101,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4080,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1349,(R Z5035 u126 126),Z1349,Z1349⟩,⟨(R u44 Z2258 44),(R Z5872 u126 126),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3166 127),Z7294,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4348,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5192 u126 126),Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6591,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R (R Z7525 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4668,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1817,(R (R Z5372 u86 86) u126 126),Z1817,Z1817⟩,⟨(R u113 Z2744 113),(R Z6975 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3639,Z7666,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R Z7715 u104 104),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R Z4742 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1923,(R (R Z5417 u86 86) u126 126),Z1923,Z1923⟩,⟨(R (R (R Z2803 u86 86) u102 102) u126 126),Z7001,(R (R (R Z2803 u86 86) u102 102) u126 126),(R (R (R Z2803 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z258,Z3878,Z258,Z258⟩,⟨(R Z1177 u88 88),(R Z4928 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),(R Z5793 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3012 u126 126),Z7177,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4156 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1401,Z5071,Z1401,Z1401⟩,⟨Z2357,(R (R Z6179 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3238 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,Z4492,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5261,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6898,Z2594,Z2594⟩,⟨Z3495,(R (R Z7555 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z7768,(R u1 Z45 1)⟩,⟨Z974,Z4781,Z974,Z974⟩,⟨Z1940,Z5603,Z1940,Z1940⟩,⟨Z2859,Z7040,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z3976,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1316 90),Z4980,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2169,Z5817,Z2169,Z2169⟩,⟨(R u44 Z3085 44),(R (R Z7213 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4242,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1426,Z5127,Z1426,Z1426⟩,⟨(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R (R Z6363 u24 24) u88 88),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3266 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4552 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5298,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2665,(R (R Z6932 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3553,Z7591,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3799,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1027,(R Z4871 u102 102),Z1027,Z1027⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5662 u126 126),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7086 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z376 u4 4) u24 24),Z4028,(R (R Z376 u4 4) u24 24),(R (R Z376 u4 4) u24 24)⟩,⟨(R u90 Z1332 90),(R Z5011 u126 126),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u44 Z2193 44),Z5840,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3122 u108 108),Z7238,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4302 u86 86),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1470,Z5166,Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6495,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3326,(R (R Z7512 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),Z4626,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),(R Z5350 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2695,(R (R Z6955 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3613,Z7641,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3843,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1086,Z4901,Z1086,Z1086⟩,⟨Z2112,Z5730,Z2112,Z2112⟩,⟨Z2961,Z7122,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5041 u126 126),Z1366,Z1366⟩,⟨(R (R u44 (R Z2267 u36 36) 44) u48 48),Z6063,(R (R u44 (R Z2267 u36 36) 44) u48 48),(R (R u44 (R Z2267 u36 36) 44) u48 48)⟩,⟨Z3186,(R (R Z7308 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z648 79),Z4422,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5205 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6619,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R (R Z7530 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 (R u68 Z1860 68) 100),(R (R Z5385 u86 86) u102 102),(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2755,Z6980,Z2755,Z2755⟩,⟨Z3645,Z7683,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,Z7689,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4700,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1893,(R (R Z5396 u86 86) u126 126),Z1893,Z1893⟩,⟨Z2769,(R Z6985 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1097 u24 24),Z4908,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2121,(R Z5737 u126 126),Z2121,Z2121⟩,⟨(R Z2987 u26 26),Z7133,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4118 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z5054,Z1375,Z1375⟩,⟨Z2319,Z6095,Z2319,Z2319⟩,⟨Z3197,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z660 79),Z4448,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1525 u26 26),Z5236,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2568 113),Z6691,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,Z7733,(R u65 Z29 65)⟩,⟨Z940,(R Z4750 u126 126),Z940,Z940⟩,⟨Z1929,(R Z5479 u102 102),Z1929,Z1929⟩,⟨(R u63 Z2815 63),Z7012,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z270,Z3883,Z270,Z270⟩,⟨Z1247,(R Z4936 u126 126),Z1247,Z1247⟩,⟨(R u44 Z2148 44),(R Z5800 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),Z7200,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z497 90),Z4168,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1412,(R Z5080 u86 86),Z1412,Z1412⟩,⟨Z2368,Z6219,Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z712,(R Z4518 u102 102),Z712,Z712⟩,⟨(R Z1628 u24 24),(R Z5278 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6905,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,(R (R Z7564 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R Z7801 u104 104),(R u65 Z66 65)⟩,⟨Z998,(R Z4796 u86 86),Z998,Z998⟩,⟨Z1945,(R Z5623 u102 102),Z1945,Z1945⟩,⟨(R Z2882 u24 24),Z7069,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3988 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1321 90),Z4989,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2180,Z5823,Z2180,Z2180⟩,⟨Z3099,(R Z7220 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z545 79),(R Z4266 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1434 90),Z5143,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2510 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4598 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5305,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),Z6940,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3575,(R Z7612 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3814,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨Z1069,Z4878,Z1069,Z1069⟩,⟨Z2046,Z5693,Z2046,Z2046⟩,⟨(R u49 Z2930 49),(R (R Z7092 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u68 Z390 68),(R Z4048 u126 126),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R u90 Z1337 90),(R Z5026 u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5851 u126 126),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u63 Z3127 63),Z7254,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z4311 u86 86) u126 126),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1494,Z5172,Z1494,Z1494⟩,⟨(R u113 Z2535 113),Z6547,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R (R Z7518 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z785 79),Z4642,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1789 u36 36),(R Z5361 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2727 113),Z6962,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3618,Z7648,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,Z7696,(R u1 Z15 1)⟩,⟨Z877,(R Z4726 u126 126),Z877,Z877⟩,⟨Z1911,(R Z5405 u86 86),Z1911,Z1911⟩,⟨Z2776,Z6992,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,Z4913,Z1142,Z1142⟩,⟨Z2133,(R Z5746 u126 126),Z2133,Z2133⟩,⟨(R Z2991 u26 26),Z7142,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z472,Z4138,Z472,Z472⟩,⟨Z1389,Z5061,Z1389,Z1389⟩,⟨(R Z2342 u111 111),Z6131,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3201,(R (R Z7318 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z690,(R Z4466 u126 126),Z690,Z690⟩,⟨(R u90 Z1538 90),Z5245,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2572 113),Z6886,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R (R Z7544 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7746,(R u65 Z34 65)⟩,⟨Z964,(R Z4759 u102 102),Z964,Z964⟩,⟨Z1933,Z5491,Z1933,Z1933⟩,⟨(R u127 Z2840 127),Z7024,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3903,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1264 90),(R (R Z4943 u86 86) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2152 44),(R Z5805 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3056 127),(R (R Z7205 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4190 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R Z1418 u26 26),(R Z5085 u86 86),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u112 Z2387 112),Z6339,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3252 127),Z7432,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,Z4528,Z717,Z717⟩,⟨Z1644,(R (R Z5284 u102 102) u126 126),Z1644,Z1644⟩,⟨(R u113 Z2633 113),(R Z6910 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,Z7568,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7817,(R u65 Z70 65)⟩,⟨(R u68 Z1010 68),Z4836,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1993,Z5635,Z1993,Z1993⟩,⟨Z2886,Z7078,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1325 90),(R Z5003 u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2184 u108 108),Z5829,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,Z7228,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4280 u86 86) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1438,(R Z5158 u102 102),Z1438,Z1438⟩,⟨(R u49 Z2518 49),Z6411,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4610 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1733 u36 36),(R Z5312 u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u100 Z2685 100),(R (R Z6947 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3586,Z7622,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3827,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R Z1074 u86 86),Z4886,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2056 u36 36) u48 48),(R Z5720 u102 102),(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R u113 Z2946 113),Z7098,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4060 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨(R u44 Z2245 44),Z5860,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),Z7290,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4334 u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,Z5180,Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z6571,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3399,(R (R Z7522 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z790 79),Z4656,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u100 Z1799 100),(R Z5367 u86 86),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2738 113),Z6972,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3633,Z7663,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7710,(R u65 Z21 65)⟩,⟨(R Z888 u26 26),(R Z4735 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1919 u102 102),(R (R Z5411 u86 86) u126 126),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6998,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨Z1168,(R Z4921 u86 86),Z1168,Z1168⟩,⟨(R u44 Z2137 44),(R Z5789 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3005,Z7161,Z3005,Z3005⟩⟩,⟨⟨(R Z484 u26 26),Z4146,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨(R Z2347 u111 111),Z6155,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3234 63),(R Z7346 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R Z4478 u102 102),Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5256,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6893,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7765,(R u1 Z42 1)⟩,⟨Z969,(R Z4768 u86 86),Z969,Z969⟩,⟨Z1937,(R Z5599 u102 102),Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z7034,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3955,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1271 90),(R Z4950 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2156,(R Z5814 u102 102),Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R (R Z7209 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4212,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1423 90),Z5116,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6355 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7486,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z722,Z4544,Z722,Z722⟩,⟨Z1655,Z5295,Z1655,Z1655⟩,⟨Z2647,Z6917,Z2647,Z2647⟩,⟨Z3536,Z7582,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,Z7852,(R u1 Z104 1)⟩,⟨(R Z1018 u88 88),(R Z4858 u126 126),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5652 u126 126),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7083 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,⟨(R u90 Z1329 90),Z5007,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2189,(R Z5836 u126 126),Z2189,Z2189⟩,⟨Z3119,Z7234,Z3119,Z3119⟩⟩,⟨⟨Z568,(R Z4290 u86 86),Z568,Z568⟩,⟨Z1452,(R Z5163 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6443,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z7509 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4620 u102 102) u126 126),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1737,(R Z5341 u86 86),Z1737,Z1737⟩,⟨Z2691,(R (R Z6951 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3594,Z7637,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z3831,(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1083,Z4891,Z1083,Z1083⟩,⟨Z2107,Z5725,Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z7105,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4086 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5036,Z1355,Z1355⟩,⟨(R (R u44 (R Z2263 u36 36) 44) u48 48),Z5887,(R (R u44 (R Z2263 u36 36) 44) u48 48),(R (R u44 (R Z2263 u36 36) 44) u48 48)⟩,⟨(R Z3175 u126 126),Z7295,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4358,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z5195 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6595,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,(R (R Z7527 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4672 u126 126),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u100 Z1847 100),(R (R Z5382 u86 86) u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2745 113),Z6976,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3641,(R Z7671 u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3692,(R Z7716 u104 104),(R u65 Z25 65)⟩,⟨Z917,Z4743,Z917,Z917⟩,⟨Z1925,Z5436,Z1925,Z1925⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),Z7006,(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z261,Z3879,Z261,Z261⟩,⟨(R Z1179 u88 88),Z4930,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R Z5794 u102 102),Z2144,Z2144⟩,⟨Z3018,(R (R Z7188 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,⟨Z1402,(R Z5072 u126 126),Z1402,Z1402⟩,⟨Z2358,Z6195,Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,Z4502,Z704,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5265,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),Z6899,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3496,(R (R Z7556 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3735,Z7774,(R u68 (R u65 Z62 65) 68)⟩,⟨Z979,Z4782,Z979,Z979⟩,⟨Z1941,Z5605,Z1941,Z1941⟩,⟨Z2862,Z7043,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z309 15),Z3978,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1317 90),(R Z4982 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2170,Z5818,Z2170,Z2170⟩,⟨Z3086,(R (R Z7214 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4246,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1430,(R Z5129 u102 102),Z1430,Z1430⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),(R (R Z6371 u24 24) u88 88),(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,⟨(R u63 Z3268 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4590 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5300,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2668 u36 36),Z6933,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3559,Z7596,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3800,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1048,(R Z4874 u102 102),Z1048,Z1048⟩,⟨(R Z2029 u111 111),(R Z5677 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2912,(R (R Z7087 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R Z377 u24 24),Z4030,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1333 90),(R Z5021 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2199 44),Z5841,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z3123 u108 108),Z7240,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4304 u86 86),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1471,Z5167,Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6523,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R Z7513 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z761 15),Z4628,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1765,(R (R Z5351 u86 86) u126 126),Z1765,Z1765⟩,⟨Z2700,(R (R Z6956 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3614,Z7642,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3845,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1093,(R Z4902 u126 126),Z1093,Z1093⟩,⟨Z2113,(R Z5731 u126 126),Z2113,Z2113⟩,⟨Z2965,Z7126,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,Z5042,Z1367,Z1367⟩,⟨(R (R u44 (R Z2268 u36 36) 44) u48 48),Z6067,(R (R u44 (R Z2268 u36 36) 44) u48 48),(R (R u44 (R Z2268 u36 36) 44) u48 48)⟩,⟨Z3189,(R (R Z7309 u24 24) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z656 79),Z4426,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1514,(R Z5206 u86 86),Z1514,Z1514⟩,⟨(R u49 Z2548 49),Z6623,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R (R Z7531 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R Z5387 u86 86) u102 102),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2756,Z6981,Z2756,Z2756⟩,⟨Z3647,Z7684,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7690 u104 104),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4704,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,(R Z5397 u86 86),Z1894,Z1894⟩,⟨Z2773,Z6986,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1102 u24 24),Z4909,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2122,Z5738,Z2122,Z2122⟩,⟨(R Z2988 u26 26),Z7134,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z455,(R Z4120 u126 126),Z455,Z455⟩,⟨Z1376,(R Z5055 u126 126),Z1376,Z1376⟩,⟨Z2326,Z6103,Z2326,Z2326⟩,⟨Z3198,(R (R Z7314 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4450,Z671,Z671⟩,⟨(R u90 Z1527 90),(R Z5238 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2569 113),Z6695,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R (R Z7540 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,Z7739,(R u65 Z30 65)⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨Z1930,Z5481,Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z7014,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z272,Z3884,Z272,Z272⟩,⟨(R Z1259 u26 26),(R Z4939 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2149 44),(R (R Z5801 u102 102) u126 126),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4178,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1413,(R Z5081 u86 86),Z1413,Z1413⟩,⟨(R Z2369 u48 48),Z6227,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3248 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z714,(R Z4520 u102 102),Z714,Z714⟩,⟨Z1629,(R Z5279 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6906,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3512,(R (R Z7565 u24 24) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7806,(R u65 Z67 65)⟩,⟨(R u68 Z999 68),(R Z4797 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1949,Z5626,Z1949,Z1949⟩,⟨(R Z2883 u24 24),Z7072,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3998,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1322 90),(R Z4990 u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2181,Z5825,Z2181,Z2181⟩,⟨Z3101,Z7221,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z550 79),(R Z4270 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1435 90),Z5146,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2511 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7500 u24 24) u88 88),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4600 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5306 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2679 100),Z6943,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3581,(R Z7614 u104 104),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z3816,(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R Z1070 u86 86),Z4881,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5717 u102 102),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u49 Z2932 49),(R (R Z7093 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4052,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1338 90),(R Z5027 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5854,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u63 Z3128 63),Z7255,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u68 Z608 68),(R (R Z4312 u86 86) u126 126),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1495,Z5175,Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R (R Z7519 u24 24) u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z786 79),(R Z4646 u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1796 100),(R (R Z5362 u86 86) u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2731 113),Z6965,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3619,Z7650,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z7697,(R u1 Z18 1)⟩,⟨(R Z885 u26 26),(R Z4728 u126 126),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1912,(R Z5406 u86 86),Z1912,Z1912⟩,⟨Z2777,Z6993,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z4915,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2134,Z5750,Z2134,Z2134⟩,⟨Z2994,Z7146,Z2994,Z2994⟩⟩,⟨⟨(R Z480 u26 26),Z4140,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1390,Z5062,Z1390,Z1390⟩,⟨(R Z2343 u111 111),Z6135,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3202,(R (R Z7319 u24 24) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z691,(R Z4468 u126 126),Z691,Z691⟩,⟨(R (R Z1550 u86 86) u126 126),Z5247,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2573 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3725,(R Z7752 u104 104),Z35⟩,⟨Z965,Z4760,Z965,Z965⟩,⟨Z1934,Z5492,Z1934,Z1934⟩,⟨(R u127 Z2841 127),Z7025,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3911 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1265 90),(R Z4945 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2153,(R (R Z5806 u102 102) u126 126),Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R (R Z7206 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4202,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1420 u26 26),(R Z5086 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6343,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),Z7433,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,Z4532,Z718,Z718⟩,⟨Z1645,Z5290,Z1645,Z1645⟩,⟨(R u113 Z2635 113),Z6911,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,Z7569,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3771,(R Z7821 u104 104),(R u65 Z71 65)⟩,⟨Z1011,Z4847,Z1011,Z1011⟩,⟨Z2001,Z5636,Z2001,Z2001⟩,⟨Z2896,Z7079,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),Z4008,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1326 90),Z5004,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2185 u108 108),Z5830,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3112,Z7230,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),(R Z4282 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1439,(R Z5159 u102 102),Z1439,Z1439⟩,⟨(R u49 Z2524 49),Z6415,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7504 u24 24) u88 88),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4612 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u36 36),(R (R Z5318 u86 86) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z6948 u24 24) u88 88),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3587,Z7633,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z3828,(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨Z1075,Z4887,Z1075,Z1075⟩,⟨Z2083,(R Z5722 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z7099,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5033,Z1343,Z1343⟩,⟨(R u44 Z2246 44),(R Z5861 u126 126),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3164 127),Z7292,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4336 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1500,Z5181,Z1500,Z1500⟩,⟨Z2541,Z6579,Z2541,Z2541⟩,⟨Z3412,(R (R Z7523 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z4662,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨(R u100 Z1800 100),(R Z5370 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2739 113),Z6973,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3635,Z7664,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R Z7712 u104 104),(R u65 Z22 65)⟩,⟨(R Z889 u26 26),Z4738,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R Z1920 u102 102),(R Z5415 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2801 u86 86) u126 126),Z6999,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z250,Z3876,Z250,Z250⟩,⟨Z1171,Z4924,Z1171,Z1171⟩,⟨(R u44 Z2138 44),(R Z5790 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u90 Z3006 90),Z7170,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z485 u26 26),Z4148,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1399,Z5068,Z1399,Z1399⟩,⟨Z2348,Z6159,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7350,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R Z4480 u102 102),Z696,Z696⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5257 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6894 u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3730,Z7766,(R u1 Z43 1)⟩,⟨Z970,(R Z4775 u102 102),Z970,Z970⟩,⟨Z1938,Z5600,Z1938,Z1938⟩,⟨(R u127 Z2850 127),Z7035,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z3971 u126 126),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1287,(R (R Z4951 u86 86) u126 126),Z1287,Z1287⟩,⟨Z2167,(R (R Z5815 u102 102) u126 126),Z2167,Z2167⟩,⟨Z3071,(R (R Z7211 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z517 15),Z4230,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1424 90),(R Z5118 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2496 112),(R (R Z6359 u24 24) u88 88),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3264,(R (R Z7489 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z723,Z4548,Z723,Z723⟩,⟨(R Z1656 u88 88),Z5296,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2652,(R (R Z6918 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3540,Z7588,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3795,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4869 u102 102),Z1023,Z1023⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5654 u102 102),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7084 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z4022,Z357,Z357⟩,⟨(R u90 Z1330 90),Z5009,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2191 44),(R Z5837 u126 126),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3120 u108 108),Z7236,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4292 u86 86),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1464,(R (R Z5164 u102 102) u126 126),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6455,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R (R Z7510 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z758,Z4622,Z758,Z758⟩,⟨(R u100 Z1752 100),(R (R Z5343 u86 86) u102 102),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u100 Z2692 100),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3595,Z7639,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3832,(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1084,Z4892,Z1084,Z1084⟩,⟨Z2108,Z5726,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z7118,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4088 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5039,Z1356,Z1356⟩,⟨(R (R u44 (R Z2264 u36 36) 44) u48 48),Z5947,(R (R u44 (R Z2264 u36 36) 44) u48 48),(R (R u44 (R Z2264 u36 36) 44) u48 48)⟩,⟨Z3182,Z7296,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z646 79),Z4364,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R Z5197 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3420,(R (R Z7528 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨(R u100 (R u68 Z1848 68) 100),(R (R Z5383 u86 86) u102 102),(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨Z2750,Z6978,Z2750,Z2750⟩,⟨Z3642,Z7676,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R Z7717 u104 104),(R u65 Z26 65)⟩,⟨Z922,Z4745,Z922,Z922⟩,⟨Z1926,(R Z5455 u102 102),Z1926,Z1926⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z7007,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,⟨(R Z1180 u88 88),Z4931,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R (R Z5795 u102 102) u126 126),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z7190,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4160,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1403,(R Z5073 u86 86),Z1403,Z1403⟩,⟨Z2365,Z6199,Z2365,Z2365⟩,⟨(R u63 Z3241 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z706,Z4508,Z706,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5266,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6902,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,(R (R Z7561 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3738,Z7792,(R u68 (R u65 Z63 65) 68)⟩,⟨Z985,(R Z4788 u86 86),Z985,Z985⟩,⟨Z1942,Z5606,Z1942,Z1942⟩,⟨Z2871,(R (R Z7054 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z314 15),Z3980,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1318 90),Z4983,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2171,Z5820,Z2171,Z2171⟩,⟨(R u44 Z3087 44),Z7215,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4250 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1431 90),Z5136,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3269 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4592 u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5301,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),Z6934,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R Z7598 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1049,(R (R Z4875 u102 102) u126 126),Z1049,Z1049⟩,⟨Z2033,(R Z5678 u102 102),Z2033,Z2033⟩,⟨(R u49 Z2914 49),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z378 u4 4) u24 24),Z4038,(R (R Z378 u4 4) u24 24),(R (R Z378 u4 4) u24 24)⟩,⟨(R u90 Z1334 90),(R Z5022 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2229,(R Z5842 u126 126),Z2229,Z2229⟩,⟨Z3124,(R Z7241 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u68 Z593 68),(R Z4306 u86 86),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1478,Z5169,Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6527,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R (R Z7514 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),Z4630,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),(R Z5352 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2706 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3615,Z7644,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3847,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1094,(R Z4903 u126 126),Z1094,Z1094⟩,⟨Z2115,Z5732,Z2115,Z2115⟩,⟨Z2966,Z7129,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),Z4100,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5044,Z1369,Z1369⟩,⟨Z2295,Z6071,Z2295,Z2295⟩,⟨Z3194,(R (R Z7310 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z657 79),Z4428,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1515,(R (R Z5207 u86 86) u126 126),Z1515,Z1515⟩,⟨(R u49 Z2549 49),Z6659,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4690 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z5388 u86 86) u102 102),Z1871,Z1871⟩,⟨Z2761,Z6982,Z2761,Z2761⟩,⟨Z3649,Z7685,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3668,Z7691,(R u1 Z9 1)⟩,⟨Z864,(R Z4706 u126 126),Z864,Z864⟩,⟨Z1896,(R Z5400 u86 86),Z1896,Z1896⟩,⟨Z2774,Z6989,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,Z4910,Z1129,Z1129⟩,⟨Z2130,Z5740,Z2130,Z2130⟩,⟨(R Z2989 u26 26),Z7135,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,⟨Z1381,(R Z5056 u126 126),Z1381,Z1381⟩,⟨Z2327,(R (R Z6114 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3199,(R (R Z7316 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z688,Z4460,Z688,Z688⟩,⟨Z1529,Z5240,Z1529,Z1529⟩,⟨(R u113 Z2570 113),Z6703,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R (R Z7542 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R Z7741 u104 104),(R u65 Z31 65)⟩,⟨Z943,(R Z4752 u86 86),Z943,Z943⟩,⟨Z1931,Z5488,Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R Z7019 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z275,Z3885,Z275,Z275⟩,⟨(R Z1260 u26 26),(R Z4940 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2150 44),(R Z5802 u102 102),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3050 127),(R (R Z7203 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z500,Z4184,Z500,Z500⟩,⟨Z1414,(R Z5082 u86 86),Z1414,Z1414⟩,⟨(R u112 Z2375 112),Z6255,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3249 127),Z7411,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z715,Z4522,Z715,Z715⟩,⟨(R Z1630 u24 24),(R Z5282 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2624 113),Z6907,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R (R Z7566 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z7807,(R u65 Z68 65)⟩,⟨(R u68 Z1004 68),Z4806,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1977,Z5627,Z1977,Z1977⟩,⟨(R Z2884 u24 24),(R Z7075 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1323 90),Z4991,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2182,Z5826,Z2182,Z2182⟩,⟨Z3106,Z7226,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),(R Z4272 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1436 90),(R Z5147 u126 126),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2514 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4602 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2681 100),Z6944,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3582,(R Z7615 u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z3823,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R Z1071 u86 86),(R Z4882 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5718 u102 102),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R u113 Z2940 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,⟨(R u90 Z1339 90),(R (R Z5028 u102 102) u126 126),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2240 u108 108) u111 111),Z5855,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u63 Z3140 63),Z7256,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z614 u108 108),Z4320,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1496,(R Z5177 u126 126),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6559,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R (R Z7520 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z787 79),Z4650,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1797 100),(R (R Z5364 u86 86) u102 102),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2732 113),Z6968,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3620,Z7651,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7698 u104 104),(R u65 Z19 65)⟩,⟨(R Z886 u26 26),(R Z4732 u126 126),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1917,(R (R Z5407 u86 86) u126 126),Z1917,Z1917⟩,⟨Z2778,(R Z6994 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z4919,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z5751 u126 126),Z2135,Z2135⟩,⟨(R u90 Z2995 90),Z7150,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z482 u26 26),Z4142,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1392,(R Z5064 u102 102),Z1392,Z1392⟩,⟨(R Z2344 u111 111),Z6139,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3203,Z7331,Z3203,Z3203⟩⟩,⟨⟨Z692,Z4470,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5249 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6888,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,Z7757,(R u1 Z40 1)⟩,⟨Z966,Z4762,Z966,Z966⟩,⟨Z1935,(R Z5493 u126 126),Z1935,Z1935⟩,⟨(R u127 Z2846 127),Z7026,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3927,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1267 90),(R Z4946 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2154,(R Z5808 u102 102),Z2154,Z2154⟩,⟨(R u127 Z3061 127),(R (R Z7207 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z507,Z4206,Z507,Z507⟩,⟨(R u90 Z1421 90),(R (R Z5087 u86 86) u126 126),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6350 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),Z7442,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4536,Z719,Z719⟩,⟨(R Z1653 u88 88),(R Z5291 u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2636 113),Z6914,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,Z7570,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3774,(R Z7828 u104 104),Z88⟩,⟨(R u68 Z1012 68),(R Z4850 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2002,Z5638,Z2002,Z2002⟩,⟨(R Z2906 u104 104),Z7080,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4014 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1327 90),Z5005,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2186 u108 108),(R Z5831 u126 126),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3115,(R Z7231 u104 104),Z3115,Z3115⟩⟩,⟨⟨Z562,(R Z4284 u86 86),Z562,Z562⟩,⟨Z1445,(R Z5160 u102 102),Z1445,Z1445⟩,⟨(R u113 Z2525 113),Z6419,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z748 79),(R Z4616 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),(R Z5320 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2689 100),(R (R Z6949 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3589,Z7635,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3829,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1081,(R Z4888 u126 126),Z1081,Z1081⟩,⟨Z2084,(R Z5723 u102 102),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z7100 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4074,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,Z5034,Z1344,Z1344⟩,⟨(R u44 Z2252 44),(R Z5862 u126 126),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4342,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1502,(R Z5182 u126 126),Z1502,Z1502⟩,⟨(R u49 Z2542 49),Z6587,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z792 79),Z4664,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R Z5371 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2743 113),Z6974,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3637,Z7665,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R Z7714 u104 104),(R u65 Z23 65)⟩,⟨(R u90 Z904 90),Z4740,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1922 u102 102),(R (R Z5416 u86 86) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z7000,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z256,Z3877,Z256,Z256⟩,⟨(R Z1176 u88 88),Z4926,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2139 44),(R Z5791 u102 102),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u90 Z3007 90),(R (R Z7174 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z486,(R Z4154 u102 102),Z486,Z486⟩,⟨Z1400,Z5070,Z1400,Z1400⟩,⟨Z2356,Z6163,Z2356,Z2356⟩,⟨(R u63 Z3237 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,Z4482,Z697,Z697⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5259 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2593,Z6895,Z2593,Z2593⟩,⟨Z3493,(R (R Z7554 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3732,Z7767,(R u1 Z44 1)⟩,⟨Z972,Z4776,Z972,Z972⟩,⟨Z1939,Z5601,Z1939,Z1939⟩,⟨(R u127 Z2852 127),(R (R Z7039 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3974,Z300,Z300⟩,⟨(R u90 Z1315 90),Z4959,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2168,(R (R Z5816 u102 102) u126 126),Z2168,Z2168⟩,⟨(R u44 Z3074 44),(R (R Z7212 u24 24) u88 88),(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4234,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1425,Z5125,Z1425,Z1425⟩,⟨(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R (R Z6362 u24 24) u88 88),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3265 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4550 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R Z5297 u126 126),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2654,Z6929,Z2654,Z2654⟩,⟨Z3542,(R Z7590 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3797,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1025,(R Z4870 u102 102),Z1025,Z1025⟩,⟨(R (R Z2027 u104 104) u111 111),Z5661,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7085 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4024,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R u90 Z1331 90),Z5010,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u44 Z2192 44),Z5838,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z3121 u108 108),Z7237,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4294 u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1468,Z5165,Z1468,Z1468⟩,⟨(R u113 Z2529 113),Z6487,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R Z7511 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4624,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1754 100),(R Z5349 u86 86),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u100 Z2693 100),(R (R Z6953 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3598,Z7640,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z194,Z3842,Z194,Z194⟩,⟨Z1085,(R Z4893 u126 126),Z1085,Z1085⟩,⟨Z2110,Z5727,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z7119,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4090,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5040,Z1364,Z1364⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6035,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3183,(R (R Z7307 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z647 79),(R Z4366 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R (R Z5199 u86 86) u102 102),Z1509,Z1509⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3433,(R (R Z7529 u24 24) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4682,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R (R Z5384 u86 86) u102 102),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2753,Z6979,Z2753,Z2753⟩,⟨Z3644,Z7677,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,Z7722,(R u65 Z27 65)⟩,⟨Z924,Z4748,Z924,Z924⟩,⟨Z1927,Z5457,Z1927,Z1927⟩,⟨Z2806,(R Z7009 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨Z1181,Z4934,Z1181,Z1181⟩,⟨Z2146,(R Z5796 u102 102),Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z7191,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z495 90),Z4164,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1404,(R Z5077 u86 86),Z1404,Z1404⟩,⟨Z2366,Z6203,Z2366,Z2366⟩,⟨(R u63 Z3242 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,(R Z4510 u126 126),Z708,Z708⟩,⟨Z1606,(R Z5267 u126 126),Z1606,Z1606⟩,⟨(R u49 Z2597 49),(R (R Z6903 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z7562 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3739,(R Z7797 u104 104),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z995 u4 4) u24 24),(R (R Z4790 u86 86) u102 102),(R (R Z995 u4 4) u24 24),(R (R Z995 u4 4) u24 24)⟩,⟨Z1943,(R Z5607 u126 126),Z1943,Z1943⟩,⟨Z2880,Z7065,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z320 15),Z3982,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1319 90),Z4986,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2172,Z5821,Z2172,Z2172⟩,⟨(R u44 Z3091 44),Z7218,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4254 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1432 90),(R Z5137 u126 126),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2505 u104 104) u108 108) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4594 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5302 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),Z6935,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,Z7604,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,Z4876,Z1063,Z1063⟩,⟨Z2034,Z5690,Z2034,Z2034⟩,⟨(R u49 Z2920 49),(R (R Z7089 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u4 4) u24 24),Z4044,(R (R Z379 u4 4) u24 24),(R (R Z379 u4 4) u24 24)⟩,⟨(R u90 Z1335 90),(R Z5023 u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2230,Z5844,Z2230,Z2230⟩,⟨(R u63 Z3125 63),Z7245,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u68 Z599 68),(R Z4308 u86 86),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1481,Z5170,Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6535,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z764 15),Z4638,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R (R Z5354 u86 86) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3616,(R Z7645 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3848,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z4904,Z1095,Z1095⟩,⟨Z2116,Z5735,Z2116,Z2116⟩,⟨Z2977,(R Z7130 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z449 65),Z4112,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z5045,Z1370,Z1370⟩,⟨Z2300,Z6079,Z2300,Z2300⟩,⟨Z3195,(R (R Z7311 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z658 79),(R Z4436 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z5215,Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z6663,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R (R Z7536 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4692 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1873,(R (R (R Z5389 u86 86) u102 102) u126 126),Z1873,Z1873⟩,⟨Z2767,Z6983,Z2767,Z2767⟩,⟨Z3651,Z7687,Z3651,Z3651⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28001 ok28001)
