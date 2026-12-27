import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s15338 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822284270745919422504) (lf 90117) (lf 90117)) (node (lf 837765199746654346) (lf 8707836057283482812428) (lf 837765199746654346) (lf 837765199746654346)) (lf 1876163) (lf 3506491)) (node (node (lf 7453250302387237781643) (lf 9150539929242110165056) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516143) (lf 15838576700) (lf 516143) (lf 516143)) (lf 16175177957) (lf 3506553)) (node (node (lf 5838921751) (lf 122609640030228) (lf 5838921751) (lf 5838921751)) (node (lf 102157552558725185994768402) (lf 108859436531782) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 66528440393833) (lf 1135020368882270286)) (node (node (lf 1237135) (lf 1004421477716131914) (lf 1237135) (lf 1237135)) (lf 123709622509721) (lf 8658034801) (lf 9298140881439586730008))) (node (node (node (lf 872488965) (lf 102266124582956) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 753684) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 15638241477) (lf 3162439)) (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (node (lf 1630403) (lf 15838576732) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 131954482479139)) (node (node (lf 14563877015) (lf 122606687518758) (lf 14563877015) (lf 14563877015)) (lf 64327672045651) (lf 8255266875) (lf 83572547584016)) (node (node (lf 6510092321) (lf 9126969352) (lf 6510092321) (lf 6510092321)) (lf 104576584825607806998102042) (lf 3187075) (lf 9150359765465805717532))) (node (node (node (lf 10134560903) (lf 8855446056262632734764) (lf 10134560903) (lf 10134560903)) (node (lf 1499289) (lf 1044942872669356052) (lf 1499289) (lf 1499289)) (lf 15503777959) (lf 3408225)) (node (node (lf 13892706439) (lf 9150666042126304673878) (lf 13892706439) (lf 13892706439)) (node (lf 8486466157489704943750) (lf 972885277557686332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986913395) (lf 13087604776)) (node (node (lf 14698111115) (lf 1826932) (lf 14698111115) (lf 14698111115)) (lf 118761551708356) (lf 68727329366109) (lf 6862891440528599253016)) (node (node (lf 1876141) (lf 1062924286098374664) (lf 1876141) (lf 1876141)) (lf 12839366271999406669852) (lf 3227925) (lf 9298023790048298139676))) (node (node (node (lf 756683911430455428) (lf 9150449853951027707962) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 137451705688234) (lf 11409260586) (lf 137451705688234) (lf 137451705688234)) (lf 16040960235) (lf 3342701)) (node (node (lf 1812111379) (lf 122604674252808) (lf 1812111379) (lf 1812111379)) (node (lf 129755929673868) (lf 127550328897596) (lf 129755929673868) (lf 129755929673868)) (lf 13724936103172250566740) (lf 1008913531397734458)) (node (node (lf 87971467575436) (lf 129749620351036) (lf 87971467575436) (lf 87971467575436)) (lf 9076798001593970114710) (lf 2105583) (lf 94568200896536)) (node (node (lf 1384615) (lf 9395994636) (lf 1384615) (lf 1384615)) (lf 12986944728738600517664) (lf 3424553) (lf 9298140883638609985564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119858042454056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064422538) (lf 1062926485658894348) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1990891) (lf 3408193)) (node (node (lf 9887652997286160605194) (lf 9298276011418640646208) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1564847) (lf 13154091076) (lf 1564847) (lf 1564847)) (lf 16980484269) (lf 3391869)) (node (node (lf 14429659287) (lf 12819152934) (lf 14429659287) (lf 14429659287)) (node (lf 118211795902611) (lf 1062968266563747928) (lf 118211795902611) (lf 118211795902611)) (lf 13872528070710259515480) (lf 1080980471888609364)) (node (node (lf 1826959) (lf 1062972121699680338) (lf 1826959) (lf 1826959)) (lf 136904298930329) (lf 8657969217) (lf 9150666008041444212760))) (node (node (node (lf 4630618117) (lf 105564659515436) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664260750) (lf 107756703334420) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1892455) (lf 3359055)) (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (node (lf 1459221260487139394) (lf 15838642284) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 1974385) (lf 981891930814890000)) (node (node (lf 972865490711134344) (lf 122606955954218) (lf 972865490711134344) (lf 972865490711134344)) (lf 64327135158293) (lf 16980599003) (lf 92368640737296)) (node (node (lf 15100813469) (lf 945830694041583624) (lf 15100813469) (lf 15100813469)) (lf 9224371956382669815962) (lf 3318163) (lf 9297978754052024352796))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (node (lf 2040001) (lf 115454895603732) (lf 2040001) (lf 2040001)) (lf 66528037642341) (lf 3514795)) (node (node (lf 1224996691971784716) (lf 9150666047623862812768) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12175256455500754599946) (lf 107759924707388) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8255332435) (lf 13087653934)) (node (node (lf 33537051025429) (lf 122608834625586) (lf 33537051025429) (lf 33537051025429)) (lf 14497259716) (lf 114852675792889672658288700) (lf 8043483061248158040088)) (node (node (lf 56628540137479) (lf 945830696323792904) (lf 56628540137479) (lf 56628540137479)) (lf 794719) (lf 3424537) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 9298140900131284402234) (lf 1138699) (lf 1138699)) (node (lf 35738222026781) (lf 93466273742890) (lf 35738222026781) (lf 35738222026781)) (lf 16846250155) (lf 3457393)) (node (node (lf 14161207443) (lf 122604942147596) (lf 14161207443) (lf 14161207443)) (node (lf 8781650092016033906830) (lf 127551134302268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447) (lf 14228676692)) (node (node (lf 221199) (lf 14966227004) (lf 221199) (lf 221199)) (lf 48934106603545) (lf 2056431) (lf 8855274908481676066840)) (node (node (lf 1384585) (lf 76969840885772) (lf 1384585) (lf 1384585)) (lf 17248821465) (lf 3440943) (lf 9298239962830412316700)))) (node (node (node (node (lf 1597573) (lf 8265096200508301541416) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 93464662720532) (lf 59926403964941) (lf 59926403964941)) (lf 1876069) (lf 3522881)) (node (node (lf 95117487743115) (lf 119860995244116) (lf 95117487743115) (lf 95117487743115)) (node (lf 1441222253865320480) (lf 118760812511306) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7449960527) (lf 3383707)) (node (node (lf 14429642887) (lf 1004410480183771174) (lf 14429642887) (lf 14429642887)) (node (lf 8929206034056162730178) (lf 1062968267100749912) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130777) (lf 1117010368419266646)) (node (node (lf 2214830097) (lf 127556167467100) (lf 2214830097) (lf 2214830097)) (lf 1117015867454570648) (lf 17249050849) (lf 7084306414808068325404))) (node (node (node (lf 13221568645) (lf 116559775957036) (lf 13221568645) (lf 13221568645)) (node (lf 11289920815357025861650) (lf 118753161871380) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7047274535) (lf 3408215)) (node (node (lf 5301723143) (lf 8265123246295321624660) (lf 5301723143) (lf 5301723143)) (node (lf 11953940565910645915652) (lf 6174507058) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1657395039200723052) (lf 963877532842246168)) (node (node (lf 6107389979) (lf 13154902084) (lf 6107389979) (lf 6107389979)) (lf 48933972254741) (lf 16846250203) (lf 7822284257551779889168)) (node (node (lf 15100813457) (lf 93467615510536) (lf 15100813457) (lf 15100813457)) (lf 68725718605909) (lf 3244301) (lf 8855274910680699322396))) (node (node (node (lf 22541666230281) (lf 116560447045686) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711688345) (lf 11140562982) (lf 16711688345) (lf 16711688345)) (lf 1080992019110461608) (lf 3260771)) (node (node (lf 9731956873) (lf 1004379691844468744) (lf 9731956873) (lf 9731956873)) (node (lf 8634058124478159274122) (lf 108859436351548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 137455464243410) (lf 981891932828155950)) (node (node (lf 51129237020685) (lf 129757338239026) (lf 51129237020685) (lf 51129237020685)) (lf 47834326425623) (lf 17181942010) (lf 9297861658262689251352)) (node (node (lf 1035927981531660455) (lf 882782497342128140) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1843423) (lf 3473693) (lf 7822347314543632957468))) (node (node (node (lf 5033385995) (lf 9298239979323086733370) (lf 5033385995) (lf 5033385995)) (node (lf 68723570860061) (lf 753714) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314408036) (lf 3178869)) (node (node (lf 83418980732527781374738436) (lf 1564692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174932113) (lf 972885277826285636) (lf 16174932113) (lf 16174932113)) (lf 16712130791) (lf 16107724912)) (node (node (lf 1319063) (lf 1004421477313478724) (lf 1319063) (lf 1319063)) (lf 66526963769429) (lf 2023647) (lf 117657945423896)) (node (node (lf 1400875) (lf 909804095509331980) (lf 1400875) (lf 1400875)) (lf 876645) (lf 3277107) (lf 95668786282536)))) (node (node (node (node (lf 1204363) (lf 6863008545114027376684) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 13153894420) (lf 15906218155) (lf 15906218155)) (lf 7852630117) (lf 3227973)) (node (node (lf 95117487743109) (lf 138552693194836) (lf 95117487743109) (lf 95117487743109)) (node (lf 581699) (lf 127557845188696) (lf 581699) (lf 581699)) (lf 16175194319) (lf 3539327)) (node (node (lf 48929945329673) (lf 1004421475300212774) (lf 48929945329673) (lf 48929945329673)) (lf 1744981) (lf 1153058410315186392) (lf 1117015865977405536)) (node (node (lf 4362346521) (lf 630578715964833800) (lf 4362346521) (lf 4362346521)) (lf 67626206978123) (lf 17248952513) (lf 9297915703657241051164))) (node (node (node (lf 2617319431) (lf 136350985551916) (lf 2617319431) (lf 2617319431)) (node (lf 16577388711) (lf 909834881834975252) (lf 16577388711) (lf 16577388711)) (lf 15638257863) (lf 3244381)) (node (node (lf 11745239183) (lf 9298167936022699835476) (lf 11745239183) (lf 11745239183)) (node (lf 12027736550504384708614) (lf 1062957271447273522) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175177961) (lf 13087506460)) (node (node (lf 14698127515) (lf 1826908) (lf 14698127515) (lf 14698127515)) (lf 64327672045589) (lf 2072701) (lf 136349106503696)) (node (node (lf 417827) (lf 127552476479496) (lf 417827) (lf 417827)) (lf 53332555767837) (lf 3457297) (lf 7822284264148849655836))) (node (node (node (lf 84122371432583) (lf 105565599039546) (lf 84122371432583) (lf 84122371432583)) (node (lf 94905178124558541550665754) (lf 882796792604295206) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925227) (lf 3178861)) (node (node (lf 10805715081) (lf 122604673794056) (lf 10805715081) (lf 10805715081)) (node (lf 13624713357) (lf 111058459639868) (lf 13624713357) (lf 13624713357)) (lf 13724936103172250681444) (lf 954870335600754742)) (node (node (lf 85837127663781805736280076) (lf 122609103093820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 119311441748119) (lf 974959) (lf 8855193843688383250456)) (node (node (lf 1384489) (lf 93467883945996) (lf 1384489) (lf 1384489)) (lf 1843297) (lf 3440927) (lf 9150539909450900865052))) (node (node (node (lf 11476770955) (lf 131954281152576) (lf 11476770955) (lf 11476770955)) (node (lf 68723570745373) (lf 13153894460) (lf 68723570745373) (lf 68723570745373)) (lf 13429788193594314358828) (lf 3252619)) (node (node (lf 10182981046451145187332) (lf 14965768212) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 16175079569) (lf 107759924904004) (lf 16175079569) (lf 16175079569)) (lf 16577781943) (lf 963883583041880142)) (node (node (lf 1269911) (lf 1004418178912763974) (lf 1269911) (lf 1269911)) (lf 123709622509781) (lf 8658067577) (lf 8265105198911463276568)) (node (node (lf 90068884532266470469812234) (lf 1062926485121630220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 106994141370981130044981282) (lf 3506487) (lf 7822257249148155150376))))) (node (node (node (node (node (lf 155653) (lf 9298023796645367906344) (lf 155653) (lf 155653)) (node (lf 1053944579064430763) (lf 1044912086343974924) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1925351) (lf 3522875)) (node (node (lf 1155085) (lf 9298113881832055013440) (lf 1155085) (lf 1155085)) (node (lf 1581247) (lf 950332) (lf 1581247) (lf 1581247)) (lf 16980517101) (lf 3187075)) (node (node (lf 10268893331) (lf 122610042732564) (lf 10268893331) (lf 10268893331)) (node (lf 102158438020455122562727954) (lf 1062960570519355466) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 70926621122665) (lf 963886881576763476)) (node (node (lf 1564823) (lf 1062972121162809418) (lf 1564823) (lf 1564823)) (lf 136904298930389) (lf 8658034785) (lf 8855446045267516456984))) (node (node (node (lf 1409359877) (lf 7822257251347178405932) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971431) (lf 15570108436) (lf 131403384971431) (lf 131403384971431)) (lf 1908965) (lf 3162443)) (node (node (lf 10537246853) (lf 123159932829786) (lf 10537246853) (lf 10537246853)) (node (lf 1663171) (lf 950364) (lf 1663171) (lf 1663171)) (lf 16040911023) (lf 878285499884830736)) (node (node (lf 10805780617) (lf 12819185706) (lf 10805780617) (lf 10805780617)) (lf 51132995624981) (lf 8255135803) (lf 6862891436130552741904)) (node (node (lf 10805813401) (lf 74770146295816) (lf 10805813401) (lf 10805813401)) (lf 1126021967331868874) (lf 3219847) (lf 7822203199355556839452))) (node (node (node (lf 11208302727) (lf 9150666019036560490540) (lf 11208302727) (lf 11208302727)) (node (lf 2039991) (lf 111056849027092) (lf 2039991) (lf 2039991)) (lf 9076870068535266164902) (lf 3440993)) (node (node (lf 13892968591) (lf 8855446081551400173658) (lf 13892968591) (lf 13892968591)) (node (lf 1663051) (lf 107758314094652) (lf 1663051) (lf 1663051)) (lf 8255348851) (lf 11543085091)) (node (node (lf 14698373275) (lf 12818284594) (lf 14698373275) (lf 14698373275)) (lf 14497259730) (lf 68727329366077) (lf 7084252369413516525592)) (node (node (lf 125355869667460) (lf 7748515291257270468616) (lf 125355869667460) (lf 125355869667460)) (lf 12839492372788973043740) (lf 3277077) (lf 116558702215196))) (node (node (node (lf 756688309476966532) (lf 116560715481146) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 137451705688218) (lf 127554758180906) (lf 137451705688218) (lf 137451705688218)) (lf 16846266603) (lf 3285391)) (node (node (lf 3422724115) (lf 1004393985764278284) (lf 3422724115) (lf 3422724115)) (node (lf 61028197556295) (lf 129749620588604) (lf 61028197556295) (lf 61028197556295)) (lf 2023543) (lf 1080971125435793466)) (node (node (lf 10537353356) (lf 129749620613180) (lf 10537353356) (lf 10537353356)) (lf 1777753) (lf 2105567) (lf 8855211858086892765208)) (node (node (lf 11342766217) (lf 127552744914956) (lf 11342766217) (lf 11342766217)) (lf 106390194929471084095537184) (lf 3162411) (lf 8855446047466539712540)))) (node (node (node (node (lf 1106053) (lf 123156577386536) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 91265639432212) (lf 1417261) (lf 1417261)) (lf 1925315) (lf 3440961)) (node (node (lf 9887652997285959254020) (lf 116562057658446) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1441222253865320508) (lf 127556503011396) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 9298240007368016167084) (lf 3416479)) (node (node (lf 12282159251) (lf 14966636582) (lf 12282159251) (lf 12282159251)) (node (lf 133605361361107) (lf 118755041181784) (lf 133605361361107) (lf 133605361361107)) (lf 13872528070710259417176) (lf 1117009268907638868)) (node (node (lf 8191210140627507527822) (lf 122609640308818) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1117015867454570708) (lf 8657838145) (lf 9298239960631389061144))) (node (node (node (lf 4630683653) (lf 7822284272944942678060) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 6174425108) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7449944167) (lf 3162451)) (node (node (lf 3154255887) (lf 136354475212896) (lf 3154255887) (lf 3154255887)) (node (lf 1459212463387459588) (lf 108856349261874) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 70926084186217) (lf 13087473688)) (node (node (lf 1269787) (lf 1564722) (lf 1269787) (lf 1269787)) (lf 51133264076869) (lf 16980598971) (lf 94567664025616)) (node (node (lf 10805780625) (lf 1044909887320129544) (lf 10805780625) (lf 10805780625)) (lf 53332555817045) (lf 3211529) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 138550143057966) (lf 13356032135) (lf 13356032135)) (node (lf 1384601) (lf 127550328897556) (lf 1384601) (lf 1384601)) (lf 66528037642281) (lf 3539297)) (node (node (lf 1224996691971784712) (lf 9298240000213807661152) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12175328513094792527882) (lf 108857825738812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7718199347) (lf 927848737299611694)) (node (node (lf 51129237069845) (lf 122609103093810) (lf 51129237069845) (lf 51129237069845)) (lf 65426915254343) (lf 114852675792889672121417788) (lf 8264843990133075312664)) (node (node (lf 88859811084653856798556166) (lf 9395404812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 778331) (lf 3490073) (lf 131951865233436))) (node (node (node (lf 2885787659) (lf 8855446063959214129210) (lf 2885787659) (lf 2885787659)) (node (lf 68723839311931) (lf 491570) (lf 68723839311931) (lf 68723839311931)) (lf 15772246187) (lf 3482023)) (node (node (lf 14161240211) (lf 122604942229516) (lf 14161240211) (lf 14161240211)) (node (lf 1843407) (lf 129750157590588) (lf 1843407) (lf 1843407)) (lf 7986798647) (lf 14362894422)) (node (node (lf 778263) (lf 1004411581708681284) (lf 778263) (lf 778263)) (lf 66526963769431) (lf 2056415) (lf 9297996766251510611992)) (node (node (lf 1908905) (lf 76971988369420) (lf 1908905) (lf 1908905)) (lf 15101272225) (lf 3522863) (lf 9298275991627431346204)))) (node (node (node (node (lf 1138823) (lf 9298113868637915480104) (lf 1138823) (lf 1138823)) (node (lf 59927477723149) (lf 1044928579017981972) (lf 59927477723149) (lf 59927477723149)) (lf 7315726437) (lf 3547567)) (node (node (lf 9731940491) (lf 123159530176596) (lf 9731940491) (lf 9731940491)) (node (lf 140750441922720) (lf 127557442535506) (lf 140750441922720) (lf 140750441922720)) (lf 7449927759) (lf 3408255)) (node (node (lf 14429905047) (lf 1004411579695415334) (lf 14429905047) (lf 14429905047)) (node (lf 8043744303020015894674) (lf 1062977062656868444) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 17249018089) (lf 1008926176385433690)) (node (node (lf 4362346525) (lf 14966227036) (lf 4362346525) (lf 4362346525)) (lf 1117015867454554264) (lf 17249050817) (lf 92369446043676))) (node (node (node (lf 1155205) (lf 119858310889516) (lf 1155205) (lf 1155205)) (node (lf 1499191) (lf 127550328635412) (lf 1499191) (lf 1499191)) (lf 6912794663) (lf 3359067)) (node (node (lf 5301985295) (lf 9298140914424935563348) (lf 5301985295) (lf 5301985295)) (node (lf 14295801989) (lf 127550328635442) (lf 14295801989) (lf 14295801989)) (lf 1657395039200723048) (lf 981891931351760920)) (node (node (lf 10537361555) (lf 14966882372) (lf 10537361555) (lf 10537361555)) (lf 64327403610133) (lf 16846250171) (lf 116557896908816)) (node (node (lf 15101075617) (lf 9127215112) (lf 15101075617) (lf 15101075617)) (lf 51133398294557) (lf 3260685) (lf 9150422815860589019164))) (node (node (node (lf 9739988966106397196292) (lf 136351656640566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1116998272919339160) (lf 118758396592166) (lf 1116998272919339160) (lf 1116998272919339160)) (lf 1117020816129425576) (lf 3309923)) (node (node (lf 88520417976457) (lf 1004393985495842824) (lf 88520417976457) (lf 88520417976457)) (node (lf 1663173) (lf 111056849027132) (lf 1663173) (lf 1663173)) (lf 68727597867123) (lf 1080971124630487086)) (node (node (lf 51131384569877) (lf 14966226994) (lf 51131384569877) (lf 51131384569877)) (lf 103367511432038939215151126) (lf 140754468946156) (lf 6346436649659320827928)) (node (node (lf 1035923583082487942) (lf 76971988123660) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1827035) (lf 3490077) (lf 8043735265026314502172))) (node (node (node (lf 5033517067) (lf 9298276008120105762874) (lf 5033517067) (lf 5033517067)) (node (lf 35738221912093) (lf 15570108466) (lf 35738221912093) (lf 35738221912093)) (lf 13429734148749317144620) (lf 3228021)) (node (node (lf 10182981046451145187346) (lf 1826836) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1974497) (lf 8560262135479863541828) (lf 1974497) (lf 1974497)) (lf 16712130775) (lf 16644595832)) (node (node (lf 1319055) (lf 1044942878508122180) (lf 1319055) (lf 1319055)) (lf 53332287332377) (lf 1958111) (lf 123155503644696)) (node (node (lf 32438747504683) (lf 972854491232043020) (lf 32438747504683) (lf 32438747504683)) (lf 942181) (lf 3326259) (lf 100066832859176)))) (node (node (node (node (lf 1597579) (lf 100067101294636) (lf 1597579) (lf 1597579)) (node (lf 15906218125) (lf 13556596756) (lf 15906218125) (lf 15906218125)) (lf 7315693637) (lf 3260741)) (node (node (lf 9731940485) (lf 119861129461846) (lf 9731940485) (lf 9731940485)) (node (lf 614467) (lf 129756868477016) (lf 614467) (lf 614467)) (lf 16175194287) (lf 116561319460899)) (node (node (lf 10330573015638421454868) (lf 122606687322150) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 51133264076883) (lf 8389615707) (lf 1135030264486920288)) (node (node (lf 6509830169) (lf 76974940848136) (lf 6509830169) (lf 6509830169)) (lf 51133398212635) (lf 17248821441) (lf 94568469331996))) (node (node (node (lf 4764803079) (lf 138550008840236) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220062870) (lf 945863679390810132) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638257831) (lf 3277149)) (node (node (lf 11745222795) (lf 9298239993616737894484) (lf 11745222795) (lf 11745222795)) (node (lf 1035945575865442498) (lf 1062968266563715122) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 17248952557) (lf 963877533110681628)) (node (node (lf 12550627475) (lf 15570821224) (lf 12550627475) (lf 12550627475)) (lf 64327135043605) (lf 68727732084829) (lf 138548129792016)) (node (node (lf 1417385) (lf 129751499767816) (lf 1417385) (lf 1417385)) (lf 68725987057693) (lf 3490065) (lf 8265006121918684200988))) (node (node (node (lf 84122371432581) (lf 7822284280641524072506) (lf 84122371432581) (lf 84122371432581)) (node (lf 94905178124558541550600218) (lf 91267250487334) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315742795) (lf 3244397)) (node (node (lf 720655664502898824) (lf 1004410478170505224) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1941701) (lf 118753430536252) (lf 1941701) (lf 1941701)) (lf 13724936103172250681428) (lf 981891933365026870)) (node (node (lf 87971467575436) (lf 122609640030268) (lf 87971467575436) (lf 87971467575436)) (lf 9076798002144061571270) (lf 115457138689183988937637950) (lf 9297915701458217795608)) (node (node (lf 57727112241161) (lf 9395732492) (lf 57727112241161) (lf 57727112241161)) (lf 70925010313305) (lf 3490079) (lf 9298113862040845713436))) (node (node (node (lf 11476787339) (lf 136352327729216) (lf 11476787339) (lf 11476787339)) (node (lf 532543) (lf 14496235580) (lf 532543) (lf 532543)) (lf 16175177963) (lf 3375481)) (node (node (lf 1237015) (lf 122608700391444) (lf 1237015) (lf 1237015)) (node (lf 131956429406352) (lf 8707908145663846449220) (lf 131956429406352) (lf 131956429406352)) (lf 16577650871) (lf 981897981551394894)) (node (node (lf 1269903) (lf 1004421477447696454) (lf 1269903) (lf 1269903)) (lf 136903762043093) (lf 8658067569) (lf 9150548914451132366872)) (node (node (lf 102816082665643) (lf 76973599064076) (lf 102816082665643) (lf 102816082665643)) (lf 1892581) (lf 3359035) (lf 8264979106917989695528))))) (node (node (node (node (node (lf 155659) (lf 113260972589096) (lf 155659) (lf 155659)) (node (lf 1053937981860438154) (lf 1062926485121892364) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1990887) (lf 3350935)) (node (node (lf 24740957921293) (lf 9298167925027583557696) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564859) (lf 115461874925636) (lf 1564859) (lf 1564859)) (lf 16175177901) (lf 3219847)) (node (node (lf 10268893319) (lf 129757338238996) (lf 10268893319) (lf 10268893319)) (node (lf 120410953392339) (lf 115456506298450) (lf 120410953392339) (lf 120410953392339)) (lf 66528306077785) (lf 981901280086278228)) (node (node (lf 1826967) (lf 122609103437898) (lf 1826967) (lf 1826967)) (lf 123709622493337) (lf 8658034753) (lf 9150593950447406153752))) (node (node (node (lf 4630585349) (lf 8855274919476792344620) (lf 4630585349) (lf 4630585349)) (node (lf 855780147877691534) (lf 15838576660) (lf 855780147877691534) (lf 855780147877691534)) (lf 1941733) (lf 3260747)) (node (node (lf 11611119757) (lf 136354072559706) (lf 11611119757) (lf 11611119757)) (node (lf 1728707) (lf 129757942218856) (lf 1728707) (lf 1728707)) (lf 16040714415) (lf 13087408144)) (node (node (lf 14563942553) (lf 1004410480452206634) (lf 14563942553) (lf 14563942553)) (lf 64327135158341) (lf 16980599027) (lf 85771570872336)) (node (node (lf 10805813393) (lf 74770817384456) (lf 10805813393) (lf 10805813393)) (lf 999919527894007962) (lf 3285391) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 105564793733166) (lf 13355786375) (lf 13355786375)) (node (lf 1581225) (lf 1044946171204288532) (lf 1581225) (lf 1581225)) (lf 1908841) (lf 3473761)) (node (node (lf 7600842263877932630150) (lf 9298167939321234718810) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 58829174300683) (lf 1044942872669356092) (lf 58829174300683) (lf 58829174300683)) (lf 7852679251) (lf 13087637548)) (node (node (lf 8043618171440365453450) (lf 14965768242) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 118761551708356) (lf 68727329235005) (lf 85772107743256)) (node (node (lf 1368103) (lf 882780299929878536) (lf 1368103) (lf 1368103)) (lf 12839492374438441811996) (lf 3293461) (lf 117658213859356))) (node (node (node (lf 756688309946753158) (lf 138550948364346) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1126004372998013082) (lf 129753781469226) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15906726059) (lf 3375473)) (node (node (lf 5570207763) (lf 12818939916) (lf 5570207763) (lf 5570207763)) (node (lf 43435743043599) (lf 7785381948) (lf 43435743043599) (lf 43435743043599)) (lf 8121147495) (lf 13087801408)) (node (node (lf 10738704524) (lf 129757338239036) (lf 10738704524) (lf 10738704524)) (lf 53332287348821) (lf 2105535) (lf 9150359763266782461976)) (node (node (lf 11342766217) (lf 129751768203276) (lf 11342766217) (lf 11342766217)) (lf 12987084341976450695200) (lf 3391789) (lf 9298167905236374257692)))) (node (node (node (node (lf 1138821) (lf 131952670539816) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 11408850964) (lf 33538124898317) (lf 33538124898317)) (lf 1990851) (lf 3473729)) (node (node (lf 9887652997286160605188) (lf 136353267253326) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11806492703664705601568) (lf 129755526299716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7584211023) (lf 3539325)) (node (node (lf 14429642899) (lf 122606686978086) (lf 14429642899) (lf 14429642899)) (node (lf 120410819158163) (lf 8707908156658962727000) (lf 120410819158163) (lf 120410819158163)) (lf 13872528070710125199448) (lf 981902379597906006)) (node (node (lf 1318945) (lf 1062972122102333528) (lf 1318945) (lf 1318945)) (lf 9150593986187843240088) (lf 17249050873) (lf 9298275989428408090648))) (node (node (node (lf 9463472261) (lf 9298023798844391161900) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 127550328553492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 7986815079) (lf 3277139)) (node (node (lf 5301739535) (lf 138553498501216) (lf 5301739535) (lf 5301739535)) (node (lf 1459221259480481796) (lf 111055640952882) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13577380161132323242088) (lf 927848735823216664)) (node (node (lf 3959660571) (lf 1826866) (lf 3959660571) (lf 3959660571)) (lf 64327672078421) (lf 16846315739) (lf 7822257235954015617040)) (node (node (lf 15100813465) (lf 74774575480840) (lf 15100813465) (lf 15100813465)) (lf 68725987057755) (lf 3326217) (lf 7822257242551085383708))) (node (node (node (lf 7305658333200028598407) (lf 7822347324439237607470) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2039977) (lf 7785381908) (lf 2039977) (lf 2039977)) (lf 13282196222757368004648) (lf 3162467)) (node (node (lf 79724190736521) (lf 122606687084582) (lf 79724190736521) (lf 79724190736521)) (node (lf 12175328519691862294538) (lf 1044943972181000252) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16577880275) (lf 954870335063883822)) (node (node (lf 51129505521685) (lf 122609640030258) (lf 51129505521685) (lf 51129505521685)) (lf 48934106488855) (lf 140754468946156) (lf 8855139800492854706200)) (node (node (lf 100617059360903) (lf 76969169551372) (lf 100617059360903) (lf 100617059360903)) (lf 778327) (lf 3375389) (lf 136349911810076))) (node (node (node (lf 5033271307) (lf 9298167921729048674362) (lf 5033271307) (lf 5033271307)) (node (lf 33539064438813) (lf 13153894450) (lf 33539064438813) (lf 33539064438813)) (lf 1941613) (lf 3506545)) (node (node (lf 115459056910483) (lf 1004421473555382284) (lf 115459056910483) (lf 115459056910483)) (node (lf 1974479) (lf 909834883042984004) (lf 1974479) (lf 1974479)) (lf 7986667575) (lf 14631329882)) (node (node (lf 86441664369572614215221262) (lf 1004413780731969604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 53332287348761) (lf 2056383) (lf 9298023787849274884120)) (node (node (lf 15637749897) (lf 882782497342455820) (lf 15637749897) (lf 15637749897)) (lf 1153045214564909216) (lf 3162419) (lf 94569274638376)))) (node (node (node (node (lf 1204359) (lf 8265123222106065813544) (lf 1204359) (lf 1204359)) (node (lf 11068532865973856059404) (lf 409620) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 7852597349) (lf 3178821)) (node (node (lf 10537246859) (lf 131955623329876) (lf 10537246859) (lf 10537246859)) (node (lf 1597507) (lf 14093811794) (lf 1597507) (lf 1597507)) (lf 7449927727) (lf 3441023)) (node (node (lf 1253401) (lf 1004413778718703654) (lf 1253401) (lf 1253401)) (node (lf 8929188018558074372242) (lf 127551134302300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17249018073) (lf 1135026965952036954)) (node (node (lf 6509830173) (lf 127556167565416) (lf 6509830173) (lf 6509830173)) (lf 1794139) (lf 17249018081) (lf 7822176177757792567324))) (node (node (node (lf 1613957) (lf 123156845821996) (lf 1613957) (lf 1613957)) (node (lf 11437512784544503578646) (lf 129749620326420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16040927463) (lf 3391835)) (node (node (lf 9731956875) (lf 8855446078252865290324) (lf 9731956875) (lf 9731956875)) (node (lf 1026937276495052932) (lf 129749620326450) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192107241) (lf 1008913529116033048)) (node (node (lf 10537361547) (lf 13289119814) (lf 10537361547) (lf 10537361547)) (lf 64327672045637) (lf 16846119099) (lf 123154966773776)) (node (node (lf 319523) (lf 9127297032) (lf 319523) (lf 319523)) (lf 68725718605853) (lf 3293453) (lf 9297996768450533867548))) (node (node (node (lf 9740061023700435124228) (lf 138550679928886) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1531963) (lf 91265639530534) (lf 1531963) (lf 1531963)) (lf 1117024664621465768) (lf 3342691)) (node (node (lf 9731940489) (lf 12818907144) (lf 9731940489) (lf 9731940489)) (node (lf 1941707) (lf 1044946171204288572) (lf 1941707) (lf 1941707)) (lf 68727597867109) (lf 13087719478)) (node (node (lf 51131384569869) (lf 122608700391484) (lf 51131384569869) (lf 51131384569869)) (lf 119311441748167) (lf 16980590828) (lf 6862945483724127797272)) (node (node (lf 1035927981128999046) (lf 1044912086343385100) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1827031) (lf 3522845) (lf 8265096193911231774748))) (node (node (node (lf 9597722763) (lf 116561118134336) (lf 9597722763) (lf 9597722763)) (node (lf 68723839311917) (lf 15838576690) (lf 68723839311917) (lf 68723839311917)) (lf 13429788193594314407980) (lf 3277173)) (node (node (lf 10182981044251920580612) (lf 14965686292) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1843345) (lf 1044942872669552708) (lf 1843345) (lf 1843345)) (lf 16577880247) (lf 16913031292)) (node (node (lf 1564833) (lf 1062972120760156228) (lf 1564833) (lf 1564833)) (lf 66526426865689) (lf 9445859000902036996286) (lf 136349643374616)) (node (node (lf 58827831894059) (lf 76971988451340) (lf 58827831894059) (lf 58827831894059)) (lf 942183) (lf 3408183) (lf 8264961092519480180776)))) (node (node (node (node (lf 1597587) (lf 8855256905078282829868) (lf 1597587) (lf 1597587)) (node (lf 129753983303820) (lf 14093533204) (lf 129753983303820) (lf 129753983303820)) (lf 7852564549) (lf 3293509)) (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (node (lf 680003) (lf 14496464984) (lf 680003) (lf 680003)) (lf 16040943823) (lf 117660831105059)) (node (node (lf 10330573015638421454856) (lf 1044957720237375526) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 48933972369477) (lf 8389615675) (lf 1117024662070427760)) (node (node (lf 4362346513) (lf 7231754255613330292744) (lf 4362346513) (lf 4362346513)) (lf 104576584825608357357961242) (lf 9482761497348356702400) (lf 7822194192156302082076))) (node (node (node (lf 4765048839) (lf 8265096202707324796972) (lf 4765048839) (lf 4765048839)) (node (lf 1581239) (lf 972885277557686292) (lf 1581239) (lf 1581239)) (lf 16040911015) (lf 3318163)) (node (node (lf 13892706443) (lf 9298276022413756923988) (lf 13892706443) (lf 13892706443)) (node (lf 963883583311200390) (lf 129749620588594) (lf 963883583311200390) (lf 963883583311200390)) (lf 17248952553) (lf 981891931620196380)) (node (node (lf 14698111123) (lf 15571083368) (lf 14698111123) (lf 14698111123)) (lf 119311307530437) (lf 68727732084797) (lf 9298113855443775946768)) (node (node (lf 1876137) (lf 9127755784) (lf 1876137) (lf 1876137)) (lf 68725718556701) (lf 3522833) (lf 8855301932278463594524))) (node (node (node (lf 92919001391241) (lf 8265006138411358617658) (lf 92919001391241) (lf 92919001391241)) (node (lf 138001260044443) (lf 11408998442) (lf 138001260044443) (lf 138001260044443)) (lf 7315742763) (lf 3260781)) (node (node (lf 1204243) (lf 1004411577682149384) (lf 1204243) (lf 1204243)) (node (lf 1613965) (lf 1062968266563715132) (lf 1613965) (lf 1613965)) (lf 13724918087124272316500) (lf 13087752250)) (node (node (lf 87971467575436) (lf 12818546748) (lf 87971467575436) (lf 87971467575436)) (lf 8191327264458147414166) (lf 2105595) (lf 6715389545532692463640)) (node (node (lf 162730472685576) (lf 107761535320076) (lf 162730472685576) (lf 162730472685576)) (lf 53332555800609) (lf 3522847) (lf 8265123215508996046876))) (node (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (node (lf 516155) (lf 753724) (lf 516155) (lf 516155)) (lf 16980484331) (lf 3424633)) (node (node (lf 3691192343) (lf 122608834625556) (lf 3691192343) (lf 3691192343)) (node (lf 50033618231379) (lf 1044942873474957380) (lf 50033618231379) (lf 50033618231379)) (lf 9150697582724241866934) (lf 1008919579315667022)) (node (node (lf 1564827) (lf 122608834805830) (lf 1564827) (lf 1564827)) (lf 119311441764505) (lf 8658067553) (lf 8265123213309972791320)) (node (node (lf 102815948431499) (lf 882782498953134092) (lf 102815948431499) (lf 102815948431499)) (lf 1925349) (lf 3391803) (lf 9297996775047603634216))))) (node (node (node (node (node (lf 286739) (lf 116559507521576) (lf 286739) (lf 286739)) (node (lf 1053944578930204810) (lf 76973599326220) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1892547) (lf 3375425)) (node (node (lf 9887652990688889487364) (lf 9298239982621621616704) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564855) (lf 118760409858116) (lf 1564855) (lf 1564855)) (lf 15906676909) (lf 3375485)) (node (node (lf 12282175639) (lf 14966226964) (lf 12282175639) (lf 12282175639)) (node (lf 133605092925651) (lf 1044953867785830488) (lf 133605092925651) (lf 133605092925651)) (lf 13872528070710259515496) (lf 1008922877850550356)) (node (node (lf 1564815) (lf 122609640112210) (lf 1564815) (lf 1564815)) (lf 136903762026649) (lf 8657969249) (lf 9298167903037351002136))) (node (node (node (lf 1409392645) (lf 9150422824656682041388) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 950292) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 1876165) (lf 3293515)) (node (node (lf 6346382602072256233604) (lf 138553095848026) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1613893) (lf 15570206824) (lf 1613893) (lf 1613893)) (lf 8855513644349823500462) (lf 954870333050617872)) (node (node (lf 14563877001) (lf 1062972119015325738) (lf 14563877001) (lf 14563877001)) (lf 46734814781461) (lf 16980599019) (lf 7822122127965194256400)) (node (node (lf 12953329821) (lf 882780298318872584) (lf 12953329821) (lf 12953329821)) (lf 1126021967331803290) (lf 3293443) (lf 8855256896282189807644))) (node (node (node (lf 11208351879) (lf 116559910174766) (lf 11208351879) (lf 11208351879)) (node (lf 1581209) (lf 972892974139195412) (lf 1581209) (lf 1581209)) (lf 66528037642343) (lf 3490145)) (node (node (lf 1187857) (lf 9150666044325327929434) (lf 1187857) (lf 1187857)) (node (lf 12175328519692063694914) (lf 1062957271447273532) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 7852679219) (lf 878301994572759086)) (node (node (lf 1286173) (lf 122608700391474) (lf 1286173) (lf 1286173)) (lf 14295908548) (lf 68726792364093) (lf 7822122132363240767512)) (node (node (lf 30239724216359) (lf 882780301540491272) (lf 30239724216359) (lf 30239724216359)) (lf 1826911) (lf 3326229) (lf 119857237147676))) (node (node (node (lf 756688309946753156) (lf 9298113878533520130106) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 35738222026797) (lf 882798991627550762) (lf 35738222026797) (lf 35738222026797)) (lf 16040943787) (lf 3441009)) (node (node (lf 5570453523) (lf 14966423564) (lf 5570453523) (lf 5570453523)) (node (lf 12322920488879339913230) (lf 1062977062656868412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8121147479) (lf 13826023502)) (node (node (lf 270359) (lf 12818743356) (lf 270359) (lf 270359)) (lf 66526426882133) (lf 2056439) (lf 7084387477402337886232)) (node (node (lf 15637749927) (lf 9396191244) (lf 15637749927) (lf 15637749927)) (lf 12987084341976450662432) (lf 3359023) (lf 9150666010240467468316)))) (node (node (node (node (lf 1204357) (lf 136350717116456) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 882798990016725012) (lf 59927477723179) (lf 59927477723179)) (lf 1089999768121016514) (lf 3506497)) (node (node (lf 86321394720907) (lf 117661971955796) (lf 86321394720907) (lf 86321394720907)) (node (lf 11806492703664705601568) (lf 13154287684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7584210991) (lf 3359103)) (node (node (lf 12282159239) (lf 122606687060006) (lf 12282159239) (lf 12282159239)) (node (lf 133604958691475) (lf 1044953868591235160) (lf 133604958691475) (lf 133604958691475)) (lf 16712130793) (lf 1008923977362178134)) (node (node (lf 2214830105) (lf 122610042962008) (lf 2214830105) (lf 2214830105)) (lf 1117012018962530456) (lf 17249050865) (lf 6862945485923151052828))) (node (node (node (lf 1122437) (lf 113261241024556) (lf 1122437) (lf 1122437)) (node (lf 11289920813158002606098) (lf 107756703416340) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7047274567) (lf 3359063)) (node (node (lf 5301723147) (lf 138555109113976) (lf 5301723147) (lf 5301723147)) (node (lf 11953940565910645915652) (lf 118753161871410) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13577380161132323242088) (lf 954870333587488792)) (node (node (lf 6107144219) (lf 1564732) (lf 6107144219) (lf 6107144219)) (lf 64327403610181) (lf 16846315707) (lf 105562780467216)) (node (node (lf 12953329809) (lf 91268592222216) (lf 12953329809) (lf 12953329809)) (lf 53332555816989) (lf 3178765) (lf 8264979100320919928860))) (node (node (node (lf 1122313) (lf 105565330604086) (lf 1122313) (lf 1122313)) (node (lf 2039961) (lf 127551134302228) (lf 2039961) (lf 2039961)) (lf 9150666052579048063144) (lf 3228003)) (node (node (lf 9731956877) (lf 122608834625599) (lf 9731956877) (lf 9731956877)) (node (lf 14698504331) (lf 1062958370958917692) (lf 14698504331) (lf 14698504331)) (lf 16846315731) (lf 963877534318641198)) (node (node (lf 33537050976269) (lf 122610042732594) (lf 33537050976269) (lf 33537050976269)) (lf 65426781003847) (lf 140754468946156) (lf 9150287705672744402968)) (node (node (lf 819750800968704134) (lf 76969840640012) (lf 819750800968704134) (lf 819750800968704134)) (lf 778319) (lf 3391773) (lf 138548935098396))) (node (node (node (lf 5033287691) (lf 9150666026733141884986) (lf 5033287691) (lf 5033287691)) (node (lf 68723570860077) (lf 14496235570) (lf 68723570860077) (lf 68723570860077)) (lf 68727060930605) (lf 3539313)) (node (node (lf 46731190542357) (lf 122606955347988) (lf 46731190542357) (lf 46731190542357)) (node (lf 1695889) (lf 7969939303522319876164) (lf 1695889) (lf 1695889)) (lf 16712130803) (lf 15033983072)) (node (node (lf 1319067) (lf 1004418178778546244) (lf 1319067) (lf 1319067)) (lf 66526426882073) (lf 2023663) (lf 116558433779736)) (node (node (lf 15637749897) (lf 891789696731414540) (lf 15637749897) (lf 15637749897)) (lf 843877) (lf 3227955) (lf 8264916056523206393896)))) (node (node (node (node (lf 1597575) (lf 95669054717996) (lf 1597575) (lf 1597575)) (node (lf 11611234445) (lf 491540) (lf 11611234445) (lf 11611234445)) (lf 7047258181) (lf 3195205)) (node (node (lf 11610988683) (lf 136353669906516) (lf 11610988683) (lf 11610988683)) (node (lf 565315) (lf 14496268376) (lf 565315) (lf 565315)) (lf 7449731119) (lf 3506559)) (node (node (lf 13745439023113) (lf 1004418176765280294) (lf 13745439023113) (lf 13745439023113)) (node (lf 8929206034056095482002) (lf 1062977063193772136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16712016089) (lf 1080987068958376032)) (node (node (lf 2214797329) (lf 129757338304620) (lf 2214797329) (lf 2214797329)) (lf 51133398278219) (lf 17249018049) (lf 8264898035527627112476))) (node (node (node (lf 1105927) (lf 131952938975276) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503480342) (lf 7785119764) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16577798375) (lf 3490139)) (node (node (lf 9731956871) (lf 9150593983432754987092) (lf 9731956871) (lf 9731956871)) (node (lf 12027736546106338197510) (lf 107758314094642) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194349) (lf 1116999920173121560)) (node (node (lf 12550643867) (lf 14966898758) (lf 12550643867) (lf 12550643867)) (lf 51132995510293) (lf 9298289549712696230074) (lf 131951059927056)) (node (node (lf 352291) (lf 107761266884616) (lf 352291) (lf 352291)) (lf 68725987057749) (lf 3326221) (lf 105563585773596))) (node (node (node (lf 9740061028098481635332) (lf 8855446061760190873654) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33539064487979) (lf 91265639612454) (lf 33539064487979) (lf 33539064487979)) (lf 1117024664621449384) (lf 3211625)) (node (node (lf 10805715085) (lf 122604673712136) (lf 10805715085) (lf 10805715085)) (node (lf 1663117) (lf 1062960569982206012) (lf 1663117) (lf 1663117)) (lf 68727597867093) (lf 927848737836482614)) (node (node (lf 85837127663781805736280084) (lf 122608834625596) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 135804250415315) (lf 17181941996) (lf 92369177608216)) (node (node (lf 1035927981531652230) (lf 747674510131773452) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1827023) (lf 3359007) (lf 8855392004271011168284))) (node (node (node (lf 10403029131) (lf 123158187999296) (lf 10403029131) (lf 10403029131)) (node (lf 68723839311901) (lf 950322) (lf 68723839311901) (lf 68723839311901)) (lf 13429788191944845590572) (lf 3309941)) (node (node (lf 10182981046450943836164) (lf 12818284564) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1974417) (lf 1062957271447470148) (lf 1974417) (lf 1974417)) (lf 16577781975) (lf 954876383787122766)) (node (node (lf 1826977) (lf 122608700784708) (lf 1826977) (lf 1826977)) (lf 66526963769369) (lf 2105473) (lf 138548666662936)) (node (node (lf 90068884478223274941366282) (lf 1044912086343712780) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 942187) (lf 3424567) (lf 7084387486198430908456)))) (node (node (node (node (lf 873778601320824964) (lf 7084387488397454164012) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11142328850567594852366) (lf 14496235540) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 15906709733) (lf 3342661)) (node (node (lf 10537279629) (lf 136353804124246) (lf 10537279629) (lf 10537279629)) (node (lf 1614019) (lf 15570108508) (lf 1614019) (lf 1614019)) (lf 16040943791) (lf 119859854393379)) (node (node (lf 10268893321) (lf 1062972118746890278) (lf 10268893321) (lf 10268893321)) (lf 64327403610195) (lf 8255332411) (lf 1135039060579942512)) (node (node (lf 6509830161) (lf 765686706262409224) (lf 6509830161) (lf 6509830161)) (lf 104576584825608357357895706) (lf 3162371) (lf 8855211860285916020764))) (node (node (node (lf 9597689991) (lf 9298113870836938735660) (lf 9597689991) (lf 9597689991)) (node (lf 1499305) (lf 107758314094612) (lf 1499305) (lf 1499305)) (lf 16577781927) (lf 3375457)) (node (node (lf 11745222791) (lf 9150593984532266614870) (lf 11745222791) (lf 11745222791)) (node (lf 1035941177349128326) (lf 7785381938) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1153054011731837160) (lf 1008913529384468508)) (node (node (lf 12550627467) (lf 1564788) (lf 12550627467) (lf 12550627467)) (lf 118761551708356) (lf 70926889492573) (lf 6346382606463792283672)) (node (node (lf 1417349) (lf 1044909887320457224) (lf 1417349) (lf 1417349)) (lf 12839492374438441861204) (lf 3178773) (lf 9150449837458353291292))) (node (node (node (lf 684626317392527492) (lf 8855301948771138011194) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 104466155389082) (lf 118758665027626) (lf 104466155389082) (lf 104466155389082)) (lf 7181262891) (lf 3309933)) (node (node (lf 1543675923) (lf 1062972116733624328) (lf 1543675923) (lf 1543675923)) (node (lf 1941645) (lf 118755041148988) (lf 1941645) (lf 1941645)) (lf 13724936101522781798484) (lf 927848738104918074)) (node (node (lf 10738704538) (lf 6376095804) (lf 10738704538) (lf 10738704538)) (lf 9076798002144061472918) (lf 2105591) (lf 6862963498122637312024)) (node (node (lf 162734700568584) (lf 118756651761676) (lf 162734700568584) (lf 162734700568584)) (lf 12987084341976450695256) (lf 3162407) (lf 9150566931048665137180))) (node (node (node (lf 13624500363) (lf 8855392024062220468288) (lf 13624500363) (lf 13624500363)) (node (lf 516151) (lf 15570108476) (lf 516151) (lf 516151)) (lf 15906726061) (lf 3449251)) (node (node (lf 5838675991) (lf 122609103093780) (lf 5838675991) (lf 5838675991)) (node (lf 63228026200147) (lf 1062957271984472132) (lf 63228026200147) (lf 63228026200147)) (lf 2039929) (lf 1080977173353726030)) (node (node (lf 1826971) (lf 122608835002438) (lf 1826971) (lf 1826971)) (lf 136904298930391) (lf 8658067521) (lf 9150566928849641881624)) (node (node (lf 129205167038635) (lf 945832893736435724) (lf 129205167038635) (lf 129205167038635)) (lf 1990885) (lf 3440955) (lf 105564391079976))))))
set_option maxRecDepth 524288 in
private def p15338 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x152a345c3c91659059e27381668d130a245b84053852e014a2bdc57b16b111e601384788d0b106459c468388322cfa13dc27b169118c61e986308cf30f2c5c7466b804a2db2146c27b05190ac614b82b08caf0a5c5a9464980562d9231ec2990cad18de2c58b44852300ac342421f84f60a420fcc281043d06de0db81f883ef06dc0fb4613833a2c821f2c3c907c90ae614c82b8846f09fc11b41cb836a072a110c28104410b2e14d82ca846306e4118428b84f60a2a156c29705590aa614b82a8856f0a6415b4301853a0c021cfc3cb073d176630985d88c23184c30846038c26180a2f5c6130bd516f630985bc82db19240b645d38c92174a302c6490c6d16ee32485ba8b9719242e545b78c0a16da2d6c6050b5917ce30285f2801318f400445b58c7a16d2334c66b0cd119d634586888c6b1a2c31a45fd8d1617f22f2c68b0bc9194634886508b4f1a442d346338d2218ca317c6910c5d18a634886288bf71a442fd46638cc619d231dc6630c7518e633c86388b6319e42d8464d8d0619322cfc6830b3d18ae341862a8ab71a642ad468f8d26156a32ac6970ab5194e34a855a8ca31a3c2ad43f98ca20fe2327c64f07f1193632683f88bbb19541fc45db8ca60fe20b6c5db02d917662ee816c8baf17640b645a78bae05b2004c5a70011167e2cf800884b309f412c425b84fa096a1d0c3cb07410e761e5839c86a70f341a942e7879e0b9a164c29b05910b3614d82cc858f0a6c1634303853a0c0a1f1c3c907c50f7e1e483de87c30f241f0431d86620c7251ec1a114792e4e0f18b92971b0a145c642b5853e0ad25bec28516f92dd604f8b7496af067c5ab4b438b162d0a5b3c45f16cd2cc614b8b30970706a41f64475851211d2299c2850a65089e1448226845b0a2411642e987ae0ba21d1c3d307450b4615182d084770a1c11d4261850a098212fc28504bd0c5e152831686270a94189436187aa0d821afc3d506bd0afe15082be85770a8415d42bd85420af21adc3d506b50d761ea835c87530f4c1d443a587a60e921d3c3d3074d0b0615082c08cff10945c14311854a0c420d3c1a70b251726321867f0b9108a60e781d5087a08a25d2c02b055d2e8e07b8b63055d178633f85e08bef19fc2fb4ba189ba0abc5cfc61d0ced2e760718b889737069c1494b978b8a19da160c04b08820b02577c0bf0176007a157c297055d28f61e4858b07c527865108a7d029e278218fca3d063e0ccc1978a3a948f09a45cb4a3d948e0ca41928a3c948f291c19d8aee973314a42a84b9787722e125cac289017211d25c9c02f17022e461fd81c296bf04b40ab4631828202d40c541678b060f345c782fd0c6618d4348868b0c7e18c45af816706a5175630985d4970b06845c24b8f8262148c17e839c971b14ac13043e787920f9a15ac03105692e2e21d84528ef30dd41b883670ef119f633f867c96c30f240ca83b907c52c162138b60949b293457c832716092e2614b802b01ea2d8c1574b87920e262c1938976952b2a3c513832715292e161e4858b07c62d1c1474b838066086c0e149d79416275c0a78a5684c70a141314b8180860752188c3d307aa0c425bfc43f087a15d2117c1b9045d2df6295826296f711740db820f16750c56152831496f310ec0e84b75834a2dd2132c28504c92dde142852b04c92dd609b816096e711ac03f820684570a2411549d993b2276c10789e4889b105c2264b71844e128e251849f081d0aae14b82aa96df0dbc1b688aa96db105c1574b6b80520ac25b4c16f02f204a25b3c1b700e607e2158c41b0561187631e861c8b8b18f42e24b65852e0544598868516c7187c2e3c6050b8d2d8601a81c2963f110458f4b5f86e20f8a5aec59b03660a4a5adc48f050202ac10f45938b260a4a5acc48f08de12c2146c57f05192d5e1e4858707c92c9e0d782928a4f106459345138a4e16342ba450f8a1e144c2ba45ed8d0617b211ac27f0469014e01282ad00a616ae2d5861696ab108c0e14b4384f62d0a5a9c02505592d462118b4f842e2d3601981c28bcf1a442f34b4b8c82173e34585ce8a4f149c292840e96930f240d08b4307ca2d1e30786478c92191a5a2c27f1687068414843ed87a20fb25a0c0b902cb06bc06d416382c605bc0b24b3b87f22cec23b46858676038c07b45ab8d0a16aa2c7c58f0a992cfe2a08476967b0fe459dc6590d06193259cc5410672137a2e1c45b08e5169630d85a50b8603da59bc6190cb719e432d4b358a86137a599c5a50cea137a598c41d00560cec1584b2f8652039407b4b2d832a05b41f185d70d2218fa595c6630b8511e60a8808c88eb126c115406780f2029a032c067001601921f8c47907e211d2592c45b08ed14ce29982608c470a24114455787ae129417445558aaa15742ab45e3964a178a310c6830c4516862d0862096531a0c2f14b278a8611da316c5a50c59195e21782b68b47168c32b45f18b4a17c2592c6830cb1189e16d821c844b0a2411245a98b52189a2efc6830bbd2c8e14f82b48b7315f42c3847082231914087c66b0b7104360868111003d042e087810b003d040e0828103003d0a4e1418292964302ac0654b1f80960752147c27b051d1dee1b9837106ca1dea58ec17302f6058258dc5650aba04dc1314a498aca158c023804903150c7618e832b14912c66109820f13b1) (q (ReplayFast.packedGroup 6 0x96c05080b900f22fdc0e2824503e2020c46488cb0f06210411e885716e617d42f285070526085413c850d0fc5141e42081f1010621ac137821484b72d04050824716ba115412488ab035e02e45a0807917ee09142838681047a11540e280830526191c3f787f516e617e42fa85d30bfa096c075812b026e050c3cb8815031e09e439fc3b502b1096e3f781f1040e1fec201851d04de075412d812b1491191e5a08249048a2f1c08882df0c8d1a0622a859316ba22b2323c44b1549156617a88ac8a0f1154283450d826e03aa283c2f50ee511560d78249178e02e45a0807917ee088c12280830b261434123823d0e7e065422a875b0eb215f41dd85070ab21d545d787a70ea5141e23780a10ea5115639f81af01722d045fb8245047a091c124850d0b261d3422a8bef0eee161c0ca807901060eec237875d0eca13a422587a10a86141c34086471779115639f8195048e09242868bc703e22d0404185930f160eec3b181fb08aa1da23b1c73f048e06bc1248bc70a1a164c3c5876304f20eec3c48583032a08f405c8b4100f22fdc12280830f411d3639f8195047a091c0d782490a1a2f1c05c8b4100f22fdc11182450106164c3a687890f16160c1dd85590ed22ebc3d387628e9b2d04050873f1682091412382490a1a2f1c2c9811105be051c552844b0f1a2a0239fc23d048e06bc124850d178e02e45a08bf7048a164c149873f013e1d4239fc079035e027c3a687df01421cfc075881d0e82050c3a483ad0fcd207612a826f17ae081a3efc46f01421cfa286cb410142143222ac12d04e211522acc271175914365a08079048a143410383fd169d14365fc85590a1a2f9c0d780b9168201e45fb8245052608f43f383bb075a1f7c0a180ea8fcf0b7c55047a784f21e860d7829301d604ac0ac85cf0c820f922accb41013e2f1c2868be70afa066c0d780b9168201e45fb824503e2020c2ac82930abe08f458f87a70fce1e8407581790286231c5a5836306da0d7c46047a788de20e23d0c7e704f2210a2acc5590f4211bc13c87e68f43209c13887a08ab31e9c23788270ab21e8222ac455176d1e9e3f3886f0ab30eec5db812d08a914365a080a10a1912b632186450cfa19a4256850a8a1b06bc5e18293048a02e45a0807917ee08f45fc837709fe2f9c2be819b038a020c075812b07ce044432186410c8a17dc33e85cf0cd22dcc3d3850d08961fca286c50d0a162fec256c55909591e9e3d3881d077609e40ac4bfb8a8615045704bf9813e2d02075c55d1492075413180ea97cf2f9c0d7857705252f9e0d780b917ee071411e8be697ef08ac5fac56105252fbe0508b4097cf06bc14985970b26066c457837707ce190c2fb8b7310a90ea6103840b003e03a41d44b4b832a04bc1d78b4b07c52d061228b4096e703f4274823696df1dcc5b7889c8eeb2f9c3ba4b4196822c9c05c824717dd0ea65b983a900fa04f4103840b003d2fce5f9836b114a0eb44574bf38f8a0eec4504bf182260d825f7c5610456010c0178062823b066c08e4bed875a1d422bdc51b0af51dc65f6889f06ee1dc25f6c36b06da1dd25f5c0fd17c503ae201820681d303ac074818a97d30dcc44b478d8e9e1e3413c876497cf0dc43b74be5801a004c0314be38b06066c1bb811c979b0a1409b818a84cb04dc1324b8f88ca081222bc1a1171d11565e68158822311541fd8456819302b40c88bbd022203225f0c0bf039a08aa2d3c3c906da03fc2d383e697a312945e84bdf8a36152a5eec11306bd2f6e084835e96430f8c590854897b30c5c1a34bd788ca2a022bdc57d0af52f56577822a97a70a9415183a497a3030c1154bcf827a062a596cb2d02b12f362e98600975b04b428e8bad02b12d160618b44810f021c2db861e94632b7c518833b15812f2e1fe8204979318d43204bbb851e05642e9860e977302b406441fb977607ec149816f02e62ee2317c62f0c7e0f9a5e3c599164d2ed60968bb4978b04cc09a801e976b09c45da4593835e164a5e0c48f015618fc32285e7021e19a45ad8bc101912f0e2cc8292978308442584bbf8c1e191c1f3428d84ee0a320abc191177a09c40ab4bbd877615f41f24bbb83f615742b0826502f62eba5dccbaf0ad209925dbc12d176b147412d4bb388ca080a5acc6750c1119665ac84b08b9311b4170411d87ce172408e45fb844a08ac24f820689d704441f34495835a0fb2173c5cb023907de05982e6813314d41d440918132024400f41578a3a04b413e83bb0afa06541e4863f0c8217ec2e7867504b609640ab81590a961524348806b08ba131c07184730cb22ca42f6864d03ee08bc27584950ca12ec60d580da9757123c5d54baf83f6188a5d5cbab0cde12c25d6c54b165b1754346466582e60604094457b965a0f920fcc12f076a146c1cf41f3834605720b4c51d0af6123c0f986650bce17ec0b481f89757064c5d4c589051d16ee2dd860e974f02e43114b8f8b160a3a5a5cb4b02b12dc62c5828f168e0f925b6c66909652d965cf82a88cdf18443374b598cda0f9a2e5c5cb0c1d05a60b4825a96a71a640304b4987ca19b6323866c968b12943114b3f863e2a5259cc51b07392cb62a58b218cea19022d3c5a70c7d1a6601f80410315002600485da8d2f05b432a45bd819212c42de866e8d2b10745d04693864a2862348c5490832) (ReplayFast.packedGroup 6 0x244416c88f285c70b8c479438d81c62432171c323082e0c44157861b0cc60b8a1a6c1e900c50c8e01588f285c7243447985f512410b661b1856307a20f540bb817f0ae20f4c222891b05c6245416c88e302ba05443e287c90f8e0dac28c839a85c70b04466891b12420d8c2b18571088a141428c82e286230c8c1a6831907a20f541e9853d06760cc45c38921131e0c4c18881e1071914f618c83d107aa0f4c488897712de07841998313062225c41c6c015080a0e321a6c323064e0ca44bb4323869a0c641ff831106450d361a683238646264c194898686470ce4191898a869b0c641ea83d3069a0c4a1fac31900690fbe08a878117410b061ea83d7126e0b0448542e589fe04541c84233885e10c421482330f0e0fd4172878d122610b43cb83ef11e510b609380310f050fbe011842f0862172421482330f0e0fd4172878d122610b43d0832907dd10b60f083d107aa0f4c19e8313002a0e360ea824104860e321f7c431085e10a43c689570b920fbc2dc81530a8a19ca1fac42f086223cc1fa833b0b910fd621784310b9223cc015842f086210b421583ef07ea10a41ea83d71742140c3c5802b055e186c33184df17421d3c1ea83c707ae0b0429e86530bee252401582af0c2a17b4071822f16e62e2229ec3d707aa0b0429e89568e9f0f541eb88cf05822332119c233085e10c42e4850506c615c422285630a3210a43c483d10f0a1d3c2dc4789830a05dc094824b04821d745c08912846723cc21784310b9214143d383ef07ea137433885ed085204643cb875d122625243c480e304651e9e21784310b920cb42dc47a187aa0f5c48b82c112f11e5e1ea83d711ba0b04469478d87aa0f5c15d478b8576244a3c4c1e517011dfe03c82048c5b265c4c9854712d118960aa808a8bb7095c2ee45a984ae15142ee41cb886200e40ed81ca89d7119410343dd8342162c10f8b4714790f6e1e883d5024e0e421cdc7cd075e22aa1ccc3d507a60cf43bf434d801e2c8a1a5c4eb0195001e1cb829b03ae18942d4862d0bb6001c18142e587aa0f5c218842f12220b044b542e387a20f541e383d307ae223445588a5113e0b9417183dd07b60e6c1cc834d06961a5a3c3c3d507ae2464160897a8f0707943b145c987aa0f5c49082c112fd16e61ea83d7086210bc48d82c112f91696232848a8783020c2e440e7872e039a155c5a505550efe30c865b0c3618ec2dc83c1077e063c29f834e8b73066c2dc834e8ce713143b48b2e8bcb1794339478189fe0e423bfc3130622003c1ff8b228ebb0f541eb875c8efb2ccc30d4767811616cc59580f888d70f441e987db11660ebc45c407f87a60f5c03f846b05a11d3601380e5053a0c9c3b38b6a86a300ac3a68b30869f0d441a782e505c61a5a058c013014d02be05780b10b3d1dde07a8769972e137a3a7c17702fe0f4c3bf83af02be1d3a3a4c7490ed21df41dd87808ed30ebc1da87868e9b1d3430f476796c603c2306c589091a0674306821e8ecb161c5ab866d8cda12ca145c589051518365b6860c8ec7010c0314233846608ba3aec04505791d6e1d687d28e9709dc13887668b57116c20d85aa8e931d245f6874a8eb30fdc18147558a520e8a3a6c5c701e9195627d8bf083fb07f409f825e8c8f08c4148827109bd132e0c98bba81cf039c26583028bf317e432a4617800a08c22f9c24b07251776434886d075e1ed22ddc6630cb916b611885f30bb916ae1578b3708e5113619484c51669075e03683970599015e484864700ae113402b81d7004a1d64484444d91aa0084472405780ae0784484405780ae11322d1c5470f9d11360eb89090eaa0a24143828503a2100c0e780130412087416d893083af0b7449840579212191c4788909054e16ac3a6805711aa195c30a85ed050a0a2414381d903a2100c0e780130412248c49580e3127e24bc26385ba80af235448482a70b561d340eb86570c3e16b402b803b1269015e48481d7126a015c08a8909054e16ac3a686570c2e168c143828303c2094c27f844d127516ae48482870512079c5bc4055804a0abc2d580548eab0a1c14481cf00161d523acc64711a91d561438289172207423a9c00b03851d363a68973083a26523a6c41712611cfe263854509bd1a0619d8b9c8c8f07942a545ff850a0a24235807f041117f622f82ca8beb10542fa45f9879e02cc0b645f5898e17d20ebc2870512110402581d68beb141419984dc8bcb196c23b4035806a109c59145d3850a0a245d945bb84ae08c22bec15101ed0ae6217803b05711136217844c8ab3131c26e454b850e0a241b7c043039d04ae1b7812a8a1b09f428e86508a0f14742a544ed8b7e03d2237c1090251115604f83a9834a05821a9c57d164102de05a80b7003d096e2ca8b82826b04d4099825980b6016400f42238b76087a10ac12d0a3a09620f8c5910912154a080c4ed020208da075c1af017203ac5fa8622825703fc273835281d72d0405081af0172164c5a08245178e11545ae82150136027c075855908de20d2075c07917ee088c0e2824901060a0c42088c911961f8c13c82470f06063c0f88293047a215c0758b730256050c2fc88c30ba61cfa0f8c18f108209e40f8820710d611a45db812d0bfe18042fb85d316e6056442b83b517c2230c1e983a8842b091c5ae8593168206bc1248bc708aa))) (q (ReplayFast.packedGroup 6 0x6041b0409982860262296c52d0a62103a1a6c02f0699110610c8b8e857f0eec13b853e80e300bc02180708097012c22082be899f100c1fe8452899b133c266857489df13c4277840e819706740654857849e092c088422389e60dec28c40cb8446032a2e5c5cb10d918e62c388568b1b16342a643c386722cc431c83c2919f107414884c70ed123061898806913f16541c483ec8d8b007c57780430455028e051816283670a8c14f82e08147092c05141a9911a227c44841338d8a007a051c2f303520f4446081b307da157c2b2859505d60b7404f80a311a601845a988cf008a0c645ed813291a72da40af48cf86921832460c2f303520e241c0838505d60b74123809f0c1a04cc0af431391822a24551833b144104ce09c81330626199a306c88b112e1ccc44a8875100e112c30648cd87f6100c245488584820752401c4890aa903e6231848a81e702940b1400381f2000c07947f788721142227c41f0806118c287844e8f1f09ac3c7415582a2055450b47e98f22200c13887f68f7709ac3f447af8f5e1eea43bc8ad10ee09dc3e4444d883211320b3c3ab02cd07de24b81f68eb314bc3ac41d38882074a2d6c1b90b591e2602287888b5700ac2d544b5896a2212465c00f002a018a464c02f1185231e0228062886b10d42108450911b22441978331144d18e631c86188ccf22343338a94918710940e148c19182289c19a8a1891830ce419b8a8e917f064c2fe48b98172036a21ec43d03a122ce2c38b49096117f62fe886c914b06ac22bc4570251208e2fe8ba88d27141433545fd8cde1a4a039c0730bf91a561978694865320ac3ce826910450c9e4f18aa71516288c5398649153d002601e8008864b0c9c4d389a9064a26b2193c32906760c9c4e44329938e0ca44e1489f953a0cec50f4891951e2a1c1998a18911b2a54194833b1509221e22588aa910b10d420f8450901f203c40583770ead21ce015833b0d2917ce12685f28fa71f4c3db882904da2162108ca5d04222a023f5c20d163229923e9c7d304e609a441047d38f36099c3d5479f87261f4c1c847758fd61e7c13387b08afb1dd42be877290db162410f46938b1212c2333c693143919662c38658895f199c25748418b1212ba3f5c27304d220923d9cb8d10822df23d7c7b304d609dc3d747b390da09a43f2432386c60c8a253c4a704d609dc3d944a78fd609a4439435389ae0dc41db835286470c8c253472384d609dc391486f83420f9a42fc5410532217622d8b3a8afb04543ba857d06ea224a3f3c585051d1eee3dd885d04e222123dec26b0f551dc61d783b9112113461f084a688af05c422b435f910e1ef4138885e860715bc1b0835f054a0c0a253c77116dd0c8e1ad87e686230c443ba8322861f15a42b7840d09a20c3c00f4077880e129a03ac07700ea062a233c467040915f62be88aa90d70ebc097868a86bf0d7c1b040678066019a434c43508a1215e0cf83e690871e9c3ce4841827e08123f7c3bb0f350d7e3f7835e894f102c253482788c2122a40ec09f02c51a1e2b485610aa118d6286851d04e21a1c2a444a18c6a1a3a181c4a1060520562bc84d70a111fee09b8b7c86b70a94150835a8feb00b403147ef860e0e4a3f3c10d06bd1f8e03d82048fbf05e41b047d3867a0d82062c019002a0312089c11304751ed60288bea8f4f0eec13b8b84823b03f408e423581fa08d23d0c393060a0e423cbc6350c111e360978b2d17bd1e2e17a83908f1301041b041d38096074a3c3c24502211dd62be877486470c8c45b478594820efc527469789d203f434b47838086010411d47818b06066c1bb83e68163002c058408d834202323bdc2f50725115e0c080da811b162c5df8456811303a418b4001811a00040444779849204423acc13704c5199e33e86668e9f02e411246b182de05ec06d467380560cec335c4c70d29194e26380e3046118c607b8005011518be071822e8bf70ca433945a78336169a16cc3ab05b115ee1d6857a86d716245d5416984de05a20b3c36b02cd0e360ca838c86231de4188412b86d604aa2e4c417174916e601482ae8afb0ddc5f4453f833e2dc210ac271042907c629581f0851b064c146453d832a2ef2264c29716d512ae14b866a83db00bc0f64007800e247224ec4170cad111620e82ae87df17ec10043e189f62f721e3c435086e15d211ac4e9046907b60f68b54877f0cd419d8a4a873707a40324397848609340e8411b8332046a1c6c3af07c50d3e358840e864713fc5b743118ef61e143bd8369117d0c0e24e840e84f7162c13d41b38366166c1f643018ac215a42a642e3835618c412c83d3179d0b661b2867917920f82166c64b0c222d0a163c98500fe24a2117c4c7045d078e1e883d311461f1c1dd88a68257160c0cd862f025503c607280e3129901c60f18060800f23cc48d83110582001c4888323082e0abc30c865b0c3e171c30a862b0c420b6448b838d119a0f1c171839b122a0e5c180830307ee132416682c700e20b7c48f83bf01e205341a784ab0a7e11c21cdc311000e24441918417055e187c2e382d705c70e342be88e283af0e5c3ac81d6800f0b6448b83110466248448d8415098a0b7447182d305b6245448f845b000d0b6618882d912320e64488841706460e6448883d5121a0e341e88921098e0fbc5c442d985c6) (q (ReplayFast.packedGroup 6 0x5b417a864082630a7c152866681f7129419f86e901f61bb40cf86f304fa148c17a82d905e604c41d981b30a460f2c13e86f10dd6160424684e7094219e216cc0fb05b20bfc05186b885ff0cfc077838f063d0b6607d827d0dda148c0cf82f3026206ce1e586f305420a9432a81570d561bc435286d50b02123405681b2834f0bac373419f8dce0bac07d41958de60cfc15082a505b103ee0b380fa82e30cfc37441678906155207dc6f1074614e413e86f3067e03bc14a80fb0e0a1a7c38983690792059c37d80c305de1b44354848f033e18e41ad866d0c7e196422384490ca2147c2908b3a82cf0f241b4827d01de0a84152848d02ce194428f8521034e1af40ca812d16c2192c17f80c90dca1b4412380b30d66169c1f2817085ff03bc52341a7891a1a7c29c81a701de21bc32586110c8a19a40d08295051e19642598267088e112459d416781de18fc5b0886f034e1af207dc6ef07460cfc07780fb0d4a0bbc0b3848d091e1bdc36583ab07ba03220b3c33f02ce1ba216cc4e709d221c20b3c3a30a460f2c13e86f301de0a84152816707560f7c31f865109d21b5432a86ea81f704c429183cb04fa1bcc19f80ef033e18e431f80fb09ce0b6417f40fb81de18e431f83cb0de60cfc15082a501f61c0c32a86d909d20bfe328848d091e173c37b40fb81de18e431f8633033e0f2c29c83ab073e0e7417f80fb0d3a0c742748651091a123c37c80c30d9d0c7607786390c8a19a431f819f052a0dd432884b10eca139422d844916761f9c1ad80c9063903ee07786390c9618fc0cf82a1054a0dcc1ba865109c60d8407d85d9015602b41a04375891a123c1a0c34101860c721b9c0ef0c7218fc0cf84e90ca2123c36487e701910dc624684970da50da615082a509ce13a40b8436785420a8c15285670ad20f321b2c0ef0a1213a436a42cd859a21ba1aec583071902760d2809d11710d6e0cf88dc869f09c45af434185420a9436b86550df10cfe14f82a5068d0c7615082a50d8e1954367431b892e17e20b8c70d0caa1b6a077c29f054a0d8c077859702e20c6c19f86a0863705c41b180ef0b2e13cc1b8417186c60a8415280ef06ba05c41ad855f07da165c279829f0d6a1c641ba833f0d2d069e0d386e481df0c741b180ef06361254377431b86360d9c375431d8dd60d941b186ac86370a941b1834083f7123441140ef86c61034200840b080e0dcc1b4834f0e1e03bc12d81fb0e220dd438140ef86c60a7c152833f06d21aec2058407080210341a7829f054a1c0c077831d147e0c6c51d436986c607ec1b4437386e61baa356c1fb0dd10d9e37983670dd10dce1b686aa86e30dcc1b846a18e161aba1b4c6ab06d21ba234bc70b0e0d190605686a686e30dc435b45d184921b922e7c0c30d9915fe24786fe8a37146c2bf85488b2f0a84152889e899702142654587848e1b921a0c29f068114c62cb8b26892b165424a431f853e0a9454e831f068a1ba21e6c53105d1055e08481568193032407586e4847308e40ea438185420a941e483cd079e1bf435686f90702227a2bdc56f044d055e15082a507020d7204cc2a3054a1b7404c86ec81931a94372815701910e8e1d187190b0e1c721d1c5810b061c5a0d9c1970d2d055e1228017080e24240ab801b08162e6c2b08b1b040e089a0abc245014a2e6c2b08017080e2c74484822a81931b940ab80830036004405386b916ba0e8c06480c303660bea0fdc29f054a0cfa0d9c4850aaa1bd2064c0c303f61afc0c881b30f1a1b8406486de836706442e885cf021e190429e8bb90df9055e35c89150366030c0ab82f3090a007400b801b00221bd409986e70dde02140644157922a06cc23680c30802102c24581fb041606445ae83a302ae15ec38d86e10d7e09c453e457b8e2a1b7c38086fb04e215ea0abc2950e3e1a8437181570e2d0e8e15182a517a60e8c0b788b38aba0a4a38ac48d11660eec1d78714922b06cc24180c316ba0bea45dc48d0cb11afe35f83b507761c4a35fc6bf075a1af244fc10906b913ce279835a90ff06b444f475589e60dfc1ad450784e2141a252c2a3054a1d52061c4a505420a8c06182e8827304e45e9470b86ee0db443f870b09e61c0a45ac2a1054a03f407f887090ff0d8c1b6835b0e05155e061855690e31b6432a87028347068c5e6435384d60d4a3ddc355068d118e23084630ae91ec63eb887f116a1e9c45d435f86be1eec3d8827710e11eee13487ba922728c4198c331145e0cbc51b433186620ccc564461788d2098a03dc46500f50ab601582ac8293052407080f6836f095c30b81b680f713ac101807b045524465b18002921b00ac19b8ba2921702e411547eb8fd627622f1c7ed0e5601443b0411389f6044a23bc20f08ee178c5b3478d825a09c40ac4625876a1e322dcc06d0c4908be19a85b8839317b40da84c701c619342cf81c9045d242611e81d491cb10141ff845287cb09fc07e85d8830705d40c18128873f0f945e4839e91c7105c02a466d891e161c336863891bb161c5e0863891ab106c20b841d162d195e20b841d161d056e5e2815a82ab05544e5815313b500260da800882830f541eb8140810f021c32b48d38ae6158c16d84be8fcf18e45a3886c828310e415d413d828204f229ac54916b21f9a0a1c1430a6a098a29fc611051d04f609e801e8a63) (ReplayFast.packedGroup 6 0x98c0bb815f04a2108c12c83d107a6094c08a801903920504088845304161214254842905160b0c03f828d051e150409885dd11f223d412b88ee851f15ac0bf826307a20f4c4b289510b52249a146c56b02fe098c1e883d312a625a431685db058d0a2e0bb817f02be007418c828b051a25a44cb862d02a60fc400185c70cc10a3609889650a8a054c3e74131803a0c6420c85410262197c32e85c50cc6000c26f8153098e2512145c90711f223d447e890511fe15140dc84c70532106442e4019822a108c00e83d507a60f5c1a38111099e114c47284a908520c5c00780dd00322d54168820b090a0b845a8828b120e23e447d88f511de24142a28297083a131c5bd428b803a0c64145835112aa251c4ba81f112490a2e4bb89970b56261212cc56302ee0a4a0b2c0a102c900762b1856b003a0a2c2a6401d84b20074146846a803b0f441e9801d051e0eac1d887e4851f0f4c1e8801d0fc20edc3ee428b851e0a5419c828a852b241c19b82db12ed0a3e12c856b0ac60a342a8846a851b09641e883d3051a1d6c3ea428d87a20f4c1dd83b511610a2e145890706420cd4480839911f50a2e196890284fb0f441eb82fa84b305dc0bf815e84a315ac2b1855081f7112c07d422f8f7a1eda110c74b0e8209ac3a1421588f6120409941fb8506166426641f583a60f820f8c4c70832150c22e84df0ce22ca42f681b6839307ac58241a7883a0cd42a0877d056104be1da812e834b107c24541a1834a027c0ad412f825e2ce43cb828c833f011402f4195887610e4026801e802300445ea4193802214b209ec0110279056e008815a832300443624171802213ba0b5c01105c505660088258826b004409a40b7802202da0abc01109450246008809082ab004434441398022144a085c0110215040e0088102821b0044086401f8022007a099c011081d04c62a083f0823711e42a085b30b6e198c33084df07ee1a0a029c41b00a5043e07184c70b59042620e822e8203067443640cb80222bba056c0ad019503ee420866f051503be24688be819306740fd40c384be05bc45982608167098c12f84690efd02ae45687c9076a228a053c56f0ac21462035c4f10885017e0188060801310cc004401d87660ef41dc88c4803705544f0401790221e5440087a71025004600880a705ea1bba008c01d0156162405380ef063e006c00880c30dde1a943738389015a01ac0654011814e1bbc077831f0036005c008838900be02cc035c24d00d502ce00d8407049a090c1cb89af0d821b540e386c881571b94124801a814f006c05585d0813306642e5811a803b0074126801a803b1bc400e86c1014e005c04c840703aa032400d86d50d4a0bc45ca86e70d9202cc24b81c7044217a42f385f70c0e040431b86eb0eaa1bba064c017080e075400d801101921b9436a86c904a2071c03189ae803b029c00d85d101de004400b80c700c20c7c00d829f054a00743778383064a1ba2055c0ef0109029e053824f0035029e03582f70de10266121801a810b162c166406b8d4a1b0402886aa803b1a940ce80ef0b160f9c00e86450dce043c06186130d910076056834a8037021400d86b901de1bcc00e86ef00d602641ae864b0c2203ec2c98b430dc9021600d806b16ea1b7200dc01d067e03bc0ac82a1054a021408483610ace157c07d801b0906154a00dc2a1054a021408483610ade157c00e82a305f60d9c174817b003601ac36e401b803a0bec06180fb0036102c5bb855309120812042c01d067e03bc1c9831e803b02ac0ab86ab05ea03ec03586f3003a005c00d829f00220a8c35286dd05e607c40d381970ff61bc40538133091a02b435c858105c2021423685bc815704c4035833f01561ba2098c0fb00d60cfc00e80170036004415282f505fe1ba404c86a50dba028c0f880a70d7204cc1d9808513fd03ee37a813102e20ec407d413182e21bcc26b829f054a293207dc06b013102ae37582fd013101de2b3855080d70cfc37480fb02d601ac17a82a1054a04c432a82f3014610342058255027214dc1e886f3015615e428e827d09ae064c06486e50506166c175819100ee15d427183650cf619441e586ec832714741358193033a0664351419389ae15e4077828f0a6a182c1d8867d06d22052035c06b0d7105ae377833f0dd21bcc05582550036102c26b83b702d603241048abf14d2095c572419186e215fc365416b8a3a06841a9415987160c7a098c0a305fd02ae07d86f480d703ec37a833f00d60ef4374406b82620cfc0cf86af00d6064c2c3406b833e01ac1c08131067e1bdc0ca86f30af202ac36680c902b21234248849302d60cfc098870901921a6c13886f30af2147409680ef052a192c34683e30a921a44283870709a6193c17c865b0d4e132c239416b84e214fa0acc5790a3a09f42ad8611051902ae138851d025a09f414f82a3092e156c34785d50cea05641e0850680d7067c098819504e21bcc2bc851d025a09f419f829501860bbc17686cd0d4e1c240c880ab091e0b640b5855b0c6a17542f5860309aa05641a78b5b04420854035802701be07d40e484ec833f04c40ca82710de615e428e812d04fa0cfc0c788b5033e1b340d986f705b20bbc05586a685b303bc34582eb0e0d06ce1e7831a833f0cfc45a818f01de030c06486f7170a0a341e787070c1e)))) (q (q (ReplayFast.packedGroup 6 0x14e5f28322807700ec0294299830a04c408f87f480130a6400442c98ffe021440542bd95d62b1c51a80f115690aee15d82bd058f0fec3a94203840608041fe800d0385076e53f89b503b62942108c7eb04222762162c1cd003d09d6110875084cf099c43e826f10b1099e13a826710c90b064f1820d14c50ac620b82ab88262a32003c007068d0a9619d8350851b01f4103420988462d3209ac5810a15034e0818208811f0334069802d026a023c146417182e21462151c1c909150a861c882a107250496092815c830f05d40c380da809301240e7417f8512089c311804702fd0646009819083ab0d8c268417f82fe07520c8c00b03210a861ab8346838b07141a3429f8fb222dc3d388bc853b03a418a429586760ce4578428f89f213d4099428d820604c203dc07b044d0a2e28885150281055e24f81570eb2081a13ec687104d09ce0a8891084bb1eec1c842598ed203da128c8930ee21f0a11cc6b1075108ce21285a4846310fc11c4209827604c20c8c0150321057e0bd817302bd06d610481b50f6d082613a82730f9d07ee0fd827504e61f6a0fdc88304f21ee20dac27910f906262a08547150504f601385c50b6a18c2008c1ef0021048e2b683a680bf117423b40118062017c16e82db0022019409e82fb097a07b4021803f08ea07ec210824f08a606242678013043a082412e8123036908be0368151004e1d9a0fdc2db05ba004c210856d049e07ec10e422d88b60a6c20c84c5167a170a0fdc453099e06241428208827b0bcc43f81108023017c0188043002a0bdc21a80110842114420180d905ba0b6c0098b05027a082410e413d82220a140c2821d04ba05da040c0b7003e0c5c049813d059e020202fc03100c6215c17b805e83cb0eec1d687c683c704ec00f40c18842078c01882d305de0ba4060806083c71264434419784ce02320b6c1ab017204c2080c051032e0b9c080412d8b220fb2039c0cb045901260248047026101be07184c7083a2cc41a886150c3e186c2f686210b8e198c317823100e60a442ac84df01fa04b45da818f0af21804312816d00de0b220ebc33b05222d8c2224007800e07ea0e4c00708c5068e00381a280eb001c03a41c5800e13320dac00716a5062e003844e8313001c1e340e9800e03a20c2c0070d3105fe0038b7e82ef001c2874139800e04e20a0c0070ae904c6003818a8113001c2668088800f001c49c40f5880a0ffc22840f1883a1a02073c72f0e461cea03fc0e3029e03c2034c14f0e99007621d8450800f001c00e81e1160a03cc03f401d80d20d2400e4069800e00741e883d507a601a40f2842d0086049c1c888cb068e0c5c202824303a901a603482dd02ee05fc0ae807f8ad6158c2a880e680d301a403f88f3125a24f420b8941003a0c64154861b0cc6187c2e384c70522137c0a3853901cd01a603f893d000e0714160801d06320f441ea897711b6105401d88f30046251c0dc80e3098e01a42df867101ea0b9426e4069853208cc1e983d70b42167c326863d00d2116416282d112d901fe003801d07aa0f4c28b807f03ce10ec5c588e508420d1c18b8015110903c601582aa81cf0f441e980ab03c60ebc1d687ce80ff0f441ea85170721015626381a68033137c1fb8526800f00640f581e900fe001c4a088f311ce24cc324892c800f00640f581e9000e01fc0738039003a24f40ec831905be03c40638131082601544994131932e25d420a805481e3158c00c81eb0ae60b7c25f827c81cf23cc47088db11ae00ac32484c711a2069c16f88de80ff234c16e818907a205dc1eb80db05f500f611787ce803300f41b1856b0ac615440bb817f0032057c4798007127a096400e8319030a0f442b883d30476098c03f84ff070e1d2409880f1082e00ac2e4861f0c36171c33181410f5e054c07380f70a8a038c4a9414192d215644a241318ad605fc1318571030a08ec1b181b504660074582833d05b60b4c105813112d225144ad896512b2131c14e854108b6105459d41318ad6158c2a883d10f5e054c07385450c5903c62b585630aa20f444aa89770f5e054c2a280e78f321ea43e081db0b16047203fc03d003223cc49e801d06320f441ea839107b6045403f8153000616fc59585c50c4218ac30d867701ce03c42e48977082a1cfa078c8d7093a251a073c01d06320cf416d82d305ba03c4073894d11d2075c4a540e7803a0c6409880e7130a11344c1413193162624263868480ff007418c8969128a2364071802306a203d44aa85bf067a0b4c16e86210c56256c4ac81d711d500f62b585630aa205dc0bf801902be001c0da893d046623cc12c801d030a15c41a48519160a082c11d826304a60454094875d05b60b4c16e803d12d225144ab895912ca1054263885e807b06d400e831907a20f541e987af02a62fcc001894f12f6260447685bf01c60a6401e802700da167a00cc259003a0f440bb817f07a609440af8019049e145c3a483490392050410582db003a0d242b5817f04c605dc0af83d107aa0b4c03f89690c5a263c09887ae80ff15ac0bf826302ee057c03f890f128a255c4ac8965036a131c14c84330832150442e407f87a20f542a287af00fe0a6c0988919129e26344bd81b5098e106422d8433167504c61b688a080ff0f544c088ff06da054c3e240198ae2061411d856b02fe) (q (ReplayFast.packedGroup 6 0x6ec166876f069e0794028826b0e6107964d089b71366075c4de41d384c20aa40d48307150629e43358a6a813b0d2404e823b0912058c0dd825303ea06a418880171531027624481d30d6202745d3856904c20b5401e81e483a708ec244834902c606ec0df82bf00c609840e942bf84a606040e681e303a506062bd818084e3023443a423b89122da43328bb103e60d245b4825f03a700f448981cf8f861ccc44c8893057e21d20cac0b71761060611281810475046e53d8a1f14de277c54e811b150d00f601e832106960954138803c808f074c0e7843d008e0ba20bcc25f02f2065209ac847112a201c44b8851091e112c2748581095e04d21b3c5fd091e123442640c98fae1ee439380c90fa1042e085823a86bf1f7c1d2432d90a2225443a88070ede0d7c399432b86ce0da417c836d06560cb457e436786ce0be45838b15065e2bd21b6cb0f066a2bca190c32110f9039e02880e686d30da4195832d15910da656f833515810d9e56d8ae5065e2b0a1b2c44b06810d7e07e810084f32044042880083fb090401841b584da09e4432419790c6224c0cb8874832b07f412f817b0329043e0da810e869b1e6c138882086672a0c540854114f90b8e1bd81c517b109d61a4876e842b0b8c10a4221844209d43b682690ed50c8e27083f309b50c7e191831e85f30c941af833308960be443082711111078e0fe81e304bd0a3e204828e862b21ec2258878860f0c1c18a888304e2216a07dc88b112e201c44a8875091a03ea19fc89d11420eb444d427790ea226413b87c286670c941af844b094d0c1e18a827704d2219a14fc1530fb5005e14f87b10896005a17ec1fb107e20ac13b879c85f3129c3df40318062035403242e5836a0be2135c73d04d61cb2167c02b17450b3650b8a791506075c53542b58fda20e422588368563010c3a741ff8f0a07fc16642a985fa00ac01489ca8527107c00e41ff8f0a0efc19b8b148237053c14040d9912a1dbc423819910e9030e3dc87470fae06643d1407f88060ff42284031823607040188319056a0c4a018c03100fe145c08d81c10186082c12480d883ab278c5118aa714e62a2c0a785430501036627f80d906c6075415a83830aaa058c00d87cf0f6e1f240c483dc80ff030c08d81c1041600c427f833303fe1fdc00881a9067e01fc14984190a860aa433b84e0852727945468a2506ca29d20ffc0c3006213fc08d820b03fe0fd4061803109fe046c10580630b1a092406c806505ea058c00d87cf0f6e1f240c4827a81b327945408a25029e2a944f28aa9144a29d409e841501b107fe0d481d5867e0c9c03f82b106d1046e58288cb17ca01940188249048613fc061802f069a2e4c05b833f03aa046c0d483491061075610882d907de06442b48687059e098a08dc3631052021417a883481b319dc2ac40638ace157428c4053907a210c41f403180ca031c199811101860364105802f069a01140208063006a0bd418c8031164e157c029879f023500c603280c706660444129803103aa046e4ef8a9b15322a7450f841302362a5a031c0c301b2019410e82f5069a0114032802f0ec60704199811105ca094c14181af164e157c2b0805308860d9c1c8839300c61e240ff811d860e04ca06ccb0500ca030c06c82f5069a00bc032804f05ca094c075829305b215dc2af821100a60472172c34d008a0b940ea836686d30aa433b84e10ab2150c53a42a98c3a0aa44ee8a19029e04f203fc9e7144e29dc03f8a8e86cf29ec4ef8a8714de2a7450f8365829e075a1b0ca83142e0cec53c435394f6277c0a78a1e8187232406182db06a60d760b1831306b7006c3e1435384920d241b1838302c613fc19f848900360d4643b80850f6d0d3e3fc880104d6204a1a5c27710b10cfe53c8a83142e19cc53543158f5a1f6c13587b8851f0ffc245410f862a20a2061c33302220a3c0328b270abe0ccc2c9823301862d7401780eb047a0dbc0d7828305b6014c087806382c6018a087c2d5021d0bf64ee802714310b961a6839109f61e0a166cafd06722bd203bc55f00ed00c65f2825305ca00c416682f505f9010e2a5804306de02e4114428f9192094c23f8487051e1e0c1a6433385ee0192087ca9114a62a1c52f8a99153a287c5378a7b0536117c32b8431021d06660cc833e852b0ccc14a41d78056075a140c33b119d0306297826080cf085c033401181820042119c219046505b6144816c810f009404341b3850206ca1a0c58109590cfe24785fc831711840c5410f84ae043a0c2ca7b153629bc54e81f114bd043621b843907260e44086836106120652004c4c70011018e5f288cb00c60e440c287890f420512029c063008a014a192c3250fd209dc13487fc864b1e643c78790864700f413b832184d2219218fc7ff108a071c427431d9092071c429404d821a0d5402642c781b20344098411d8ec2206c08e883483a3074416381ce85f320ec41a87ef05f10c6e295858e862b20ec13b879a85ff04ec0ac42fd872213ec3cf42f990520f7441a41f583ea044a178cac514662ba40788ab281a7216c13687b8805b00b43fa80d3003d079653e83a7015702ac0f287cf075e229a091c17d02450b9e1718132853f0a7c44042e58062231a171c4f708850b6600580131796070a168c0e906890b3e0da813704cd0b36085810304a5) (ReplayFast.packedGroup 6 0x6ac08a82f7169a11bc12783ff053a2cfc132806a80d30bdc42b80b501a206ac17b804901aa047c098821d00fa0564074824f0496005c0168115167e0994034409b9126094404d40b5814200ea04dc27b10e900ee0d58457002f093c00b82f701760bdc1258111002e00b405082f5071600d404d8555048e049c1b18115018e01a41aa803b06a2278c0a78a2281370bd4125836305ee091c042408d8f261f3422587ca80a709c44494017824e093c125808d06c600b417b8111160a19fc123801705ee0bd415a855503fe014a00bc02d05ee0bd42aa831303f6005c53f408d85ea06ac06d80b9016a1ac404687e30c2e0802046c6b1005a092c123825f160a0d8c18981970119024610882b50189023619481808103211c431889502d2226203ac7c9011a1eda016c1210182027c01640438d6207ca016c2410246026c066805d00b206ac08f807500f200b4050804307dd01d604081230136017409380cd00b206ac08a82f7056201d4048804905a20a0c07640758136048c0938081068a05ac03a8283050a1f4a03ac11f019a017402c81ab00e905ae02e811f019a01640d5892f00eb05ac03a409b8246028404d4145833226ea094c8d505562bf420c8afa807326d4528803914f226d44718a7e816f14cc05b409b824605140d581290126026c0814145848e092c17b8857024600cc4618387070a0d8c040811505ee1554172808505e103ee07d85a480d3288c54589e3154a2a4c0348a7e824b04940da87cf04de1eaa092c34d1075048e0608121824e02041a440ed8aca15b402bc9310a9e015c142831f0359028e05188c2818306ac22b82f710ae091c1258387070a0d8c040811500d6021604282c880772b9c56289bf00762b32040c0c100b6020402c81a08183020404f88a501021ac409240858362021418a40818182020419e81270242028435882b301da0652060c24b160902de06081328013106422d80e3001102060d580810cca0b7406d408180ba047c17b8343049e091c42b8081060a0c2417a8b05016e200c055816c81030174582880306860bd402e805b00b20bdc0a2816d0156048c185830d0bfe02020b6c28512ba0be44c84145868606ac0a280b780ba2c14050805b035602dc0ac813100fa189a0a2c0d101d1010e02e836f1702010c0b68403051901d60668093053201d4074814480eb033403a802c827f04fc17f41b1910e22a20d7ca7d15462a84538813914c1031655281d514fd022604480c5062d06b64b3894301e223da0ccc9b1136a26f409c89b281a7034c1944193824e00c2029c053105504060808aa2830320ac046883c82ff0b6c0b8c485009105960a084430325039e073822082af27ec1178ae482ab0d8c4464139841e07c209ac2470061041e11f81fc80df0cec037402d850a00b2026c00b009904160ab846681a7034c1b3877482032a2451081d714e103fe115807b02f62df207dc4650f662eca07acb8d08ca1eca06cc5911731011e58f8557008d02ee16d80498092028c0f788570061028e02480a30062091c05d40bf8352074a05dc0f30092028c0188127091203fa054c3e90b39028e0f4804880d72a2c5118aa701e229ca031c06b027101461c887a106bd00760f3801c80930124051806300a2012412d809c80a312240318049083e11b45ae805101ea007405481a9069209dc0bf40a984320552031c063009209243c340638092018c051c517013b07ac088406380c6093c024805108da027405184b5121606a41a480d88147122407981a90692073a04ec04900a20a4a031c05102220122028c1eb0093018c5ae8063048e1224031805102ca05ec0508455164e157416a83a7015602e40548577035e14c42368283048a08f402480bb013a006c18e87450f92028c3e540bb8eae202c3f9880f0f26202413f80fd10d5014616f8063048e018c12480f300a1028e225878106ee0d02028c46d00c6122405182450176202c45487731156014422589b88177018c11e848908da028c122801b0e8a1e4c3e687b50f49028e39287370e761cd439087390a7a0ddc12283650e51027652c8a5b14aa282c4eb81d680c7027417a82df013a018c43f848908da02ec05f82190146090407d8b69020103ee1b18385062604d205fc0bb013a018c43f81ad051208645a280bf0252199408281070452089205fc3850626183205dc24b00c7086c04e82f50376018c23680f302e1018e23f84870376018c244809d046606fc0aa8225044e060405d80bf04a60c3c07d836306260cb20bfc7c310ea211c1b5889480c7027417a821b02c6018c0f0846d02e3066400d87450e4a01440f241018352074c12f803c81ff086c0d481d3069209da07dc59502e1029e2a287ce80c7078404e806306c6086c05380fb07060dfc189888f100e21d444a876f0e6603fc08040fb84360784244823304a607340df81e302c600f411d40a7836222e2031c1e1091202742368233043606fc5a2806304a607340f1834902c60cac18380fa80c716541218063014e05fa132c897100e112c44a41998eae1ffc40681990fe1027610c82df0139098619b8335146d08ee00d82cc813b02741b18163091207d600d835105990276244809d0d620d2411c825f03520c1c0e9c2a9150629fc53d8a790d2629aa04ec3490476122404e84ff00c6074c0a382650352))) (q (ReplayFast.packedGroup 6 0x2762a28335004901fe03f800f11e2018a03fc67f003a003c17b80bb00fa0bdc50b8a23141a272c10682b480730b6c047400d801a02ea00ec08f003a12e404e401d811e12e40f5824905b6012433f84b9084612d400e807f0916058c07f8039142d023e512801f803e289c50b8543013e023c05182a70625028e20c84df173e1322047c08f1395007e50c82d3003d027e51384c71429007e236808f05c2289c50b8543003e28542638a1b08b6289c20c80350632179426f409b965217b404f405f84ae017a047c01f144e285c2a1808f08da155410b883a811f0b5c5138a17011e0c6401a809a813f131c0db409b8a86106404d809f00be095c51483351455027e51c83351485026e5088335141d023e0478a26810b07a4018403b8a0a00ea022c0450099007e00f8a16804b137c5cf84aa803f082c00f8b05144e084c50a89cb1432131c1048b4d1446021401281931341009601281a71441007e109809b041607840de81e911e2272c00f807900ce04140af83ef045604dc059409b942e083c506409388320cd42a084de80d3005c17b880d05ea01a2048c20d0f3501a64028757101e01a4405408f941a285c09c8a148113006c3e74085943e109c50c8411065e2d942128a25143e14142138a19065e0c8c2a18a168103038c263877680af04ec12f401180ae004203ec17f00fa174c00b8063006101f60bf85d3003e001e00388c2803b108c00e405383220132021c33300a6010a03dc031064a039c0a2407780062e5c2ac406b883a137a034c19b117500362428b04800f003400384408023067c008406383d2007a030c02b083a17ea02ec41500b7131c071825880b3005c0184057802e07bc0184051883217bc2f885ed0cb60fe43388471088e1362026c031002e0182025c103005b081c10280cb0345001e144802d0cfe012c17b80068097003c10c802d1186003427584250b4a2df4464867f0d6100b610c8425008e00b42d2404785ee003a016c1e1084a09f407f400f85be003c0bf828502ea05f414181610fa624ba007c2df000f001c25c841f001e05fc16d81eb02c609f40c58111034a092428b8177069206a4294809a801f001c25c841f003a05fc16d81eb031604440d282490a2e0bac0b1812d0692015a005c247048a0192003c17f000e002c12588c880170e6c003c2df000e016400582ed0096120c16d82d5001e0d8c016816303e900b61238249054201440b1801b01560402007c2f30017001c02c800b03c20b6c16a82fb06c6011c11e8243010a0c9a005c00703c201641f4800702fe0b6c21288c316ba058c13e800b0462006c0a082a30a561f4c166400780b2013425d84b7000e092c12682db05e617cc1c8802d038a0852003c05d009a12dc25d805902fe0d8c16d8425000e058c241847b05da003c02d831300d609e202dc8c3001610941b1837d038a0aec099844300b60b2401c81da801f230c007842500d214440318313118201ae17e81da80c70b8c11182bb02c9001e25b84bb048e09241c983910542001c1a381c906aa0b9a02ec2f3009b01640bf8363009a092c122805d05f60b5416d802d0aae058c00d803900e901760268245049a08fc125805902fe11b41f583e9084a058c13e82db05d6017407f855101b21494189801b01860de4044834680bb0fa421282eb04fa11b4466828f04660a8c05b822709fa0d5c1bc8667010201aa026c05906c6013408a824f048e0b6c031808506260172031c115070a0c4c132805d954e288c4f18a9f151609cc084404d80b205fc02e82fb05aa0b6c5e8804d00c601a4288851505160c4c23681630036030c21288c30546003c29482e280d3094c0898390809b2f44124804d07260e441a3835906aa01a41748425060501a60bd8173017a05745c7801b059a0234160405d82fe0174031c42504f9017602c817f02c62d7400d805d048601340468a7f0582109407d80ff04650176129838305b60c4c3e1405b8ace08c4115807b02f6098a02cc2db06920d7202bc27d08da06340b78173045603ec189801b04be034c064404d8bc60ad44dc403b8a820c8c2dd8b248073043c07a87d2803f07ac00f402d849a09742f9401f805a0b7c126802d0066078401c82dd01ae033c1a4834701d2007a01cc02d037600d40ec81e10072155404f8245021d00e61b080c70071007e06780170126007c026878a805b00ec16d803b084a00b400b82f70092015c41380f905ea0d2414582a105460914054405785ee00ec024802d06920d1c03b82f7084a09f40f0801705ea11f402b8063088604741c8405786aa09341c8403b8472155400d803b048a06ec08740538a8a062455440439542150c551403b94fa2a040c487ce805b1ac41d48035002e093412281bb005a0bd42be8393008500b601682f50075010e087891300a500ee29c80170afa046a016c77b002f00b40be8455002d00b60168017011e00b402d8059002e06ac0ad402d805a010c00b402d813e005e17b8857005a00ec17b801700ba0354144828511922c14101824f0121005e00b8183007500b601682f710ad00b605a805d00b600ec2b68565050e0a24141802d022a0bdc01a80a300ad00ee016803505ee215c034803b01aa047c1638247002e04fc3e980be80770bdc42b803a80d71e6c41b882901de20ba01dc017049601a401d80cf005a) (q (ReplayFast.packedGroup 6 0xc00280110016001c0a78ac2800f0034000800f00060014008800b028e001c00481290aaa2b0c57a8af9156e2bdc4fe85430372131c16b8aed0536116c02f805114ce194c10b807900ce09541368269105a03ac100401180462712005c007001e000c0028af7001a001c004800f00060014547812915862adc2a1831300b500160018aa3052e000c0038009001e04a4006833b1662185430f861b0bda171c331800501060b5c53881b901c6131c148862f0ca6004c2ac82a500d6257c5708ad315c613a4281818f08b61e34005864c800b003400180070009002e2e6842b0a19001659886190cb6186c331861f0b8e18542f6833b000a004c53e4005957a2ac44f582130031000e0038009001e04a4000800d0aaa0044002800b02c60b841618015066e0abc486861f0c36038c07280e10b8e198c31d8a770006005c2a0809307860c8c1e284c307422f243c04017814e2ad200ac00b0aaa04a400a8339002e2b1c55c854500b5005e2a087ce802b155456485a315fd001600880070012003c094800d000a29dc071890d151d00160078011002a00cc0038555001204a4000800d0672151400b801b00560abc1e180610c2a187c30d83950b4218842e386630c76052407b800309be0c8c1e2800501ba037c1fb84c309820ddc1ec85830f0204ac5f186430c7e17dc33e86290c6608d428583a105720b2c3e7833f10aa07dc04a8113058a212a00dc00d000e0004004800f0252004400a83390a8a29b400bc28100b6008c4db4015800e0024094800d002e005456381d71569005e53b8ac901c609841674011800e003c000800d0296054c0a8814d00220b5c5418007001204a4000800d067200544e08ac715ce2b5c4b08ab512c6008c14b82ad01e201bc0dc80e3098e21cc30a8117015e009428185010bbe17b42eb853b036618bc2fb81cb046d0056535800d098e1a1433b861d166229e2008c15102a6002c4f689fb13f201544f4400f85ba0052005c027002100260f580090ef200240f58423002a2d3405080a5169e00cc0008007001a044442b84510a2e006c00785550015003e18c80350351002e03d82dd001500260f58423002a2d3404b8b4f0066000400680090a2e114c5c584370036042c179801704a6059c16e8115014a00f400740178a2e091c5e18173021900260068017063200d40044017801a001c00081eb084600545a78b4d002e029416e8555069209dc00540178416092412382f3002e0b741a4857d0309005e16e8008802b058c003855500860222008c02300562672005c00f136a046453d400183d204d400081e9006204540c9800b0382001c00680f3069200240088b4f06b500462aa8043035e0a7c007400991220a540aa83371615000616e800b03d200c40178045002204540c9820b000e003401a83190002002456d8adf13e62abc56e8541004e10640404009806a0c6400b8071022a0b4c004815715b1002600a801d004e0024001813d0b8219dc2d8808b00da2ab42fa8ad4803b27c44fc89f513ee106401d4009804e05445698ae31562295c0368008802b2b3c55589ef1596005420c815100ed000600380350aaa0c640f48031001603cc01780450022093c08a81930416003400e801f0042000c2df85c10b4216c400080290b462822014c00d006a0c6408a80070aaa002c079820b045e1f3c2a382d316050006010804d006e013c5038b01162a000421787b70f9a0adc2c280ac8043054c0a78a06803f007c0a9814f140628142828543115d007e00185c10b8a196c33b80190f9e151458985f5157900761a980030b82171432d8677003a00645008b09161a2aec013854500b900662a18419003100765858b11161e151c04684a907e10056566850515a1004e20e80e3098e191a007ca8314d603c453c400b83d200bc5828007001e01640058085048e047c026803f0162068c0a3855504ce0b32005c1e9005e070c1fe8b05020e2e4c003800a801f001c0f4802f020e2e4c58281c307fa003c005c107009e01343f686c31036004c00a804100b2002c032872b10520454127819d1072161410f860b0c1e18242f086050cea07740ef8431038e0ad42258817093601cc01682070f36050c18d88331076043c1da812f0a3607e411682bc801f00bc0f4804d002a004c0e183fd160a07b400380310422091c093804b05b202fc087830100a5001e007807d02fe001c006801d0cfe232411c899b136226d40a78090803b003c0f482df0039001e007881d000d006e02b8178800f011c00682df05b605c400f8007084a027c007804f08da0bbc00d8249047a03ac2c9877903a201a409281da80370bd40b880170fa6008400d807480430d8c08c833104e9007e027800f003b061c031400d944e007400f824d049e00c4047867f000e003451989d5145a26ac5098021013a0834522845f013616bc2dc8a4a801b007c126808f000e19fc2128249049e00c412184ff144e00344d289a31332267c263820d04ae00e44d38029001e0bdc024809f1032207c3af882501fa1a5404c400d803e0934047867f144e021c4e684c7001a273c51389d100fe274a043c09d143601b400f824d011e001c5138087001b00345824087882a003c0638a17143228341068086813b0b5404740078432001a03fc4150139007e00f807f1449027e5c688cd016d) (ReplayFast.packedGroup 0 0x800d001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15338 : (runProg 6 (evenMask 217) (s15338,get4 s15338 0) p15338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h88 h90 h92 h94 h100 h102 h104 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u82 Z1316 82) 90) 92)
  have u74 := (R u92 (R u90 (R u82 Z1328 82) 90) 92)
  have u122 := (R u92 (R u90 (R u82 Z1329 82) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s15338 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5261,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1070 u81 81),Z7029,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u113 Z2528 113),Z3595⟩,⟨⟨Z244,Z5736,Z244,Z244⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2791 102),Z3863⟩,⟨⟨(R u15 Z531 15),(R Z6148 u74 74),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2105,(R (R Z7793 u110 110) u122 122),Z2105,Z2105⟩,Z3073,Z4648⟩,⟨⟨(R u79 Z751 79),Z6612,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2275,(R u63 Z3269 63),Z5050⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5353 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u113 Z2570 113),Z3642⟩,⟨⟨(R u102 Z289 102),(R (R Z5778 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7562 u24 24) u88 88) u110 110),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2849 127),Z3962⟩,⟨⟨(R u92 Z601 92),(R Z6292 u122 122),(R u92 Z601 92),(R u92 Z601 92)⟩,Z2142,(R u63 Z3139 63),(R (R Z4741 u36 36) u100 100)⟩,⟨⟨(R u15 Z768 15),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2321,Z3318,Z5086⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5412,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z7134 u74 74),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,(R u113 Z2636 113),Z3759⟩,⟨⟨(R u79 Z344 79),Z5860,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1817,(R Z7692 u94 94),Z1817,Z1817⟩,(R u49 Z2914 49),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u79 Z659 79),(R u79 Z659 79)⟩,(R (R Z2184 u74 74) u110 110),Z3194,Z4909⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z6837 u94 94),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R Z2370 u38 38),Z3415,Z5147⟩⟩,⟨⟨⟨(R Z190 u100 100),Z5661,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R (R Z7407 u24 24) u88 88) u110 110),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u113 Z2727 113),Z3817⟩,⟨⟨(R u1 Z411 1),(R Z6028 u122 122),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z7727 u94 94) u110 110),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R Z2991 u26 26),Z4500⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z6525 u94 94),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,Z2241,(R u127 Z3250 127),(R (R Z4942 u36 36) u100 100)⟩,⟨⟨(R u92 (R u82 Z998 82) 92),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u92 (R u82 Z998 82) 92),(R u92 (R u82 Z998 82) 92)⟩,(R Z2476 u40 40),Z3510,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5272 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u81 81),(R Z7036 u122 122),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u113 Z2534 113),Z3615⟩,⟨⟨(R Z271 u38 38),Z5752,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u102 Z2799 102),Z3874⟩,⟨⟨(R u79 Z545 79),(R (R Z6238 u24 24) u88 88),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2113,(R Z7844 u110 110),Z2113,Z2113⟩,(R Z3094 u28 28),Z4664⟩,⟨⟨(R u79 Z755 79),Z6668,(R u79 Z755 79),(R u79 Z755 79)⟩,Z2287,(R u63 Z3273 63),Z5054⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5363 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1179 u88 88),(R (R Z7097 u74 74) u89 89),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2594,Z3680⟩,⟨⟨Z300,(R (R Z5783 u36 36) u100 100),Z300,Z300⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z7566 u24 24) u88 88) u122 122),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2859,Z4032⟩,⟨⟨(R Z613 u74 74),(R Z6348 u122 122),(R Z613 u74 74),(R Z613 u74 74)⟩,Z2146,(R u127 Z3153 127),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u79 Z788 79),(R Z6742 u74 74),(R u79 Z788 79),(R u79 Z788 79)⟩,Z2347,Z3326,Z5126⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5471 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z7159 u74 74) u110 110),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,Z2658,Z3763⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z5869,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1893 u38 38),(R (R Z7696 u94 94) u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2929 49),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨Z677,(R Z6416 u89 89),Z677,Z677⟩,(R (R (R Z2188 u74 74) u110 110) u122 122),Z3200,Z4916⟩,⟨⟨Z937,(R Z6873 u122 122),Z937,Z937⟩,(R u63 (R u15 Z2411 15) 63),Z3434,(R (R Z5153 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z5701,Z194,Z194⟩,⟨Z1503,(R (R Z7485 u110 110) u122 122),Z1503,Z1503⟩,(R u113 Z2744 113),Z3829⟩,⟨⟨(R u65 Z447 65),(R Z6052 u89 89),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2029,(R (R Z7731 u94 94) u122 122),Z2029,Z2029⟩,(R u63 Z3025 63),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R Z6532 u94 94) u122 122),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2246,(R u127 Z3254 127),Z4999⟩,⟨⟨(R u92 (R u82 Z1010 82) 92),(R (R Z6960 u89 89) u94 94),(R u92 (R u82 Z1010 82) 92),(R u92 (R u82 Z1010 82) 92)⟩,(R u104 Z2497 104),Z3539,Z5191⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5294,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1086,(R (R Z7078 u74 74) u110 110),Z1086,Z1086⟩,Z2541,Z3619⟩,⟨⟨Z276,(R (R Z5769 u36 36) u100 100),Z276,Z276⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z7541 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u63 Z2820 63),Z3881⟩,⟨⟨(R u79 Z556 79),Z6256,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2130,(R Z7848 u122 122),Z2130,Z2130⟩,(R u92 Z3107 92),Z4688⟩,⟨⟨(R u15 Z760 15),(R Z6690 u110 110),(R u15 Z760 15),(R u15 Z760 15)⟩,(R Z2293 u100 100),(R u127 Z3293 127),Z5062⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5375 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1260 u26 26),(R (R Z7123 u74 74) u94 94),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2598 49),Z3718⟩,⟨⟨(R u15 Z318 15),Z5843,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z7584 u89 89) u94 94) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R (R Z2883 u24 24) u40 40),Z4100⟩,⟨⟨(R u15 Z634 15),(R (R Z6362 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,Z2151,(R u127 Z3164 127),Z4852⟩,⟨⟨(R u79 Z793 79),(R (R Z6779 u24 24) u88 88),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2354,Z3375,Z5135⟩⟩,⟨⟨⟨Z158,(R (R Z5610 u36 36) u100 100),Z158,Z158⟩,⟨(R u92 Z1439 92),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u92 Z1439 92),(R u92 Z1439 92)⟩,(R Z2696 u100 100),Z3771⟩,⟨⟨(R u104 Z386 104),Z5956,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1923,(R (R Z7704 u94 94) u122 122),Z1923,Z1923⟩,(R (R Z2961 u89 89) u122 122),Z4352⟩,⟨⟨Z689,(R Z6444 u89 89),Z689,Z689⟩,Z2204,(R (R (R Z3226 u94 94) u110 110) u122 122),Z4920⟩,⟨⟨(R Z965 u81 81),(R Z6891 u74 74),(R Z965 u81 81),(R Z965 u81 81)⟩,(R u127 (R u79 Z2437 79) 127),Z3455,Z5165⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5706,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1510,(R (R (R (R Z7497 u24 24) u88 88) u89 89) u110 110),Z1510,Z1510⟩,(R Z2774 u38 38),Z3842⟩,⟨⟨Z481,(R (R (R Z6114 u24 24) u74 74) u88 88),Z481,Z481⟩,⟨(R u104 Z2066 104),(R Z7759 u110 110),(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u127 Z3049 127),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u79 Z743 79),Z6552,(R u79 Z743 79),(R u79 Z743 79)⟩,Z2254,(R u127 Z3258 127),(R (R Z5015 u36 36) u100 100)⟩,⟨⟨Z1023,(R Z6984 u94 94),Z1023,Z1023⟩,(R u49 Z2510 49),Z3559,(R (R Z5212 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5340,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1109 82),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u49 Z2546 49),Z3635⟩,⟨⟨Z285,(R (R Z5773 u36 36) u100 100),Z285,Z285⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7558 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2840 127),Z3886⟩,⟨⟨Z580,Z6276,Z580,Z580⟩,Z2136,(R Z3118 u122 122),Z4716⟩,⟨⟨(R u15 Z764 15),(R Z6713 u74 74),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2303,(R u127 Z3299 127),Z5072⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5380 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1376 92),(R Z7129 u74 74),(R u92 Z1376 92),(R u92 Z1376 92)⟩,(R u113 Z2623 113),Z3745⟩,⟨⟨(R u79 Z334 79),Z5849,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1789 u36 36),(R Z7595 u89 89),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u104 Z2897 104),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u79 Z648 79),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2155,Z3177,(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6803 u24 24) u88 88),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2361,Z3395,Z5141⟩⟩,⟨⟨⟨Z172,(R (R Z5653 u36 36) u100 100),Z172,Z172⟩,⟨Z1470,(R Z7358 u110 110),Z1470,Z1470⟩,Z2700,Z3810⟩,⟨⟨(R u104 Z397 104),(R Z5988 u94 94),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u102 Z1957 102),(R (R Z7711 u94 94) u122 122),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2987 u26 26),Z4444⟩,⟨⟨Z695,(R Z6504 u94 94),Z695,Z695⟩,Z2219,(R u63 Z3241 63),Z4934⟩,⟨⟨Z970,(R (R Z6932 u24 24) u88 88),Z970,Z970⟩,Z2454,Z3463,Z5176⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5714 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1520,(R (R (R Z7512 u24 24) u88 88) u94 94),Z1520,Z1520⟩,(R Z2779 u38 38),Z3854⟩,⟨⟨(R Z485 u26 26),(R (R Z6128 u74 74) u94 94),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u104 Z2076 104),(R (R Z7765 u110 110) u122 122),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u127 Z3062 127),Z4628⟩,⟨⟨(R u79 Z747 79),Z6580,(R u79 Z747 79),(R u79 Z747 79)⟩,Z2269,(R u63 Z3265 63),Z5043⟩,⟨⟨Z1048,(R Z6990 u94 94),Z1048,Z1048⟩,(R u49 Z2524 49),Z3578,Z5251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5267,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1071 u81 81),(R Z7031 u110 110),(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u113 Z2530 113),Z3596⟩,⟨⟨Z247,Z5737,Z247,Z247⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R (R Z7521 u24 24) u88 88) u94 94) u122 122),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2793 102),Z3866⟩,⟨⟨(R u79 Z539 79),(R Z6152 u74 74),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z2108,(R Z7817 u122 122),Z2108,Z2108⟩,Z3082,Z4652⟩,⟨⟨(R u79 Z752 79),Z6624,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2280,(R u63 Z3270 63),Z5051⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1168,(R (R (R Z7092 u24 24) u74 74) u88 88),Z1168,Z1168⟩,(R u113 (R u82 Z2571 82) 113),Z3661⟩,⟨⟨(R u102 Z291 102),(R (R Z5779 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z7563 u24 24) u88 88) u110 110) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2850 127),Z3976⟩,⟨⟨(R u92 Z608 92),(R (R Z6294 u24 24) u88 88),(R u92 Z608 92),(R u92 Z608 92)⟩,Z2143,(R u63 Z3140 63),Z4756⟩,⟨⟨(R u79 Z785 79),(R (R Z6735 u74 74) u89 89),(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2342 u110 110),Z3320,Z5095⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5415,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z7148 u74 74) u110 110),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,Z2645,Z3760⟩,⟨⟨(R u79 Z346 79),Z5863,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1871,(R (R Z7693 u94 94) u110 110),Z1871,Z1871⟩,(R u49 Z2917 49),(R (R Z4273 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),(R (R Z6406 u89 89) u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z2185 u74 74) u110 110) u122 122),Z3195,Z4910⟩,⟨⟨(R u82 (R Z913 u81 81) 82),Z6842,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R Z2373 u38 38),Z3417,(R (R Z5150 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z5665 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z7408 u24 24) u88 88),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u113 Z2731 113),Z3823⟩,⟨⟨(R u1 Z414 1),Z6040,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1989,(R (R Z7728 u94 94) u110 110),Z1989,Z1989⟩,Z3018,Z4504⟩,⟨⟨(R (R (R Z722 u74 74) u94 94) u110 110),(R Z6527 u94 94),(R (R (R Z722 u74 74) u94 94) u110 110),(R (R (R Z722 u74 74) u94 94) u110 110)⟩,Z2242,(R u127 Z3251 127),Z4949⟩,⟨⟨(R u82 Z999 82),(R (R Z6956 u24 24) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,Z2477,Z3517,Z5187⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5273 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R (R Z7064 u74 74) u110 110),Z1076,Z1076⟩,(R u113 Z2535 113),Z3616⟩,⟨⟨(R Z272 u38 38),(R (R Z5761 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z7528 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,Z2801,Z3875⟩,⟨⟨(R u79 Z550 79),(R (R Z6240 u24 24) u88 88),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2115,(R (R Z7845 u110 110) u122 122),Z2115,Z2115⟩,(R Z3096 u28 28),Z4668⟩,⟨⟨(R u79 Z757 79),(R Z6672 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z2289 u100 100),(R u63 Z3274 63),Z5055⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5366,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1180 u88 88),(R (R (R Z7103 u74 74) u89 89) u110 110),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u49 Z2595 49),Z3697⟩,⟨⟨(R u15 Z308 15),(R (R Z5784 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z7579 u89 89) u94 94),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2870,(R (R Z4084 u36 36) u100 100)⟩,⟨⟨Z618,(R (R (R Z6350 u24 24) u88 88) u89 89),Z618,Z618⟩,Z2147,(R u127 Z3154 127),(R (R Z4789 u36 36) u100 100)⟩,⟨⟨(R u79 Z789 79),(R Z6745 u74 74),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2349,Z3352,(R (R Z5128 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5472 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R (R Z7167 u74 74) u110 110),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,Z2665,Z3764⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5870,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1894 u38 38),(R (R Z7701 u94 94) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2932 49),Z4340⟩,⟨⟨Z678,(R Z6420 u89 89),Z678,Z678⟩,Z2197,Z3201,Z4917⟩,⟨⟨Z940,(R (R (R Z6887 u24 24) u74 74) u88 88),Z940,Z940⟩,(R u63 (R u15 Z2417 15) 63),Z3437,(R (R Z5154 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5702,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1504,(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),Z1504,Z1504⟩,(R u113 Z2745 113),Z3830⟩,⟨⟨(R u65 Z450 65),(R Z6060 u94 94),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z7732 u94 94) u122 122),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u63 Z3036 63),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u15 Z737 15),Z6536,(R u15 Z737 15),(R u15 Z737 15)⟩,Z2248,(R u127 Z3255 127),Z5001⟩,⟨⟨(R u92 (R u82 Z1011 82) 92),(R (R Z6967 u89 89) u110 110),(R u92 (R u82 Z1011 82) 92),(R u92 (R u82 Z1011 82) 92)⟩,(R u104 Z2498 104),Z3543,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5297,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z7079 u74 74),Z1096,Z1096⟩,(R u49 Z2542 49),Z3620⟩,⟨⟨(R u102 Z277 102),(R (R Z5770 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z7554 u24 24) u88 88),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,(R u63 Z2823 63),Z3882⟩,⟨⟨(R u79 Z557 79),Z6260,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2131,(R Z7849 u110 110),Z2131,Z2131⟩,(R u92 Z3115 92),Z4696⟩,⟨⟨(R u15 Z761 15),(R (R Z6700 u110 110) u122 122),(R u15 Z761 15),(R u15 Z761 15)⟩,(R Z2294 u100 100),(R u127 Z3294 127),(R (R Z5063 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5377 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1341,(R (R Z7125 u74 74) u94 94),Z1341,Z1341⟩,(R u49 Z2610 49),Z3733⟩,⟨⟨(R u15 Z320 15),Z5846,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u102 Z1756 102),(R (R Z7585 u89 89) u94 94),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2884 u24 24) u40 40),Z4104⟩,⟨⟨(R u79 Z645 79),(R (R Z6364 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2152,(R u127 Z3165 127),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),(R (R (R Z6793 u24 24) u88 88) u89 89),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2355,Z3376,Z5136⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5615 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u92 Z1445 92),(R (R Z7315 u24 24) u88 88),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R Z2697 u100 100),Z3773⟩,⟨⟨Z390,Z5968,Z390,Z390⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z7708 u94 94) u110 110),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z2966,Z4360⟩,⟨⟨Z690,(R (R Z6448 u89 89) u122 122),Z690,Z690⟩,Z2212,(R (R Z3227 u94 94) u110 110),Z4921⟩,⟨⟨(R Z966 u81 81),(R (R Z6897 u74 74) u110 110),(R Z966 u81 81),(R Z966 u81 81)⟩,(R u127 (R u79 Z2443 79) 127),Z3456,Z5173⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5707,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1514,(R (R (R Z7498 u24 24) u88 88) u89 89),Z1514,Z1514⟩,(R Z2776 u38 38),Z3845⟩,⟨⟨(R Z482 u26 26),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z7760,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R u127 Z3050 127),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u79 Z744 79),Z6558,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2255,(R u127 Z3260 127),(R (R Z5017 u36 36) u100 100)⟩,⟨⟨Z1025,(R Z6987 u94 94),Z1025,Z1025⟩,(R u49 Z2511 49),Z3561,(R (R Z5237 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5342 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1121 82),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u49 Z2547 49),Z3637⟩,⟨⟨(R u102 Z286 102),(R (R Z5774 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7559 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2841 127),Z3946⟩,⟨⟨(R Z588 u28 28),(R Z6280 u110 110),(R Z588 u28 28),(R Z588 u28 28)⟩,Z2137,(R u63 Z3127 63),Z4720⟩,⟨⟨(R u15 Z765 15),(R (R Z6717 u24 24) u88 88),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2304,(R u127 Z3300 127),(R (R Z5078 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5381 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1393 u89 89),(R Z7131 u74 74),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u113 Z2624 113),Z3746⟩,⟨⟨(R u79 Z340 79),Z5851,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1812 u100 100),(R Z7625 u89 89),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u104 Z2899 104),Z4168⟩,⟨⟨(R u79 Z656 79),(R (R Z6390 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2156,Z3183,(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),(R (R Z6804 u24 24) u88 88),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,Z2364,Z3397,Z5144⟩⟩,⟨⟨⟨Z178,Z5656,Z178,Z178⟩,⟨Z1471,(R (R Z7394 u110 110) u122 122),Z1471,Z1471⟩,(R u49 Z2706 49),Z3813⟩,⟨⟨(R Z400 u88 88),Z5992,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z7723 u94 94) u110 110),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R Z2988 u26 26),Z4452⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z6512 u94 94),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,Z2236,(R u63 Z3247 63),Z4936⟩,⟨⟨Z980,(R (R (R Z6948 u24 24) u88 88) u94 94),Z980,Z980⟩,Z2466,Z3465,Z5177⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5715 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7517 u24 24) u88 88) u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u102 Z2782 102),Z3858⟩,⟨⟨Z512,(R Z6132 u74 74),Z512,Z512⟩,⟨(R u104 (R Z2081 u100 100) 104),Z7766,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,(R u127 Z3063 127),Z4632⟩,⟨⟨(R u79 Z748 79),Z6584,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2271,(R u63 Z3266 63),Z5045⟩,⟨⟨Z1051,(R (R Z6991 u94 94) u122 122),Z1051,Z1051⟩,(R u113 Z2525 113),Z3589,Z5254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5269 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1072 u81 81),(R Z7032 u110 110),(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u113 Z2531 113),Z3613⟩,⟨⟨Z261,Z5749,Z261,Z261⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7525 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u102 Z2795 102),Z3868⟩,⟨⟨(R u79 Z543 79),(R Z6164 u74 74),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2110,(R (R Z7839 u110 110) u122 122),Z2110,Z2110⟩,Z3085,Z4656⟩,⟨⟨(R u79 Z753 79),(R Z6628 u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2281,(R u63 Z3271 63),Z5052⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1176 u88 88),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 (R u82 Z2574 82) 113),Z3666⟩,⟨⟨(R u102 Z293 102),(R (R Z5781 u36 36) u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7564 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2852 127),(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u92 Z610 92),Z6312,(R u92 Z610 92),(R u92 Z610 92)⟩,Z2144,(R u127 Z3151 127),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),(R (R Z6737 u74 74) u94 94),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2343 u110 110),Z3324,(R (R Z5117 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5454 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z7149 u74 74),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,Z2647,Z3761⟩,⟨⟨Z349,Z5865,Z349,Z349⟩,⟨Z1887,(R Z7694 u94 94),Z1887,Z1887⟩,(R u49 Z2920 49),(R (R Z4276 u36 36) u100 100)⟩,⟨⟨Z669,(R (R Z6408 u89 89) u94 94),Z669,Z669⟩,(R (R Z2186 u74 74) u122 122),Z3196,(R (R Z4911 u36 36) u100 100)⟩,⟨⟨Z917,(R Z6844 u110 110),Z917,Z917⟩,(R Z2374 u38 38),Z3418,(R (R Z5151 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z5671 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1497 u94 94),(R (R Z7409 u24 24) u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2733 113),Z3826⟩,⟨⟨(R u1 Z415 1),(R (R Z6046 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1990,(R (R (R Z7729 u94 94) u110 110) u122 122),Z1990,Z1990⟩,(R u63 Z3023 63),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R (R (R Z723 u74 74) u94 94) u110 110),(R Z6528 u94 94),(R (R (R Z723 u74 74) u94 94) u110 110),(R (R (R Z723 u74 74) u94 94) u110 110)⟩,Z2243,(R u127 Z3252 127),Z4950⟩,⟨⟨(R u92 Z1004 92),(R (R Z6957 u24 24) u88 88),(R u92 Z1004 92),(R u92 Z1004 92)⟩,(R Z2478 u40 40),Z3528,Z5189⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5274 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,(R (R (R Z7068 u24 24) u74 74) u88 88),Z1084,Z1084⟩,(R u113 Z2537 113),Z3617⟩,⟨⟨(R Z273 u38 38),(R (R Z5766 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1629 u28 28),(R (R Z7529 u24 24) u88 88),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u63 Z2814 63),Z3879⟩,⟨⟨(R u79 Z551 79),(R Z6244 u89 89),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2116,Z7846,Z2116,Z2116⟩,(R Z3097 u28 28),Z4676⟩,⟨⟨Z758,Z6684,Z758,Z758⟩,Z2291,(R u127 Z3291 127),Z5056⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5372,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R (R Z7104 u74 74) u89 89),Z1181,Z1181⟩,(R u49 Z2596 49),Z3703⟩,⟨⟨(R u15 Z309 15),(R (R Z5785 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7580 u89 89) u94 94),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2880 u40 40),Z4092⟩,⟨⟨(R u15 Z621 15),(R (R (R Z6352 u24 24) u88 88) u89 89),(R u15 Z621 15),(R u15 Z621 15)⟩,Z2148,(R u127 Z3162 127),Z4842⟩,⟨⟨(R u79 Z791 79),(R (R Z6747 u74 74) u122 122),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2351,Z3359,Z5131⟩⟩,⟨⟨⟨Z139,Z5481,Z139,Z139⟩,⟨(R u92 (R u90 Z1435 90) 92),(R (R (R Z7169 u74 74) u110 110) u122 122),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,(R Z2671 u36 36),Z3765⟩,⟨⟨Z380,Z5890,Z380,Z380⟩,⟨(R Z1896 u38 38),(R Z7702 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2952 113),Z4344⟩,⟨⟨Z684,(R Z6428 u89 89),Z684,Z684⟩,Z2198,(R (R Z3224 u110 110) u122 122),Z4918⟩,⟨⟨Z960,(R (R Z6888 u74 74) u89 89),Z960,Z960⟩,(R u63 (R u15 Z2420 15) 63),Z3451,(R (R Z5155 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5704,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1508,(R (R (R Z7491 u24 24) u88 88) u89 89),Z1508,Z1508⟩,Z2753,Z3831⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z6084,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z7744 u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u63 Z3037 63),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u15 Z741 15),Z6540,(R u15 Z741 15),(R u15 Z741 15)⟩,Z2249,(R u127 Z3256 127),Z5011⟩,⟨⟨(R u82 Z1012 82),(R Z6982 u94 94),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R Z2503 u110 110),Z3553,(R (R Z5198 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5303,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1100 u24 24),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u49 Z2543 49),Z3632⟩,⟨⟨(R u102 Z282 102),(R (R Z5771 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1659,(R (R (R Z7556 u24 24) u88 88) u122 122),Z1659,Z1659⟩,(R u63 Z2824 63),Z3883⟩,⟨⟨Z565,Z6264,Z565,Z565⟩,⟨Z2133,(R (R Z7850 u110 110) u122 122),Z2133,Z2133⟩,(R u92 Z3116 92),Z4708⟩,⟨⟨(R u15 Z762 15),(R Z6706 u122 122),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2295,(R u127 Z3296 127),Z5066⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5378 u36 36) u100 100),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1364 u28 28),(R (R Z7126 u74 74) u94 94),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u113 Z2621 113),Z3735⟩,⟨⟨(R u79 Z328 79),Z5847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1762 u100 100),(R (R Z7586 u89 89) u94 94),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2886,Z4108⟩,⟨⟨(R u79 Z646 79),(R (R Z6366 u24 24) u88 88),(R u79 Z646 79),(R u79 Z646 79)⟩,Z2153,(R u127 Z3166 127),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2358,Z3378,Z5137⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5616 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1447,(R (R Z7328 u89 89) u110 110),Z1447,Z1447⟩,(R Z2698 u100 100),Z3774⟩,⟨⟨(R u104 Z392 104),(R (R Z5974 u24 24) u88 88),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z7709 u94 94),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,Z2976,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z691,(R Z6496 u94 94),Z691,Z691⟩,Z2217,(R (R (R Z3228 u94 94) u110 110) u122 122),Z4925⟩,⟨⟨(R Z967 u81 81),(R Z6898 u74 74),(R Z967 u81 81),(R Z967 u81 81)⟩,(R u127 (R u79 Z2446 79) 127),Z3458,Z5174⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5710 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1515,(R (R (R Z7499 u24 24) u88 88) u89 89),Z1515,Z1515⟩,(R Z2777 u38 38),Z3847⟩,⟨⟨(R Z483 u26 26),(R (R Z6120 u74 74) u89 89),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z7763 u110 110),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,(R u127 Z3057 127),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u79 Z745 79),Z6564,(R u79 Z745 79),(R u79 Z745 79)⟩,Z2258,(R u127 Z3263 127),(R (R Z5019 u36 36) u100 100)⟩,⟨⟨Z1038,(R (R Z6988 u94 94) u110 110),Z1038,Z1038⟩,(R u49 Z2515 49),Z3574,Z5243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5349,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z7089 u24 24) u74 74) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u49 Z2549 49),Z3639⟩,⟨⟨Z287,(R (R Z5775 u36 36) u100 100),Z287,Z287⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7560 u24 24) u88 88) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2846 127),Z3950⟩,⟨⟨(R Z590 u28 28),Z6284,(R Z590 u28 28),(R Z590 u28 28)⟩,Z2138,(R u63 Z3128 63),Z4724⟩,⟨⟨(R u15 Z766 15),Z6721,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2318,Z3316,Z5081⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5399,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z7132 u74 74),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,(R u113 Z2633 113),Z3756⟩,⟨⟨(R u79 Z341 79),Z5852,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1813 u100 100),(R (R Z7628 u89 89) u110 110),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u104 Z2902 104),Z4172⟩,⟨⟨(R u79 Z657 79),(R (R Z6392 u24 24) u88 88),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2164,Z3184,Z4888⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,Z2367,Z3399,Z5145⟩⟩,⟨⟨⟨Z184,Z5659,Z184,Z184⟩,⟨Z1493,(R (R (R Z7400 u24 24) u88 88) u94 94),Z1493,Z1493⟩,(R u49 Z2707 49),Z3814⟩,⟨⟨Z406,Z5996,Z406,Z406⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z7725 u94 94),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R Z2989 u26 26),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z6518 u94 94) u110 110),(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,Z2237,(R u127 Z3248 127),Z4939⟩,⟨⟨(R (R (R Z991 u18 18) u24 24) u28 28),(R (R Z6949 u24 24) u88 88),(R (R (R Z991 u18 18) u24 24) u28 28),(R (R (R Z991 u18 18) u24 24) u28 28)⟩,Z2467,Z3467,Z5183⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5716 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u102 Z2787 102),Z3860⟩,⟨⟨(R u15 Z518 15),(R Z6136 u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z2084,(R Z7767 u122 122),Z2084,Z2084⟩,Z3068,Z4636⟩,⟨⟨(R u79 Z749 79),(R Z6588 u110 110),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2272,(R u63 Z3267 63),Z5047⟩,⟨⟨Z1057,(R Z6997 u110 110),Z1057,Z1057⟩,(R u113 Z2526 113),Z3591,Z5257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5270 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1074 u81 81),(R (R Z7033 u110 110) u122 122),(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u113 Z2532 113),Z3614⟩,⟨⟨(R Z270 u38 38),Z5751,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7526 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u102 Z2798 102),Z3873⟩,⟨⟨(R u79 Z544 79),(R (R Z6168 u74 74) u122 122),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2112,(R Z7843 u110 110),Z2112,Z2112⟩,(R Z3093 u28 28),Z4660⟩,⟨⟨(R u79 Z754 79),(R Z6660 u110 110),(R u79 Z754 79),(R u79 Z754 79)⟩,Z2284,(R u63 Z3272 63),Z5053⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5361,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 (R u82 Z2577 82) 113),Z3668⟩,⟨⟨Z294,(R (R Z5782 u36 36) u100 100),Z294,Z294⟩,⟨Z1712,(R (R (R Z7565 u24 24) u88 88) u122 122),Z1712,Z1712⟩,Z2855,Z4024⟩,⟨⟨(R u92 Z611 92),Z6344,(R u92 Z611 92),(R u92 Z611 92)⟩,Z2145,(R u127 Z3152 127),Z4761⟩,⟨⟨(R u79 Z787 79),(R Z6738 u74 74),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2345 u110 110),Z3325,Z5124⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5466 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z7158 u74 74),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,Z2652,Z3762⟩,⟨⟨Z353,Z5866,Z353,Z353⟩,⟨(R Z1892 u38 38),(R Z7695 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u49 Z2921 49),Z4320⟩,⟨⟨Z671,(R Z6412 u89 89),Z671,Z671⟩,(R (R (R Z2187 u74 74) u110 110) u122 122),Z3197,Z4914⟩,⟨⟨Z922,(R Z6847 u122 122),Z922,Z922⟩,Z2401,Z3420,(R (R Z5152 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z193 u100 100),Z5692,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1502,(R Z7449 u110 110),Z1502,Z1502⟩,(R u113 Z2739 113),Z3828⟩,⟨⟨(R u1 Z426 1),(R (R Z6048 u24 24) u88 88),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z2002 u40 40),(R Z7730 u94 94),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u63 Z3024 63),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u15 Z727 15),(R (R Z6530 u94 94) u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2245,(R u127 Z3253 127),Z4991⟩,⟨⟨(R u92 Z1005 92),(R (R (R Z6958 u24 24) u88 88) u122 122),(R u92 Z1005 92),(R u92 Z1005 92)⟩,(R Z2479 u40 40),Z3536,Z5190⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5275 u36 36) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1085,(R Z7072 u74 74),Z1085,Z1085⟩,(R u113 (R Z2540 u81 81) 113),Z3618⟩,⟨⟨Z275,(R (R Z5768 u36 36) u100 100),Z275,Z275⟩,⟨(R Z1630 u24 24),(R (R (R Z7530 u24 24) u88 88) u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z2815 63),Z3880⟩,⟨⟨(R u79 Z555 79),(R Z6252 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2119,(R Z7847 u122 122),Z2119,Z2119⟩,(R u92 Z3106 92),Z4680⟩,⟨⟨(R u15 Z759 15),(R Z6688 u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,(R Z2292 u100 100),(R u127 Z3292 127),Z5061⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5374 u36 36) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1259 u26 26),(R (R Z7118 u74 74) u94 94),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2597 49),Z3716⟩,⟨⟨(R u15 Z315 15),(R (R Z5788 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1736 u36 36),(R (R Z7583 u89 89) u94 94),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2881 u24 24),Z4096⟩,⟨⟨(R u15 Z622 15),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u15 Z622 15),(R u15 Z622 15)⟩,Z2150,(R u127 Z3163 127),(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),(R (R Z6765 u24 24) u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,Z2352,Z3372,Z5134⟩⟩,⟨⟨⟨Z141,(R (R Z5598 u36 36) u100 100),Z141,Z141⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z7171 u74 74) u122 122),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,Z2695,Z3769⟩,⟨⟨(R u104 Z383 104),Z5918,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u102 Z1906 102),(R Z7703 u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2955 113),Z4348⟩,⟨⟨Z688,(R Z6432 u89 89),Z688,Z688⟩,Z2203,(R (R Z3225 u94 94) u122 122),Z4919⟩,⟨⟨(R Z964 u81 81),(R (R Z6890 u74 74) u94 94),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u63 (R u15 Z2421 15) 63),Z3452,(R (R Z5156 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5705,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1509,(R (R (R Z7496 u24 24) u88 88) u89 89),Z1509,Z1509⟩,Z2768,Z3832⟩,⟨⟨Z472,(R Z6112 u74 74),Z472,Z472⟩,⟨(R u104 (R u102 Z2060 102) 104),Z7754,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u127 Z3045 127),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),Z6548,(R u79 Z742 79),(R u79 Z742 79)⟩,Z2252,(R u127 Z3257 127),(R (R Z5014 u36 36) u100 100)⟩,⟨⟨(R u92 Z1016 92),(R Z6983 u94 94),(R u92 Z1016 92),(R u92 Z1016 92)⟩,(R u49 Z2509 49),Z3557,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5317 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1108 82),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u49 Z2544 49),Z3633⟩,⟨⟨(R u102 Z283 102),(R (R Z5772 u36 36) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7557 u24 24) u88 88) u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2826 63),Z3885⟩,⟨⟨Z567,Z6272,Z567,Z567⟩,⟨Z2135,(R Z7852 u122 122),Z2135,Z2135⟩,(R u92 Z3117 92),Z4712⟩,⟨⟨(R u15 Z763 15),(R Z6712 u122 122),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2300,(R u127 Z3297 127),Z5069⟩⟩,⟨⟨⟨Z88,(R (R Z5379 u36 36) u100 100),Z88,Z88⟩,⟨(R Z1366 u28 28),(R (R (R Z7127 u74 74) u94 94) u122 122),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u113 Z2622 113),Z3739⟩,⟨⟨(R u79 Z331 79),Z5848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1788 u36 36),(R (R Z7593 u89 89) u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u104 Z2888 104),Z4116⟩,⟨⟨(R u79 Z647 79),(R (R Z6368 u24 24) u88 88),(R u79 Z647 79),(R u79 Z647 79)⟩,Z2154,Z3175,(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6796 u24 24) u88 88),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2360,Z3380,(R (R Z5138 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5647,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1452,(R (R Z7349 u94 94) u110 110),Z1452,Z1452⟩,(R Z2699 u100 100),Z3794⟩,⟨⟨(R u104 Z394 104),(R Z5980 u89 89),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z7710 u94 94),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z2977,Z4440⟩,⟨⟨Z694,(R Z6500 u94 94),Z694,Z694⟩,Z2218,(R (R (R Z3229 u94 94) u110 110) u122 122),(R (R Z4927 u36 36) u100 100)⟩,⟨⟨(R Z969 u81 81),(R Z6928 u110 110),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u127 (R u79 Z2447 79) 127),Z3460,Z5175⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5713 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1516,(R (R (R (R Z7500 u24 24) u88 88) u89 89) u122 122),Z1516,Z1516⟩,(R Z2778 u38 38),Z3848⟩,⟨⟨(R Z484 u26 26),(R (R Z6126 u74 74) u94 94),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z7764 u110 110),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R u127 Z3061 127),Z4624⟩,⟨⟨(R u79 Z746 79),(R Z6568 u122 122),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2261,Z3264,(R (R Z5020 u36 36) u100 100)⟩,⟨⟨Z1046,(R Z6989 u94 94),Z1046,Z1046⟩,(R u49 Z2518 49),Z3575,Z5247⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5352,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1153 u24 24),(R (R (R Z7090 u24 24) u74 74) u88 88),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u113 Z2568 113),Z3641⟩,⟨⟨(R u102 Z288 102),(R (R Z5777 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u127 Z2847 127),Z3954⟩,⟨⟨(R u92 Z599 92),Z6288,(R u92 Z599 92),(R u92 Z599 92)⟩,Z2139,(R u63 Z3137 63),Z4728⟩,⟨⟨(R u15 Z767 15),(R Z6733 u74 74),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2319,Z3317,Z5085⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5402,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R (R Z7133 u74 74) u110 110),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,(R u113 Z2635 113),Z3758⟩,⟨⟨(R u79 Z343 79),Z5858,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z7629 u89 89) u110 110) u122 122),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2907 u88 88),Z4176⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,(R (R Z2183 u110 110) u122 122),Z3191,Z4905⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z6836 u94 94),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R Z2369 u38 38),Z3412,Z5146⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5660,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z7406 u24 24) u88 88),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u49 Z2719 49),Z3816⟩,⟨⟨(R u1 Z408 1),Z6024,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z7726 u94 94) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R Z2990 u26 26),Z4484⟩,⟨⟨(R (R (R Z720 u74 74) u94 94) u110 110),(R (R Z6519 u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110),(R (R (R Z720 u74 74) u94 94) u110 110)⟩,Z2240,(R u127 Z3249 127),Z4940⟩,⟨⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R (R Z6954 u24 24) u88 88),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,(R Z2475 u40 40),Z3498,Z5185⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5735,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u102 Z2789 102),Z3861⟩,⟨⟨(R u15 Z519 15),(R Z6140 u74 74),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2089,(R Z7768 u122 122),Z2089,Z2089⟩,Z3071,Z4640⟩,⟨⟨(R u79 Z750 79),(R Z6600 u122 122),(R u79 Z750 79),(R u79 Z750 79)⟩,Z2274,(R u63 Z3268 63),Z5049⟩,⟨⟨Z1058,(R Z7023 u110 110),Z1058,Z1058⟩,(R u113 Z2527 113),Z3593,(R (R Z5258 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15338 ok15338)
