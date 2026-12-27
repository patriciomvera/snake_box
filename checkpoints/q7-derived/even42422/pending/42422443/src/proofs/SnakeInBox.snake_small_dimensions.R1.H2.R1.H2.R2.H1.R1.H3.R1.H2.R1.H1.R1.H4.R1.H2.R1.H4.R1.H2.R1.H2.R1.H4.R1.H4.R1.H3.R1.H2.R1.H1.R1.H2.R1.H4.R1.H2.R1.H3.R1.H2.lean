import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s38801 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391763) (lf 891816085010481160) (lf 57349)) (node (lf 2214830097) (lf 107215269232704) (lf 8560054953404329705510) (lf 2214830097)) (node (lf 68723570745373) (lf 954855485616783400) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892547) (lf 1004393986301149204) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3195205) (lf 7305676342096147333132) (lf 2885804043)) (node (lf 57728185999399) (lf 837761893560287248) (lf 846774594265645106) (lf 57728185999399)) (node (lf 15570878660) (lf 105559559241772) (lf 15570878660) (lf 15570878660)) (node (lf 1925227) (lf 891817740720455718) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3178869) (lf 8117306064141126238228) (lf 12013723795)) (node (lf 131403384971431) (lf 7084252369413516525592) (lf 8560199080687033729084) (lf 131403384971431)) (node (lf 51132995625029) (lf 9298140900131284402234) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936101522781798484) (lf 891816085010505788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537361547) (lf 107212853313564) (lf 945837293393559572) (lf 10537361547)) (node (lf 7010591510958326464662) (lf 8043735262827291246616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 122605478772744) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 801717702841434120) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1204359) (lf 3440927) (lf 990902974870536200) (lf 1204359)) (node (lf 417827) (lf 138551552344140) (lf 8117450189224807006246) (lf 417827)) (node (lf 516155) (lf 837761894768394280) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 891817739512496148) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143932939) (lf 3408207) (lf 7305739392490930634764) (lf 42333143932939)) (node (lf 101166412513444) (lf 116553870049296) (lf 909824989048946738) (lf 101166412513444)) (node (lf 1053962173196812426) (lf 1135023662652096556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1004406082405629994) (lf 1941613) (lf 1941613))) (node (node (lf 10537312403) (lf 3383707) (lf 7748398204264028389396) (lf 10537312403)) (node (lf 1369119578441187344) (lf 756688306724732952) (lf 7748542345840383574084) (lf 1369119578441187344)) (node (lf 121510330785989) (lf 9298276011418640646208) (lf 121510330785989) (lf 121510330785989)) (node (lf 9150697582724241866934) (lf 945863679390810175) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 8560054952304818077732) (lf 51131384569869)) (node (lf 11511056563710617518104) (lf 7084306414808068325404) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 51133398229021) (lf 108864469516296) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 891794094777597960) (lf 2105583) (lf 2105583)))) (node (node (node (lf 4630683653) (lf 3195179) (lf 6567707499954620760076) (lf 4630683653)) (node (lf 1026913085091496068) (lf 119859854442586) (lf 7305757423382114566186) (lf 1026913085091496068)) (node (lf 1597507) (lf 9150539916047970631720) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 860280998322323492) (lf 7449927751) (lf 7449927751))) (node (node (lf 10470137988) (lf 3391835) (lf 7453367388276404027404) (lf 10470137988)) (node (lf 837765199679471754) (lf 1116992771199516688) (lf 7305793459875714990136) (lf 837765199679471754)) (node (lf 43435743043599) (lf 8043645202929371578414) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449731119) (lf 882810542271004722) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268893319) (lf 117660831105040) (lf 7305739396888977145876) (lf 10268893319)) (node (lf 12416606373) (lf 7084333434206809341976) (lf 8560235114981610897478) (lf 12416606373)) (node (lf 103367511432038389123694614) (lf 1135043453861691468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186360) (lf 1044957722384859206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121506840682637) (lf 116561319460908) (lf 7305757420083579682852) (lf 121506840682637)) (node (lf 16711622809) (lf 837755299040804892) (lf 16711622809) (lf 16711622809)) (node (lf 138553297944788) (lf 860277698176778252) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658067521) (lf 828753594659684360) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 7453223273088327909388) (lf 11208417415)) (node (lf 127005875364007) (lf 83569326358544) (lf 1044928579823796266) (lf 127005875364007)) (node (lf 14295801989) (lf 100060658843692) (lf 14295801989) (lf 14295801989)) (node (lf 13282196222757368004648) (lf 1004423674189283364) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10035172900632860393480) (lf 3309923) (lf 8560235083095773691916) (lf 10035172900632860393480)) (node (lf 3020201997) (lf 117653516173328) (lf 990893080876646456) (lf 3020201997)) (node (lf 118211795902611) (lf 7822257256844736544822) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 1004406083345154104) (lf 7852679219) (lf 7852679219))) (node (node (lf 101715094462613) (lf 107212584894488) (lf 7748515297854340235284) (lf 101715094462613)) (node (lf 31339772796967) (lf 864774696439644184) (lf 1062970466124005468) (lf 31339772796967)) (node (lf 8120967253) (lf 981902372954128470) (lf 8120967253) (lf 8120967253)) (node (lf 2072701) (lf 115456506216511) (lf 2072701) (lf 2072701))) (node (node (lf 1319067) (lf 963877534318641198) (lf 8560181053094384680996) (lf 1319067)) (node (lf 138001260109995) (lf 954848889352650780) (lf 138001260109995) (lf 138001260109995)) (node (lf 942181) (lf 909832137485139980) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 909824986230177800) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 1044938474622779400) (lf 548869)) (node (lf 4362346521) (lf 981891934036115520) (lf 7231925408891845099558) (lf 4362346521)) (node (lf 106115557187741) (lf 1116985074618040360) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925283) (lf 801722101760671764) (lf 1925283) (lf 1925283))) (node (node (lf 10403029131) (lf 3342661) (lf 8707628891700623392780) (lf 10403029131)) (node (lf 7046766629) (lf 954855485616750608) (lf 8117450195821876772914) (lf 7046766629)) (node (lf 43435877294091) (lf 117653516156972) (lf 43435877294091) (lf 43435877294091)) (node (lf 8255266891) (lf 1004418176765280294) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161436819) (lf 3309941) (lf 6789149498030877360148) (lf 14161436819)) (node (lf 1071961176664260750) (lf 7895909108658213191704) (lf 945859283626115132) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 981890277923455040) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147447) (lf 945860937725395004) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 107212853477404) (lf 8707908119275567382548) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 963853889584152600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 122606686879752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606910140) (lf 891789696731021320) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1597579) (lf 3178789) (lf 990907372917112840) (lf 1597579)) (node (lf 1466531) (lf 963886881576763476) (lf 8560280133385698639910) (lf 1466531)) (node (lf 1564859) (lf 864783492666884136) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 945860935041040404) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3195219) (lf 8560117989505461846028) (lf 42334217707533)) (node (lf 127555698237604) (lf 136347495268368) (lf 945853786067976242) (lf 127555698237604)) (node (lf 59929625469003) (lf 1117012562409111596) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429788191944845590604) (lf 909832139498405930) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10268876933) (lf 95668450910254) (lf 765693308298412052) (lf 10268876933)) (node (lf 32439284424723) (lf 837753097467297816) (lf 909834884653596740) (lf 32439284424723)) (node (lf 120960574963908) (lf 981901273039798348) (lf 120960574963908) (lf 120960574963908)) (node (lf 8658034805) (lf 1044957722250641476) (lf 8658034805) (lf 8658034805))) (node (node (lf 85837127663781805736280076) (lf 95668450738220) (lf 7231925407792333471780) (lf 85837127663781805736280076)) (node (lf 12416639129) (lf 783712100156801052) (lf 12416639129) (lf 12416639129)) (node (lf 53332555767837) (lf 115461539381256) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 1062930883167813640) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 7453151215494289850380) (lf 13221601413)) (node (lf 56628540153895) (lf 138551552344160) (lf 8560136020396645777450) (lf 56628540153895)) (node (lf 680003) (lf 1134999473396383784) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1004403882979688484) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301723147) (lf 3539291) (lf 8707745985290935238668) (lf 5301723147)) (node (lf 8633913991695749628042) (lf 1116994970222805008) (lf 8560172056890246201400) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 95663954690094) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 909832140035276850) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642899) (lf 138549404860432) (lf 8560117993903508357140) (lf 14429642899)) (node (lf 12013838485) (lf 8043564126041450856472) (lf 1062958371496099910) (lf 12013838485)) (node (lf 135804116066455) (lf 117654187327566) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 945866985240674378) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 13087014956) (lf 8560136017098110894116) (lf 121508719730837)) (node (lf 136901614182553) (lf 7822284264148849655836) (lf 136901614182553) (lf 136901614182553)) (node (lf 1135028616763703452) (lf 860280996711710732) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249050873) (lf 801734195516096520) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271623) (lf 3391803) (lf 8707601870102859120652) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 85764859985936) (lf 7305739413381651562546) (lf 8486285992611741450374)) (node (lf 12027736550504854511682) (lf 864793387331960876) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1908967) (lf 1062972118612672548) (lf 1908967) (lf 1908967))) (node (node (lf 3422724115) (lf 3228009) (lf 8707854071681992327180) (lf 3422724115)) (node (lf 7315234829) (lf 1117009263874179088) (lf 7453367414664683094076) (lf 7315234829)) (node (lf 120410953375891) (lf 9298023804341949300790) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1004411580903374904) (lf 16577880243) (lf 16577880243))) (node (node (lf 828750302635278484) (lf 981891931351760920) (lf 882786898610257940) (lf 828750302635278484)) (node (lf 93694038668630720082395158) (lf 9298023787849274884120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054145634328) (lf 1135024762163822678) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 68727329366109) (lf 1044957723861254236) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826977) (lf 1116999921649516590) (lf 8117477209723059650596) (lf 1826977)) (node (lf 9224227824150619963546) (lf 981870487116922908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 990896930777956364) (lf 942187) (lf 942187)) (node (lf 3178761) (lf 1062947375842476040) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3424537) (lf 945863679390810120) (lf 155659)) (node (lf 6510092321) (lf 1135014321366990912) (lf 8560118003799113007142) (lf 6510092321)) (node (lf 139100906021021) (lf 783718699239850024) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 860288693830090772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624270987) (lf 3293511) (lf 7231925394598193938444) (lf 13624270987)) (node (lf 3825541129) (lf 1116985074618007568) (lf 7453376416366379712562) (lf 3825541129)) (node (lf 99739700883462732043010058) (lf 138546787221548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 1044957720237375526) (lf 15906726091) (lf 15906726091))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 8707610881700160389140) (lf 10182728842672787832836)) (node (lf 3154485265) (lf 9297861658262689251352) (lf 8707908141265799938108) (lf 3154485265)) (node (lf 6241820693) (lf 1116998268757852224) (lf 6241820693) (lf 6241820693)) (node (lf 16712130791) (lf 1044957721713770556) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 107213658357800) (lf 6936723459416915230756) (lf 8043618171440365453450)) (node (lf 66524816023607) (lf 9150566928849641881624) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817045) (lf 122607492284424) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060608667254972) (lf 1044912086343319560) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 872488965) (lf 3309861) (lf 1044956066809085960) (lf 872488965)) (node (lf 10773096719422698307588) (lf 1135023667417153620) (lf 8117369126630537445418) (lf 10773096719422698307588)) (node (lf 4362575929) (lf 864783493874843688) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 1044940126843371540) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000834017453136398098442) (lf 3342675) (lf 7305757406889440149516) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 95662612267024) (lf 8707908135768241799218) (lf 58827831877675)) (node (lf 51132458639373) (lf 1135043453861691436) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824868412175078228012) (lf 1004423674591936554) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14295474325) (lf 92369915805712) (lf 7453286327881157722132) (lf 14295474325)) (node (lf 12550856883) (lf 954846689523761176) (lf 8560280149878373056580) (lf 12550856883)) (node (lf 990909030104334484) (lf 981902372551442508) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121131065) (lf 122608700784708) (lf 8121131065) (lf 8121131065))) (node (node (lf 103914386186389) (lf 107214866432044) (lf 8117369123332002562084) (lf 103914386186389)) (node (lf 136902151184567) (lf 85768349777948) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556749) (lf 127556167467016) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 801730896981164040) (lf 2023647) (lf 2023647)))) (node (node (node (lf 882795696851353733) (lf 3326257) (lf 8707529812508821061644) (lf 882795696851353733)) (node (lf 88859811084653856798556166) (lf 83565836697616) (lf 8560172049193664806954) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 864786790262095916) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 1004410480049553444) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222791) (lf 3440993) (lf 8560181039900245147660) (lf 11745222791)) (node (lf 7315234859) (lf 105559559241744) (lf 8707755016679445807160) (lf 7315234859)) (node (lf 50033618214931) (lf 954858784957300782) (lf 50033618214931) (lf 50033618214931)) (node (lf 1958121) (lf 1004423675128807474) (lf 1958121) (lf 1958121))) (node (node (lf 7896026202252887867526) (lf 107212584615960) (lf 7305757411287486660628) (lf 7896026202252887867526)) (node (lf 12684927125) (lf 6863008534118911098904) (lf 8707854105766852788298) (lf 12684927125)) (node (lf 1108007568553853078) (lf 8043744303011894837332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599003) (lf 1062960575552520266) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939732) (lf 138551552344108) (lf 7453367401470543560740) (lf 8117414157133615939732)) (node (lf 67624059232307) (lf 954848888547278876) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 860288693293219852) (lf 778331) (lf 778331)) (node (lf 17249018049) (lf 909820588183601160) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740061023700435124228) (lf 3277117) (lf 6936723446222775697420) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 85767007469584) (lf 8560118010396182773810) (lf 2751782949)) (node (lf 15503909063) (lf 102261024309292) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 1004396186532397094) (lf 1908965) (lf 1908965))) (node (node (lf 3422773267) (lf 3178861) (lf 1062926485658894348) (lf 3422773267)) (node (lf 59927477723149) (lf 1117010363385823248) (lf 8707746011679214305340) (lf 59927477723149)) (node (lf 8929188018558074372242) (lf 9150449853951027707962) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1126035163082014898) (lf 990896933730746424) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 1269787) (lf 1116999920173121560) (lf 8707754996888236507156) (lf 1269787)) (node (lf 101717107957927) (lf 83569326784536) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1135043453861691488) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 1062977068226936936) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826971) (lf 107214598307894) (lf 8560235096289913225252) (lf 1826971)) (node (lf 35738222026781) (lf 1134992876326617116) (lf 35738222026781) (lf 35738222026781)) (node (lf 106994141370981130044981282) (lf 1044957718492545036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 891813885987192840) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 107759924707336) (lf 1204357)) (node (lf 105563922071704) (lf 117660831105100) (lf 8117414160427787976742) (lf 105563922071704)) (node (lf 16980091037) (lf 7084369471799921393704) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 846758100181942292) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 8707664920497642422284) (lf 7453250302387237781643)) (node (lf 101716168335525) (lf 102258474057744) (lf 891810590539431986) (lf 101716168335525)) (node (lf 129207314768011) (lf 963886874261880876) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250187) (lf 122606687518758) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 6936741465019331723284) (lf 10182981046450943836164)) (node (lf 4362444841) (lf 7084306412609045069848) (lf 7748524331441874059332) (lf 4362444841)) (node (lf 64327672045637) (lf 9150548936441364922432) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 891820491177246788) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537319477269) (lf 864783498371137576) (lf 6567806592340562624548) (lf 33537319477269)) (node (lf 35737953443865) (lf 9298275989428408090648) (lf 35737953443865) (lf 35737953443865)) (node (lf 51133398294605) (lf 103360468844552) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007727) (lf 801722100888010760) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 127551134302216) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 1117010363385823267) (lf 7231952432688632627242) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 1116985074618302504) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 105013293514772) (lf 7449944167) (lf 7449944167))) (node (node (lf 85771370446980) (lf 3277145) (lf 8560136003903971360780) (lf 85771370446980)) (node (lf 90068884532266470469812234) (lf 1135002771930857488) (lf 7453331383668640809016) (lf 90068884532266470469812234)) (node (lf 12249052438445024641036) (lf 7822257252446690033710) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 138554371817700) (lf 105014769909802) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3691192343) (lf 102265520603152) (lf 8707664924895688933396) (lf 3691192343)) (node (lf 16308986035) (lf 1116976278525018136) (lf 1044942873474957380) (lf 16308986035)) (node (lf 7986667603) (lf 1117012562409111628) (lf 7986667603) (lf 7986667603)) (node (lf 140754200477928) (lf 1004418178912763974) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 121508719730843) (lf 5100634147) (lf 8560118002699601379364) (lf 121508719730843)) (node (lf 12953526425) (lf 783712102170083356) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 12818743304) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445859000902036996286) (lf 909817289648668680) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 6789140486433576091660) (lf 2617368583)) (node (lf 100616656707719) (lf 864774695634010128) (lf 8560280135584721895466) (lf 100616656707719)) (node (lf 11953940561512599404548) (lf 95663954444332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66527500754985) (lf 1004413778584485924) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140973577) (lf 3539297) (lf 8117477196528920117260) (lf 1140973577)) (node (lf 33538124898317) (lf 117653516156944) (lf 8117513249515194957880) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 9298140893534214635566) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2105577) (lf 1062954527366152242) (lf 2105577) (lf 2105577))) (node (node (lf 3825410069) (lf 878304192119652376) (lf 8560136008302017871892) (lf 3825410069)) (node (lf 101167016476820) (lf 7822257240352062128152) (lf 8560280157574954451026) (lf 101167016476820)) (node (lf 5839167513) (lf 9150566961834990714964) (lf 5839167513) (lf 5839167513)) (node (lf 16846250203) (lf 1004423677276291154) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 878307492130979886) (lf 8707745998485074772004) (lf 270363)) (node (lf 94905178124558541550600218) (lf 1116978477548535836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 882810539720867852) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 93466273333256) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1138699) (lf 3408193) (lf 6567806579146423091212) (lf 1138699)) (node (lf 3825541159) (lf 1134992876326060048) (lf 7748479285549995622450) (lf 3825541159)) (node (lf 1630405) (lf 105558351282220) (lf 1630405) (lf 1630405)) (node (lf 2040041) (lf 1004403883113906214) (lf 2040041) (lf 2040041))) (node (node (lf 10134659219) (lf 3309933) (lf 6936714443421567451156) (lf 10134659219)) (node (lf 3154436111) (lf 1135043453861691408) (lf 8707755018878469062716) (lf 3154436111)) (node (lf 6241820755) (lf 1135009369000869946) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389332) (lf 105015709433912) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 8707773011286746021908) (lf 6107144219)) (node (lf 135802102669463) (lf 963853888912998424) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733439179) (lf 127558314950719) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 129755190820972) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826959) (lf 954870335869190202) (lf 8707908128071660404772) (lf 1826959)) (node (lf 68723570860061) (lf 837761893560320040) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 122604942688268) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 1044936275599491080) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 909830483788398600) (lf 90117)) (node (lf 4362346525) (lf 107215269249088) (lf 8707628905994274553894) (lf 4362346525)) (node (lf 11658900734477227884572) (lf 963862685005742120) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1892515) (lf 860280997248581652) (lf 1892515) (lf 1892515))) (node (node (lf 2885902347) (lf 3227973) (lf 7748398199865981878284) (lf 2885902347)) (node (lf 57727112241161) (lf 864783491727163408) (lf 7305793456577180106802) (lf 57727112241161)) (node (lf 1663051) (lf 1116998268757737516) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 909832139229970470) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3195253) (lf 8560027921910960783380) (lf 14161207443)) (node (lf 131403384938639) (lf 702645109854011416) (lf 8707773033276978577468) (lf 131403384938639)) (node (lf 64327672045651) (lf 1135009369001033786) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250566740) (lf 891817742196850748) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12550643867) (lf 954870333855924252) (lf 8560280123490093989908) (lf 12550643867)) (node (lf 9076653869361651925158) (lf 954846690329395224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 105014366601224) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224653501) (lf 828739301008310280) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597575) (lf 3473695) (lf 1044946171204288520) (lf 1597575)) (node (lf 1351843) (lf 117660831105102) (lf 8560172046994641551398) (lf 1351843)) (node (lf 516151) (lf 837761896110571560) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1004411578487455764) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944059559941) (lf 3457359) (lf 7453313345080875483148) (lf 15944059559941)) (node (lf 1044936279962468516) (lf 117653515894800) (lf 8117513246216660074546) (lf 1044936279962468516)) (node (lf 51132458688581) (lf 117654187327532) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478797) (lf 882810541734133802) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14295408787) (lf 3408255) (lf 8117333085738890510356) (lf 14295408787)) (node (lf 1369129474180087824) (lf 9150341748868272947224) (lf 8117477227315245695044) (lf 1369129474180087824)) (node (lf 121510330785941) (lf 116553870327884) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 945863686705791044) (lf 2039929) (lf 2039929))) (node (node (lf 85835946946058649289785356) (lf 981891932425502760) (lf 8707628904894762926116) (lf 85835946946058649289785356)) (node (lf 11511308769138242289688) (lf 756690504405811228) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 68725718605853) (lf 122608834625544) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 945837291111350280) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 6789068428839538032652) (lf 4630814725)) (node (lf 1368103) (lf 1117012567442522202) (lf 7453331375972059414570) (lf 1368103)) (node (lf 565315) (lf 963862685677174824) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 860285396368900132) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3440987) (lf 7748515293456293724172) (lf 1171471)) (node (lf 1053944579064422562) (lf 864793387331960848) (lf 7453367412465659838520) (lf 1053944579064422562)) (node (lf 12322920488879339946054) (lf 864786792409727022) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1958123) (lf 1004410480989077554) (lf 1958123) (lf 1958123))) (node (node (lf 12282175639) (lf 10939531280) (lf 7453313349478921994260) (lf 12282175639)) (node (lf 12416606357) (lf 783709903146827800) (lf 8560280150977884684358) (lf 12416606357)) (node (lf 135804116164807) (lf 963886874261880910) (lf 135804116164807) (lf 135804116164807)) (node (lf 140754200363192) (lf 1062958376529264710) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 121508719763613) (lf 117660831105068) (lf 7453331372673524531236) (lf 121508719763613)) (node (lf 106115288604825) (lf 9150422815860589019164) (lf 106115288604825) (lf 106115288604825)) (node (lf 121510666338460) (lf 1004392886252634124) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034785) (lf 846767993437601800) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 7748371178268217606156) (lf 13355901063)) (node (lf 127005338427527) (lf 1116976278524854288) (lf 1062942978333311018) (lf 127005338427527)) (node (lf 1026937276495052932) (lf 954863182198259756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1621361843598311464) (lf 1044940127917113380) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 1204243) (lf 3342691) (lf 8707809035685718540300) (lf 1204243)) (node (lf 7315234853) (lf 6443089936) (lf 8707908139066776682552) (lf 7315234853)) (node (lf 133605361361107) (lf 9150422830154240180278) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 882810542673657912) (lf 8255332403) (lf 8255332403))) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 8117450179329202356244) (lf 101715631349909)) (node (lf 31339772796951) (lf 7822284261949826400280) (lf 1062977063193772136) (lf 31339772796951)) (node (lf 6510256153) (lf 9150566962934502342742) (lf 6510256153) (lf 6510256153)) (node (lf 68727732084845) (lf 115461539659858) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 95668451147822) (lf 8707755005684329529380) (lf 1319063)) (node (lf 7010609527555859234970) (lf 9298113862040845713436) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 1004413776973873164) (lf 827459) (lf 827459)) (node (lf 3318163) (lf 945853783786012680) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3293461) (lf 1062952873400696840) (lf 90119)) (node (lf 6509830169) (lf 107215269396544) (lf 8117369124431514189862) (lf 6509830169)) (node (lf 139101174472891) (lf 1134999473395957800) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990851) (lf 860285395295158292) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3162439) (lf 765688910251900940) (lf 11476770955)) (node (lf 31338833158153) (lf 963862685005709328) (lf 8560172053591711318066) (lf 31338833158153)) (node (lf 58829979623499) (lf 119852807847980) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 990896932522786854) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 6936723450620822208532) (lf 7748434236364146507923)) (node (lf 1071961176664227982) (lf 8043483061248158040088) (lf 8560280145480326545468) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 105559559340096) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986798647) (lf 1004418178241675324) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627467) (lf 1116982328255512604) (lf 1044916485195890708) (lf 12550627467)) (node (lf 1515577) (lf 9150548914451132366872) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 105014769303560) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 909804095508938760) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1597587) (lf 3195173) (lf 1044950569250865160) (lf 1597587)) (node (lf 1351717) (lf 116561319559252) (lf 990883185271996454) (lf 1351717)) (node (lf 1564855) (lf 7822284270745919422504) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1004418175557320724) (lf 15638241477) (lf 15638241477))) (node (node (lf 42334217805837) (lf 3227987) (lf 8707691942095406694412) (lf 42334217805837)) (node (lf 1400875) (lf 138546786959376) (lf 8560280139982768406578) (lf 1400875)) (node (lf 51132458688525) (lf 1135026961187029036) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590572) (lf 1004413778987139114) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235077) (lf 107215269134371) (lf 6936777493816350752788) (lf 117108257235077)) (node (lf 63225878470707) (lf 864774695634173976) (lf 8117513256112264724548) (lf 63225878470707)) (node (lf 990909030104334484) (lf 116554675683404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 70926621122617) (lf 1062957277017636932) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85837127663780156267462668) (lf 100066497314860) (lf 7305712384087305895972) (lf 85837127663780156267462668)) (node (lf 16711622839) (lf 864776894657429532) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057741) (lf 122609640030216) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 81371645247496) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11074183301) (lf 3506479) (lf 7748299120674179547148) (lf 11074183301)) (node (lf 30239724199943) (lf 1135043458626453624) (lf 8707709972986590625834) (lf 30239724199943)) (node (lf 1614019) (lf 9298275998224501112872) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 860290893927120932) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301723143) (lf 3318163) (lf 882782500563746828) (lf 5301723143)) (node (lf 3020251173) (lf 105558217064464) (lf 8707746009480191049784) (lf 3020251173)) (node (lf 1728595) (lf 1116988373153185838) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 945860937054306354) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 734172511369134104) (lf 8707691946493453205524) (lf 12282159239)) (node (lf 12685090981) (lf 783709904489005080) (lf 8560235117180634153034) (lf 12685090981)) (node (lf 1108007568553951430) (lf 1117010363385823310) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8255135803) (lf 1004418179181199434) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730829) (lf 136347495268387) (lf 8707709969688055742500) (lf 121508719730829)) (node (lf 9150449853405433495704) (lf 864776896805077020) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 138553297895580) (lf 1004396184787566604) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105597) (lf 828755793682972680) (lf 2105597) (lf 2105597)))) (node (node (node (lf 22541666230281) (lf 3506491) (lf 738667312487628812) (lf 22541666230281)) (node (lf 8486322021408760414342) (lf 783712100156669968) (lf 7453313365971596410930) (lf 8486322021408760414342)) (node (lf 12027664488512300269574) (lf 102259682132012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257833) (lf 105014367256612) (lf 15638257833) (lf 15638257833))) (node (node (lf 5570207763) (lf 3260777) (lf 990868891620835340) (lf 5570207763)) (node (lf 33538124849165) (lf 1135023662652096528) (lf 7748515319844572790844) (lf 33538124849165)) (node (lf 133605361344659) (lf 864793388137316410) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315731) (lf 1004413779926663224) (lf 16846315731) (lf 16846315731))) (node (node (lf 101165338640532) (lf 89620398997528) (lf 7453376399873705295892) (lf 101165338640532)) (node (lf 93696104730989123407855638) (lf 954846689524023320) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248285167640) (lf 1117012562409160794) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727329366077) (lf 1062972122370768988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 1135002774548742190) (lf 8560199067492894195748) (lf 1269911)) (node (lf 9224227823600260169882) (lf 9150566931048665137180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876579) (lf 1004423672578670604) (lf 876579) (lf 876579)) (node (lf 3211529) (lf 97864319909896) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 990899676335603720) (lf 77978150488493595035746308)) (node (lf 10805813401) (lf 116561319460940) (lf 828753598686363686) (lf 10805813401)) (node (lf 12953559197) (lf 783718700582027304) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 1004403881905946644) (lf 1876069) (lf 1876069))) (node (node (lf 11476885643) (lf 3342663) (lf 7305712370893166362636) (lf 11476885643)) (node (lf 7046897705) (lf 1134999473395925008) (lf 7748524321546269409330) (lf 7046897705)) (node (lf 99740291179273090748661770) (lf 119852807864364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 1062954526560845862) (lf 15906726059) (lf 15906726059))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 747678909788897300) (lf 83418980732527781374738436)) (node (lf 4362461225) (lf 756688303235072024) (lf 1044938475428446268) (lf 4362461225)) (node (lf 7852433477) (lf 954868680561950784) (lf 7852433477) (lf 7852433477)) (node (lf 16712130775) (lf 1062954528037240892) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 783718705078321192) (lf 7231871364596804927524) (lf 1286173)) (node (lf 31339772715033) (lf 9298140881439586730008) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555817037) (lf 105015708942344) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056891) (lf 1062926485121237000) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3326245) (lf 1062970465587003400) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 981902379597906006) (lf 8560090984400371990570) (lf 10773348923201055662114)) (node (lf 96718788228421268288241696) (lf 9150449844055423057960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 1044957719029415956) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 3539287) (lf 7453331359479384997900) (lf 81000834017453136196747268)) (node (lf 32438747488267) (lf 954858784151683088) (lf 1044932977870307378) (lf 32438747488267)) (node (lf 59928551661581) (lf 7084369475098456277038) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788191944442740780) (lf 1044940128319766570) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 14295408773) (lf 10939105296) (lf 7748434233061047418900) (lf 14295408773)) (node (lf 12282388627) (lf 963853888912719896) (lf 8707854102468317904964) (lf 12282388627)) (node (lf 120960574849172) (lf 117654187327564) (lf 120960574849172) (lf 120960574849172)) (node (lf 8121032761) (lf 909835989198389318) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506572230805) (lf 105564055535660) (lf 8560090981101837107236) (lf 121506572230805)) (node (lf 101717107875993) (lf 1116978477548273692) (lf 101717107875993) (lf 101717107875993)) (node (lf 51132995575837) (lf 127558314950664) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 828752495148040200) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3162419) (lf 666609718449569804) (lf 1105927)) (node (lf 100617059377319) (lf 783709901133381648) (lf 8707746001783609655338) (lf 100617059377319)) (node (lf 1613893) (lf 95662612267052) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 891817740586237988) (lf 15503777959) (lf 15503777959))) (node (node (lf 95667109314694) (lf 3473761) (lf 8707754992490189996044) (lf 95667109314694)) (node (lf 33538124898341) (lf 1116998268757737488) (lf 8117477220718175928376) (lf 33538124898341)) (node (lf 63227757748243) (lf 8043744282121173909550) (lf 63227757748243) (lf 63227757748243)) (node (lf 17248919785) (lf 1044932977064665138) (lf 17248919785) (lf 17248919785))) (node (node (lf 1253401) (lf 783715955561054232) (lf 7453331363877431509012) (lf 1253401)) (node (lf 846777896962130068) (lf 7084369463003828371480) (lf 8707908148962381332554) (lf 846777896962130068)) (node (lf 9076798001593970114710) (lf 963886874932985940) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 1062972121162809418) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414157133615939724) (lf 819750800632234030) (lf 7748515306650433257508) (lf 8117414157133615939724)) (node (lf 32439015923739) (lf 963856087936237596) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 1004403881369075724) (lf 778327) (lf 778327)) (node (lf 2105537) (lf 990885382684229640) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9740061028098481635332) (lf 3309885) (lf 8117315066942334484492) (lf 9740061028098481635332)) (node (lf 31338833174565) (lf 954848888546885648) (lf 828760195756130354) (lf 31338833174565)) (node (lf 14430036103) (lf 1116994970222805036) (lf 14430036103) (lf 14430036103)) (node (lf 15638241449) (lf 860285396503117862) (lf 15638241449) (lf 15638241449))) (node (node (lf 5570256915) (lf 3195245) (lf 6272631656766815633428) (lf 5570256915)) (node (lf 90673421238057828838834188) (lf 1135026961187029008) (lf 882808888842813500) (lf 90673421238057828838834188)) (node (lf 8929206032956583854226) (lf 9298023806540972556346) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867123) (lf 1004423675531460664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1946378259) (lf 1135014318682636312) (lf 891794097865015316) (lf 1946378259)) (node (lf 135802102669491) (lf 1116976278525280280) (lf 135802102669491) (lf 135802102669491)) (node (lf 104575551798932480008470554) (lf 14965792776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 1062977070374420584) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 945846089486581796) (lf 1237135)) (node (lf 68723839311931) (lf 9298275991627431346204) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 1062954524816015372) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 909828284765110280) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 1044943972181000200) (lf 1335429)) (node (lf 303139) (lf 119859854393420) (lf 8560136018197622521894) (lf 303139)) (node (lf 1135012671898730652) (lf 7822239234749645635624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258149) (lf 1004406080929234964) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 3391821) (lf 801717707270930444) (lf 1155085)) (node (lf 128104447402149) (lf 105557411594256) (lf 7748542335944778924082) (lf 128104447402149)) (node (lf 128657491845314) (lf 981901273039798316) (lf 128657491845314) (lf 128657491845314)) (node (lf 16846250155) (lf 860285396771553322) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981046451145187332) (lf 3506557) (lf 7231889370199221420052) (lf 10182981046451145187332)) (node (lf 3020234769) (lf 756688305382555672) (lf 8560181070686570725444) (lf 3020234769)) (node (lf 51132995510293) (lf 9150566950839874437184) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 1004411581708681284) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 864783491928686632) (lf 6789167521225479897124) (lf 33537050976269)) (node (lf 66524816023593) (lf 756690502258327580) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 122608163454984) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 828743699054886920) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 129750157590536) (lf 2483134469)) (node (lf 11342749829) (lf 1117010366271782998) (lf 8117396148228301717546) (lf 11342749829)) (node (lf 9445602264933595545760) (lf 1134999473396219944) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986815079) (lf 122605479559188) (lf 7986815079) (lf 7986815079))) (node (node (lf 9463480452) (lf 3293529) (lf 8707709956493916209164) (lf 9463480452)) (node (lf 102816082649227) (lf 864791188308672528) (lf 8560136028093227171896) (lf 102816082649227)) (node (lf 12249124504285601153036) (lf 837765194645454894) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 122606955954218) (lf 1957999) (lf 1957999))) (node (node (lf 5838659603) (lf 105564055535632) (lf 801722105317441556) (lf 5838659603)) (node (lf 133603213631667) (lf 1134990677302935576) (lf 1062957271984472132) (lf 133603213631667)) (node (lf 5839151127) (lf 1135026961187029068) (lf 5839151127) (lf 5839151127)) (node (lf 1153058410315186360) (lf 990900782491205702) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88521223348365) (lf 5100822572) (lf 8707691955289546227748) (lf 88521223348365)) (node (lf 16711688377) (lf 783712103512260636) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 14966226952) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105473) (lf 990882084149297160) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3359031) (lf 6936714439023520940044) (lf 4765048839)) (node (lf 127005875314855) (lf 83567984181264) (lf 8707854088174666743850) (lf 127005875314855)) (node (lf 11953940565910645915652) (lf 1116988373152940076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 945860936114782244) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 18143082815497) (lf 3162467) (lf 8560199054298754662412) (lf 18143082815497)) (node (lf 59927477723179) (lf 6443073552) (lf 945857084602859576) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 1116988373153349678) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753462198504) (lf 105015306780722) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 2214797321) (lf 878307490654584856) (lf 8707709960891962720276) (lf 2214797321)) (node (lf 103366039732372) (lf 7896044216647034552344) (lf 990907374527807570) (lf 103366039732372)) (node (lf 8120967255) (lf 9298140914424935563348) (lf 8120967255) (lf 8120967255)) (node (lf 16846250171) (lf 1044950575089516626) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 95668450983982) (lf 882795694703280164) (lf 221207)) (node (lf 103916399648939) (lf 1134992876326453276) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1004410478438940684) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 846774590507466760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1812045835) (lf 3506497) (lf 6789167508031340363788) (lf 1812045835)) (node (lf 2751782921) (lf 92361929850896) (lf 8117414167024857743410) (lf 2751782921)) (node (lf 15637995717) (lf 954868679756480556) (lf 15637995717) (lf 15637995717)) (node (lf 16712016041) (lf 860290894061338662) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403094675) (lf 3342701) (lf 7231862348601457147924) (lf 10403094675)) (node (lf 7449468967) (lf 702645107706527768) (lf 891816088097570876) (lf 7449468967)) (node (lf 5704933445) (lf 9298113878533520130106) (lf 5704933445) (lf 5704933445)) (node (lf 13724936103172250681444) (lf 122607895478328) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 909808496374530068) (lf 3959644179)) (node (lf 135801968418983) (lf 83569326800920) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 105012755791880) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 666609712007053320) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 1044925281288912932) (lf 8191210140627507527822)) (node (lf 35738221912093) (lf 864783491727196200) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 860277698713649172) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 1062950674377408520) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 945859281344233480) (lf 155653)) (node (lf 6509830173) (lf 954870336271843392) (lf 765703203903062054) (lf 6509830173)) (node (lf 11658900736126696652828) (lf 981877083783659560) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1990891) (lf 765693306889125908) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3260741) (lf 8117333081340843999244) (lf 5033517067)) (node (lf 3825541157) (lf 92364077334544) (lf 7453367409167124955186) (lf 3825541157)) (node (lf 50033081294923) (lf 1135012667535654956) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 1004413778718703654) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013756563) (lf 3228021) (lf 8707601874500905631764) (lf 12013756563)) (node (lf 855780147877691534) (lf 702645109988229144) (lf 8560235109484052758588) (lf 855780147877691534)) (node (lf 51132995624981) (lf 9298276008120105762874) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 1004411581171810364) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 963877533110681628) (lf 8707854076080038838292) (lf 14698127515)) (node (lf 9076653869361651925142) (lf 9150539907251877609496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 122606552645640) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 846753699786227720) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1204363) (lf 3490079) (lf 1062960569982205960) (lf 1204363)) (node (lf 1368227) (lf 13087014990) (lf 8707745999584586399782) (lf 1368227)) (node (lf 516143) (lf 9297996775047603634216) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 909832138022010900) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3539279) (lf 7748461250260765179916) (lf 24740957921293)) (node (lf 127554691580068) (lf 119852807585808) (lf 8560235103986494619698) (lf 127554691580068)) (node (lf 59928551710789) (lf 1117010363385823276) (lf 59928551710789) (lf 59928551710789)) (node (lf 59930162339885) (lf 1004410480452206634) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10537345173) (lf 3506559) (lf 8560054943508725055508) (lf 10537345173)) (node (lf 1369129474180055056) (lf 783709901133545496) (lf 8560199085085080240196) (lf 1369129474180055056)) (node (lf 117112149942421) (lf 117653516173388) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147509) (lf 1004418178778546244) (lf 8121147509) (lf 8121147509))) (node (node (lf 85837127537679366701088780) (lf 107213658783784) (lf 765702104391434276) (lf 85837127537679366701088780)) (node (lf 12953526455) (lf 756690505747988508) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767885) (lf 111063492804616) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 990873288056143880) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3260715) (lf 6936642381429482881036) (lf 10000375941)) (node (lf 30239724216359) (lf 136350381572192) (lf 7748479281151949111338) (lf 30239724216359)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 1004400584444756004) (lf 16040927463) (lf 16040927463))) (node (node (lf 3154255887) (lf 3473755) (lf 8117450174931155845132) (lf 3154255887)) (node (lf 1053937981793255562) (lf 102259682131984) (lf 7748515317645549535288) (lf 1053937981793255562)) (node (lf 12322848423038629232654) (lf 9150449847353957941294) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1958119) (lf 891817741525762098) (lf 1958119) (lf 1958119))) (node (node (lf 14429659287) (lf 13087014928) (lf 7748461254658811691028) (lf 14429659287)) (node (lf 12685041829) (lf 7822203197156533583896) (lf 8707908146763358076998) (lf 12685041829)) (node (lf 118211661586583) (lf 1117009263874179150) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 108864469893190) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 119859854393388) (lf 7748479277853414228004) (lf 103914386137229)) (node (lf 136902151184553) (lf 9297996768450533867548) (lf 136902151184553) (lf 136902151184553)) (node (lf 1135028616763703452) (lf 860278797688422412) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034753) (lf 990883183660941320) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3326265) (lf 8117306059743079727116) (lf 13356032135)) (node (lf 6715398561535624495238) (lf 1134990677302771728) (lf 6936804531906789441586) (lf 6715398561535624495238)) (node (lf 1630279) (lf 100062001020972) (lf 1630279) (lf 1630279)) (node (lf 1621361843598295080) (lf 1044957720103157796) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 1543675923) (lf 3178857) (lf 945832895347048460) (lf 1543675923)) (node (lf 4094009357) (lf 981901273039798288) (lf 1062950674914705464) (lf 4094009357)) (node (lf 120410819158163) (lf 7822284278442500816950) (lf 120410819158163) (lf 120410819158163)) (node (lf 7718199347) (lf 1004410481391730744) (lf 7718199347) (lf 7718199347))) (node (node (lf 828750302635278484) (lf 963859940656201752) (lf 8560172037099036901396) (lf 828750302635278484)) (node (lf 65424767508531) (lf 864774697781821464) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120868889) (lf 9298140915524447191126) (lf 8120868889) (lf 8120868889)) (node (lf 68727732084797) (lf 122609640308818) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319055) (lf 107214061436974) (lf 891802893958037540) (lf 1319055)) (node (lf 9224227824150620029098) (lf 8043744272225569259548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 876647) (lf 945860934504169484) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 990889780730806280) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155655) (lf 3326229) (lf 103361878130696) (lf 155655)) (node (lf 4362346513) (lf 1116999922857476160) (lf 801732000922091558) (lf 4362346513)) (node (lf 12685107357) (lf 6862972514117985091624) (lf 12685107357) (lf 12685107357)) (node (lf 1990819) (lf 801722103908155412) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3211591) (lf 6789203536828359393292) (lf 13624254603)) (node (lf 57728185999397) (lf 981877083783626768) (lf 8707746006181656166450) (lf 57728185999397)) (node (lf 50032947060747) (lf 6443073580) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040960235) (lf 1004423674323501094) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3252619) (lf 8117315071340380995604) (lf 1220629)) (node (lf 3154485289) (lf 702645111196188696) (lf 8707854098070271393852) (lf 3154485289)) (node (lf 6241820741) (lf 1116998268757835840) (lf 6241820741) (lf 6241820741)) (node (lf 7986667575) (lf 1004423675799896124) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 1062930883705405460) (lf 14698111115)) (node (lf 35737953558569) (lf 9298122867041077215256) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 122606955347976) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513899808129212) (lf 945832893064773640) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 1062964968028782600) (lf 7158066364012550996100)) (node (lf 24741763391493) (lf 1117009263874179107) (lf 6936777505910978658346) (lf 24741763391493)) (node (lf 1564847) (lf 7896071247040891846696) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 990896931314827284) (lf 15638241445) (lf 15638241445))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 828739305035202572) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 837765192095219728) (lf 8707854092572713254962) (lf 32438747504683)) (node (lf 59928551710733) (lf 136347495694380) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429720636300764741676) (lf 945860936517435434) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14295441557) (lf 107212584452112) (lf 7231925398996240449556) (lf 14295441557)) (node (lf 11289920813158002606098) (lf 83567984345112) (lf 8707809066472044118084) (lf 11289920813158002606098)) (node (lf 120960574963860) (lf 1117009263874179148) (lf 120960574963860) (lf 120960574963860)) (node (lf 8121131113) (lf 1062972120760156228) (lf 8121131113) (lf 8121131113))) (node (node (lf 85837127663781805736230924) (lf 107214597963820) (lf 7453286336677250744356) (lf 85837127663781805736230924)) (node (lf 106115288719529) (lf 954848888547016732) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332555702301) (lf 120959097602056) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 747687700647411720) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3211569) (lf 8117234002149041668108) (lf 13221666949)) (node (lf 88858040197222780681601030) (lf 702645106632753168) (lf 846770196219133994) (lf 88858040197222780681601030)) (node (lf 1630403) (lf 819750793317302316) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1004406082002976804) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301985295) (lf 3375457) (lf 7453376395475658784780) (lf 5301985295)) (node (lf 4094009387) (lf 954868679756480528) (lf 882806689819557944) (lf 4094009387)) (node (lf 50033618231379) (lf 95663954706478) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040960233) (lf 1004418177570586674) (lf 16040960233) (lf 16040960233))) (node (node (lf 14429642887) (lf 878287699444989976) (lf 828743703081713684) (lf 14429642887)) (node (lf 12685090965) (lf 9150368770466037219352) (lf 8707809069770579001418) (lf 12685090965)) (node (lf 999917328870719638) (lf 136347495694414) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599027) (lf 1004423676739420234) (lf 16980599027) (lf 16980599027))) (node (node (lf 6936696433977169445004) (lf 136350381572140) (lf 846766897684250660) (lf 6936696433977169445004)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 860285394758287372) (lf 1826911) (lf 1826911)) (node (lf 17249050817) (lf 846770192460890120) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 6272640659568023879692) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 837755296490422288) (lf 7748461271151486107698) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 102259816349740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712016103) (lf 122606553301028) (lf 16712016103) (lf 16712016103))) (node (node (lf 3422740499) (lf 3309929) (lf 8707908114877520871436) (lf 3422740499)) (node (lf 59927477723173) (lf 981902372551442448) (lf 8117450201319434911804) (lf 59927477723173)) (node (lf 8929206034056162730178) (lf 7822284280641524072506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315699) (lf 945860937456959544) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808427158) (lf 107212585041944) (lf 7748524305053594992660) (lf 101165808427158)) (node (lf 93696104730989123407757334) (lf 963853888912982040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956256280) (lf 1135026961187078234) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 68727329235005) (lf 120959097798748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269903) (lf 878307492667850806) (lf 8707773020082839044132) (lf 1269903)) (node (lf 1548349) (lf 9298140883638609985564) (lf 1548349) (lf 1548349)) (node (lf 942147) (lf 1044912086343737356) (lf 942147) (lf 942147)) (node (lf 3227913) (lf 846777889042399240) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 1044942872669356040) (lf 1106053)) (node (lf 12953329821) (lf 117653516156963) (lf 7231970444888118886438) (lf 12953329821)) (node (lf 16980123837) (lf 9150368779262130241576) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 846758098034458644) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624369291) (lf 3162443) (lf 7748434228663000907788) (lf 13624369291)) (node (lf 7046766601) (lf 95660598984720) (lf 8117459203021131530290) (lf 7046766601)) (node (lf 99740291233316286277107722) (lf 6443089964) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 1062972118746890278) (lf 16040943819) (lf 16040943819))) (node (node (lf 10182981046451145187346) (lf 3375485) (lf 6567806583544469602324) (lf 10182981046451145187346)) (node (lf 3154452497) (lf 6420223625954293252120) (lf 1062952873937961020) (lf 3154452497)) (node (lf 5704818709) (lf 9150539929242110165056) (lf 5704818709) (lf 5704818709)) (node (lf 16712130743) (lf 105015977869372) (lf 16712130743) (lf 16712130743))) (node (node (lf 33537051025421) (lf 878304193193394216) (lf 8117315080136474017828) (lf 33537051025421)) (node (lf 66524279136297) (lf 1116976278525444120) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 122607894986760) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 76973598670856) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483101701) (lf 3162407) (lf 120954064437256) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 117658683703382) (lf 8707664936990316838954) (lf 88255274378863047984037892)) (node (lf 141300197728441) (lf 9298023796645367906344) (lf 141300197728441) (lf 141300197728441)) (node (lf 1062977070777794724) (lf 1062954525352886292) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 81000834017453136398098436) (lf 3178841) (lf 7748479264659274694668) (lf 81000834017453136398098436)) (node (lf 90068884532267570048622626) (lf 95663954444304) (lf 1062947376379822130) (lf 90068884532267570048622626)) (node (lf 59929625468941) (lf 7822239238048180518958) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980484331) (lf 1044957720505810986) (lf 16980484331) (lf 16980484331))) (node (node (lf 7822122132367603810436) (lf 13086588944) (lf 8117369114535909539860) (lf 7822122132367603810436)) (node (lf 16308953267) (lf 981868287690637336) (lf 990899677946413124) (lf 16308953267)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 1004413780866187334) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 105557613084716) (lf 801730901410463780) (lf 103914386186381)) (node (lf 136901614297257) (lf 1134992876326191132) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718556701) (lf 129755190755336) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 846766893925957640) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 6125057699778824273932) (lf 2617319431)) (node (lf 96218610196615) (lf 819738698689216528) (lf 891806192492920874) (lf 96218610196615)) (node (lf 55531042086981) (lf 954858784151683116) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 1004411579561197604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3490145) (lf 891789699818504204) (lf 9346855575561)) (node (lf 24741897609229) (lf 1135012667535654928) (lf 8560199078488010473528) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 963865984212058158) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1941737) (lf 1044940128856637490) (lf 1941737) (lf 1941737))) (node (node (lf 31337759285257) (lf 878297595049787416) (lf 7748479269057321205780) (lf 31337759285257)) (node (lf 103366442500260) (lf 9150404799263056248856) (lf 1044946172009840714) (lf 103366442500260)) (node (lf 6510272597) (lf 9150548947436481200212) (lf 6510272597) (lf 6510272597)) (node (lf 16846315739) (lf 122609103437898) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414155484147122316) (lf 837765199141748782) (lf 8117450188125295378468) (lf 8117414155484147122316)) (node (lf 67623924949035) (lf 981870486714155036) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 860290892316508172) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 1044928579017981960) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061028098951421958) (lf 3350935) (lf 8560036924712169029644) (lf 9740061028098951421958)) (node (lf 22542605918217) (lf 85768349646864) (lf 7231970451485188653106) (lf 22542605918217)) (node (lf 15503777927) (lf 1135009369000722476) (lf 15503777927) (lf 15503777927)) (node (lf 16712016101) (lf 1004400584578973734) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570453523) (lf 3244397) (lf 6567779561946705330196) (lf 5570453523)) (node (lf 1433647) (lf 136347495694352) (lf 7453376421863937851452) (lf 1433647)) (node (lf 8929206034056095482002) (lf 954865381221695546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329415253) (lf 1044940129259290680) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1946378251) (lf 89620667007004) (lf 8117477200926966628372) (lf 1946378251)) (node (lf 101717107859607) (lf 1134990677303197720) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 122606552866852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 127556167565416) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1564823) (lf 864793393975787578) (lf 8560280132286187012132) (lf 1564823)) (node (lf 33539064438813) (lf 783718697226567720) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 1062972117002059788) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 945857082320945160) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1062958370958917640) (lf 1597573)) (node (lf 319523) (lf 13087014988) (lf 8707709970787567370278) (lf 319523)) (node (lf 1564735) (lf 9150404808059149271080) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 882810540257738772) (lf 7852630117) (lf 7852630117))) (node (node (lf 15944059559947) (lf 3457357) (lf 6936804511016068513804) (lf 15944059559947)) (node (lf 128105521160359) (lf 5100634128) (lf 8117477217419641045042) (lf 128105521160359)) (node (lf 119860392116362) (lf 116554675683372) (lf 119860392116362) (lf 119860392116362)) (node (lf 15772246187) (lf 860288695306485802) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268876947) (lf 3539325) (lf 7305676346494193844244) (lf 10268876947)) (node (lf 4362444817) (lf 7822176175558769311768) (lf 8707755023276515573828) (lf 4362444817)) (node (lf 64327672045589) (lf 1116998268757999680) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 909834889686761540) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 107213658619944) (lf 6936741473815424745508) (lf 51129237020685)) (node (lf 66524816023577) (lf 6420223628153316507676) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398294557) (lf 107764957872136) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 846758097832804360) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 6051198665889813790732) (lf 4630618117)) (node (lf 15369314469) (lf 1117010368419266646) (lf 8707691958588081111082) (lf 15369314469)) (node (lf 1153027620231151776) (lf 7896161319033439420456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 860278799299035172) (lf 7047274567) (lf 7047274567))) (node (node (lf 10470137994) (lf 3342681) (lf 846753703544717324) (lf 10470137994)) (node (lf 129205167055019) (lf 100060658843664) (lf 8707709980683172020280) (lf 129205167055019)) (node (lf 12249124504285601103884) (lf 864786791067549742) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960527) (lf 860288695843356722) (lf 7449960527) (lf 7449960527))) (node (node (lf 5838921751) (lf 107215269134352) (lf 6936804515414115024916) (lf 5838921751)) (node (lf 8929061901273685835922) (lf 6715398552731947221016) (lf 8560199086184591867974) (lf 8929061901273685835922)) (node (lf 7986667591) (lf 136347495694412) (lf 7986667591) (lf 7986667591)) (node (lf 140754200477880) (lf 1004423676470984774) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121506840682645) (lf 13086851116) (lf 828752499174735908) (lf 121506840682645)) (node (lf 12416524441) (lf 7084387479601361141788) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 860268902083624972) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 1044925280483049480) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 7231862344203410636812) (lf 11208351879)) (node (lf 127004935774343) (lf 954846689523597328) (lf 990885384295252010) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 1135002771930857516) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196222757368004648) (lf 1004418176631062564) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1140957193) (lf 3195235) (lf 8707773006888699510796) (lf 1140957193)) (node (lf 59926403964941) (lf 136347495530512) (lf 8560280143281303289912) (lf 59926403964941)) (node (lf 120410953392339) (lf 1135002771931267118) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990771) (lf 122607492825138) (lf 1990771) (lf 1990771))) (node (node (lf 3825410057) (lf 89620398833688) (lf 846758101591228436) (lf 3825410057)) (node (lf 103366442385556) (lf 9150422813661565763608) (lf 8707908158857985982556) (lf 103366442385556)) (node (lf 6510272537) (lf 1117009263874277460) (lf 6510272537) (lf 6510272537)) (node (lf 16846119099) (lf 1044957723190165586) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 954858789453594670) (lf 7453376408669798318116) (lf 221199)) (node (lf 103916399583387) (lf 963856087936253980) (lf 103916399583387) (lf 103916399583387)) (node (lf 843877) (lf 891817738975625228) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 882803388063301640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2885787659) (lf 3547567) (lf 6936741460621285212172) (lf 2885787659)) (node (lf 7046766631) (lf 783718697226534928) (lf 8560136024794692288562) (lf 7046766631)) (node (lf 1908935) (lf 963875879145439276) (lf 1908935) (lf 1908935)) (node (lf 1908905) (lf 882810541465698342) (lf 1908905) (lf 1908905))) (node (node (lf 12013707411) (lf 3285391) (lf 7453223277486374420500) (lf 12013707411)) (node (lf 91277957943849737030778894) (lf 6420169582758764707864) (lf 7748542341442337062972) (lf 91277957943849737030778894)) (node (lf 7852433491) (lf 963872581281824826) (lf 7852433491) (lf 7852433491)) (node (lf 13724936103172250681428) (lf 882810542942093372) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 8560235087493820203028) (lf 6107389979)) (node (lf 135801968418967) (lf 1116976278525296664) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510733439131) (lf 122604941836296) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067180221) (lf 738667307118723080) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 107214866743354) (lf 1062939679798427684) (lf 1318945)) (node (lf 68723839311917) (lf 92364077367336) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 1004392886789505044) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 101162854842376) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 990895278289027080) (lf 286725)) (node (lf 2214797329) (lf 963877535526600768) (lf 6936777503711955402790) (lf 2214797329)) (node (lf 12953559227) (lf 92365419544616) (lf 12953559227) (lf 12953559227)) (node (lf 1925315) (lf 1004396185324437524) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3293509) (lf 8560054939110678544396) (lf 9597722763)) (node (lf 2751766537) (lf 92364211552272) (lf 7748515314347014651954) (lf 2751766537)) (node (lf 58829174317131) (lf 116553870311468) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449960523) (lf 945860936248999974) (lf 7449960523) (lf 7449960523))) (node (node (lf 14161240211) (lf 3277173) (lf 738671710534139924) (lf 14161240211)) (node (lf 1071961176664260774) (lf 7822122132363240767512) (lf 8707809062073997606972) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 954868679756578880) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147479) (lf 1004413780195098684) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 89620667432988) (lf 990873289667346452) (lf 12550627475)) (node (lf 9076653869361651826838) (lf 8043744270026546003992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 105014500835336) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606910172) (lf 882782497342062600) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335435) (lf 3522847) (lf 111058459639816) (lf 1335435)) (node (lf 1400995) (lf 136352529055822) (lf 882796794214907942) (lf 1400995)) (node (lf 1581247) (lf 864783492532666408) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 1004413777510744084) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3162451) (lf 8117396131735627300876) (lf 42333143965709)) (node (lf 127555698237606) (lf 6442811408) (lf 8707809056576439468082) (lf 127555698237606)) (node (lf 42336231399437) (lf 119853210615852) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 891817740988891178) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525703317) (lf 3539327) (lf 8707628896098669903892) (lf 117108525703317)) (node (lf 1466419) (lf 819738698689380376) (lf 8707773037675025088580) (lf 1466419)) (node (lf 121510330671253) (lf 963886874261880908) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926621122665) (lf 1004423676336767044) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736280084) (lf 1135014319756378152) (lf 6789203550022498926628) (lf 85837127663781805736280084)) (node (lf 12416639145) (lf 9297915703657241051164) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057749) (lf 122609103093768) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 1044916484389896200) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074117765) (lf 3309867) (lf 7231790286609372577804) (lf 11074117765)) (node (lf 30239321546759) (lf 136352529055840) (lf 8117414162626811232298) (lf 30239321546759)) (node (lf 614467) (lf 1116985074618466344) (lf 614467) (lf 614467)) (node (lf 16577798375) (lf 860288694903832612) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301739535) (lf 3490139) (lf 8560172032700990390284) (lf 5301739535)) (node (lf 1053944578863022218) (lf 102261024309264) (lf 8117450199120411656248) (lf 1053944578863022218)) (node (lf 12322920488879339945998) (lf 9298023799943902789678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1958063) (lf 1004411580500721714) (lf 1958063) (lf 1958063))) (node (node (lf 12282159251) (lf 136352529055760) (lf 8117396136133673811988) (lf 12282159251)) (node (lf 12685041813) (lf 7895990173451506008088) (lf 1044943972986585158) (lf 12685041813)) (node (lf 135804116164759) (lf 981902372551442510) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615707) (lf 122608835002438) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 10939531308) (lf 8117414159328276348964) (lf 121506572181645)) (node (lf 136902151184537) (lf 864776895462899740) (lf 136902151184537) (lf 136902151184537)) (node (lf 138553297944732) (lf 1004393985764278284) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 1044926379994693640) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 891803995751956615) (lf 3359035) (lf 8560027917512914272268) (lf 891803995751956615)) (node (lf 8486322024707362447522) (lf 756690501989793808) (lf 7231952437086679138354) (lf 8486322024707362447522)) (node (lf 47834057990151) (lf 1116992771199516716) (lf 47834057990151) (lf 47834057990151)) (node (lf 16712016103) (lf 1062954526426628132) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 3211625) (lf 8560280119092047478796) (lf 1812111379)) (node (lf 7315365933) (lf 116554675683344) (lf 7305793462074738245692) (lf 7315365933)) (node (lf 133605361377491) (lf 9150449851752004452406) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 891817741928415288) (lf 16577880275) (lf 16577880275))) (node (node (lf 87971199107220) (lf 963877532842246168) (lf 8707745989688981749780) (lf 87971199107220)) (node (lf 30239992635415) (lf 9150449835259330035736) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967193) (lf 1117010363385905238) (lf 8120967193) (lf 8120967193)) (node (lf 70926889558077) (lf 1044956072647655516) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1564833) (lf 1116988376039227438) (lf 7748542328248197529636) (lf 1564833)) (node (lf 9224227824150620029082) (lf 963856088607408156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942183) (lf 1004418175020449804) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 1044932977064558600) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 909834881834975240) (lf 286727)) (node (lf 6509830161) (lf 1135012670153392192) (lf 6936804525309719674918) (lf 6509830161)) (node (lf 16980091067) (lf 7084333443002902364200) (lf 16980091067) (lf 16980091067)) (node (lf 1597603) (lf 1004400583371014164) (lf 1597603) (lf 1597603))) (node (node (lf 11476787339) (lf 3260743) (lf 6936777489418304241676) (lf 11476787339)) (node (lf 57727112224777) (lf 92365419511824) (lf 882803391284674610) (lf 57727112224777)) (node (lf 58829979639883) (lf 136347495530540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846266603) (lf 1044940128051331110) (lf 16846266603) (lf 16846266603))) (node (node (lf 46731190542357) (lf 3449251) (lf 8560036929110215540756) (lf 46731190542357)) (node (lf 4362461229) (lf 9150287705672744402968) (lf 990895279899902012) (lf 4362461229)) (node (lf 7852499029) (lf 1135012667535753280) (lf 7852499029) (lf 7852499029)) (node (lf 16712130803) (lf 1044940129527726140) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 92369915838504) (lf 6789149506826970382372) (lf 14698373275)) (node (lf 35737953558553) (lf 981868288093667352) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 105015306240008) (lf 1810525) (lf 1810525)) (node (lf 1139548160517701820) (lf 990868890009567240) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1089541) (lf 3260709) (lf 115456506216456) (lf 1089541)) (node (lf 55528357437477) (lf 1117009268907638868) (lf 7231925411090868355114) (lf 55528357437477)) (node (lf 1581121) (lf 8043645199630836695080) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 1004423673115541524) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3293523) (lf 7231970430594467725324) (lf 81000834017446539126980612)) (node (lf 32438613270539) (lf 864786790262095888) (lf 990889782341763122) (lf 32438613270539)) (node (lf 59929625468997) (lf 138546787385388) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429788191944845393964) (lf 1004418177033715754) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10537312389) (lf 89620666875920) (lf 7305712375291212873748) (lf 10537312389)) (node (lf 11289920815357025861650) (lf 83568118562840) (lf 945863681672626244) (lf 11289920815357025861650)) (node (lf 117112082825364) (lf 1135023662652096588) (lf 117112082825364) (lf 117112082825364)) (node (lf 66528306077753) (lf 107764958265412) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 102265520603180) (lf 7748434241857140441124) (lf 86322065875085)) (node (lf 106115288719513) (lf 963856087935975452) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725987057693) (lf 122610311200776) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 765702099425329160) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13221798021) (lf 3244337) (lf 8559955859918876213260) (lf 13221798021)) (node (lf 88859811120685952419553314) (lf 756688302966505488) (lf 7453367404769078444074) (lf 88859811120685952419553314)) (node (lf 1663171) (lf 837765192095219756) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 882810541331480612) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222795) (lf 3408225) (lf 8117459182130410602508) (lf 11745222795)) (node (lf 3020251149) (lf 963875879145439248) (lf 8560181064089500958776) (lf 3020251149)) (node (lf 63228026200147) (lf 1116988373153202222) (lf 63228026200147) (lf 63228026200147)) (node (lf 1958125) (lf 990896933328093234) (lf 1958125) (lf 1958125))) (node (node (lf 14429905047) (lf 89620398571544) (lf 7231970434992514236436) (lf 14429905047)) (node (lf 12416491669) (lf 9297942723055982067736) (lf 8560280153176907939914) (lf 12416491669)) (node (lf 1108007568553951382) (lf 1135043453861691470) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599019) (lf 1044957722653294666) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117288054694580748428) (lf 136347495456812) (lf 7305793448880598712356) (lf 8117288054694580748428)) (node (lf 33539064487979) (lf 9298023790048298139676) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1004400582834143244) (lf 794719) (lf 794719)) (node (lf 2105593) (lf 882798990016725000) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9739988966106397196292) (lf 3178813) (lf 6789149493632830849036) (lf 9739988966106397196292)) (node (lf 1384489) (lf 864776894657298448) (lf 8117396152626348228658) (lf 1384489)) (node (lf 12027736550504384708614) (lf 954865381221548076) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257833) (lf 860280998456541222) (lf 15638257833) (lf 15638257833))) (node (node (lf 5570224147) (lf 3342697) (lf 1044912087149379596) (lf 5570224147)) (node (lf 59926403915789) (lf 117654187327504) (lf 8560172059089269456956) (lf 59926403915789)) (node (lf 8043744303020015894674) (lf 864793389479493690) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16309182643) (lf 1004418177973239864) (lf 16309182643) (lf 16309182643))) (node (node (lf 101165808427156) (lf 1116982327987077144) (lf 8560181044298291658772) (lf 101165808427156)) (node (lf 93696104730988573316399126) (lf 981868287690899480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 9298276025712291807322) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 122610311397468) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564827) (lf 963877534855512118) (lf 8117513238520078680100) (lf 1564827)) (node (lf 35738222026797) (lf 1116978477548699676) (lf 35738222026797) (lf 35738222026797)) (node (lf 942115) (lf 1044940126306500620) (lf 942115) (lf 942115)) (node (lf 3260681) (lf 882806686598234120) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 1062957271447273480) (lf 1138821)) (node (lf 12953329817) (lf 117653516156995) (lf 7305757421183091310630) (lf 12953329817)) (node (lf 139101174472861) (lf 9297942731852075089960) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 860290892853379092) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624500363) (lf 3244363) (lf 8560090967907697573900) (lf 13624500363)) (node (lf 57728185999369) (lf 100059182366736) (lf 8560181060790966075442) (lf 57728185999369)) (node (lf 99740291233317385788735498) (lf 138546787237932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 105014501474342) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981044251920580612) (lf 3391869) (lf 6789167512429386874900) (lf 10182981044251920580612)) (node (lf 4362461201) (lf 6715371531134182948888) (lf 7453376426261984362564) (lf 4362461201)) (node (lf 7852433429) (lf 9298113881832055013440) (lf 7852433429) (lf 7852433429)) (node (lf 16577880279) (lf 122608163913788) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 864783491727163427) (lf 8560036937906308562980) (lf 18143888187405)) (node (lf 66524279136281) (lf 1134990677303361560) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555816989) (lf 105015977410568) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 738671705165299720) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 1062977062656868360) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 117660831187030) (lf 6936804527508742930474) (lf 10773348921001831055364)) (node (lf 869299194305118368) (lf 92365419806760) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 1062972117538930708) (lf 1892455) (lf 1892455))) (node (node (lf 85771370446980) (lf 3211609) (lf 8117414146134136815628) (lf 85771370446980)) (node (lf 90068884478223274941366282) (lf 1116988373152940048) (lf 7231970454783723536440) (lf 90068884478223274941366282)) (node (lf 12249124504285601153092) (lf 819750796135940142) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16980484325) (lf 1062954526829281322) (lf 16980484325) (lf 16980484325))) (node (node (lf 1237015) (lf 95668450738192) (lf 8560090972305744085012) (lf 1237015)) (node (lf 12550824083) (lf 83569326522392) (lf 8707908145663846449220) (lf 12550824083)) (node (lf 5839151175) (lf 119853210615884) (lf 5839151175) (lf 5839151175)) (node (lf 141303956185273) (lf 945864786217418822) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572230797) (lf 107215269134380) (lf 6936804524210208047140) (lf 121506572230797)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 68725718491165) (lf 129757338238984) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 882795691481792520) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 6272631652368769122316) (lf 4764803079)) (node (lf 127005338443943) (lf 837753097467133968) (lf 8707773023381373927466) (lf 127005338443943)) (node (lf 11953868503918561476612) (lf 981880382318559276) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1908841) (lf 909832139095752740) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3514795) (lf 7748542315054057996300) (lf 1140973581)) (node (lf 59926403964965) (lf 116553870311440) (lf 8707773031077955321912) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 9150566940944269787182) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2105581) (lf 1044957721042681906) (lf 2105581) (lf 2105581))) (node (node (lf 1677893641) (lf 878301993096364056) (lf 8117414150532183326740) (lf 1677893641)) (node (lf 103366442500244) (lf 7084387477402337886232) (lf 1062960570519355466) (lf 103366442500244)) (node (lf 8120885333) (lf 981901273442500692) (lf 8120885333) (lf 8120885333)) (node (lf 16846315707) (lf 990907379560972370) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615890572) (lf 864786796906020910) (lf 8560172045895129923620) (lf 8117414157133615890572)) (node (lf 94905178124558541550665754) (lf 85768350040092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 1004406080392364044) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 1062942977795899400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098951421956) (lf 3375425) (lf 8707610877302113878028) (lf 9740061028098951421956)) (node (lf 57727112241189) (lf 1116978477548142608) (lf 7305757427780161077298) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 105558217064492) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136904835899561) (lf 860288695038050342) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82814444134824463330082835) (lf 3260781) (lf 6789140490831622602772) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 138546787385360) (lf 8560181066288524214332) (lf 3154468903)) (node (lf 1744981) (lf 1116994970222952506) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1062954527768805432) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3959660571) (lf 783715955829489692) (lf 8560199058696801173524) (lf 3959660571)) (node (lf 135802102669479) (lf 954846689524039704) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 105014501302310) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 127558315049064) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1826967) (lf 878307492936286266) (lf 8707854084876131860516) (lf 1826967)) (node (lf 68723570860077) (lf 819747494782402600) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 105012756643852) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 990893079265738760) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 108859436351496) (lf 1138823)) (node (lf 352291) (lf 136352529055820) (lf 846767997195878438) (lf 352291)) (node (lf 532543) (lf 7084387486198430908456) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1004410478975811604) (lf 7315693637) (lf 7315693637))) (node (node (lf 42332338626571) (lf 3359055) (lf 7231952416195958210572) (lf 42332338626571)) (node (lf 128105521160357) (lf 5234851856) (lf 8560199075189475590194) (lf 128105521160357)) (node (lf 128656485138570) (lf 1117009263874179116) (lf 128656485138570) (lf 128656485138570)) (node (lf 9224444023324234301610) (lf 860290894329774122) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 3359103) (lf 7453250299084138692628) (lf 117108257235091)) (node (lf 4362412049) (lf 7895963151853741735960) (lf 891820486144081988) (lf 4362412049)) (node (lf 64327135043605) (lf 1135012667535917120) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1004413780731969604) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 954870334661230632) (lf 7231889378995314442276) (lf 51131384569877)) (node (lf 66524279021593) (lf 6862945485923151052828) (lf 66524279021593) (lf 66524279021593)) (node (lf 68725718605901) (lf 122608700391432) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 882786895388639240) (lf 2105591) (lf 2105591)))) (node (node (node (lf 2483200005) (lf 3162411) (lf 6272559594774731063308) (lf 2483200005)) (node (lf 15369281669) (lf 1135024766928781398) (lf 7231970447087142141994) (lf 15369281669)) (node (lf 1153027620231119008) (lf 954855486422417448) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1004393987374891044) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3359067) (lf 7305793435686459179020) (lf 85771370446980)) (node (lf 129204361715851) (lf 100062001020944) (lf 846777892800528440) (lf 129204361715851)) (node (lf 61028197556295) (lf 7822284274044454305838) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893331) (lf 116561319460880) (lf 7231952420594004721684) (lf 10268893331)) (node (lf 12685090995) (lf 6862972505321892069400) (lf 8707773038774536716358) (lf 12685090995)) (node (lf 5839052823) (lf 138546787385420) (lf 5839052823) (lf 5839052823)) (node (lf 136905708339384) (lf 1044943978019749958) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 103914654638221) (lf 13086867500) (lf 7231970443788607258660) (lf 103914654638221)) (node (lf 16711622825) (lf 7822257242551085383708) (lf 16711622825) (lf 16711622825)) (node (lf 139103053717661) (lf 1004384090159480844) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067553) (lf 1062939679260966920) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 7305649320498383061004) (lf 13355835527)) (node (lf 100617059360903) (lf 963853888912556048) (lf 8707908131370195288106) (lf 100617059360903)) (node (lf 15369674949) (lf 864791188308672556) (lf 15369674949) (lf 15369674949)) (node (lf 1621353597059760168) (lf 990896932388569124) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 2214731785) (lf 3260771) (lf 909804098328018956) (lf 2214731785)) (node (lf 4094009381) (lf 138546787221520) (lf 8707854095871248138296) (lf 4094009381)) (node (lf 133605092925651) (lf 9298276001523035996206) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 860290895269298232) (lf 7852679251) (lf 7852679251))) (node (node (lf 84626873552489231146975240) (lf 107212584878104) (lf 7453367392674450538516) (lf 84626873552489231146975240)) (node (lf 1499191) (lf 9297996766251510611992) (lf 1044956067614490716) (lf 1499191)) (node (lf 8120885273) (lf 1135023662652194900) (lf 8120885273) (lf 8120885273)) (node (lf 9298289549712696230074) (lf 1062972121699680338) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664369572614215221262) (lf 954858784151855150) (lf 7748524313849688014884) (lf 86441664369572614215221262)) (node (lf 138001394393259) (lf 1116978477548552220) (lf 138001394393259) (lf 138001394393259)) (node (lf 876645) (lf 1004411577950584844) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 891810587452260360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3178821) (lf 7231889365801174908940) (lf 5033271307)) (node (lf 31338833174537) (lf 819747494782369808) (lf 8707709977384637136946) (lf 31338833174537)) (node (lf 1908933) (lf 981890277923356716) (lf 1908933) (lf 1908933)) (node (lf 16712016041) (lf 1004410480183771174) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161191059) (lf 3482023) (lf 7748371182666264117268) (lf 14161191059)) (node (lf 96218744414351) (lf 6862891440528599253016) (lf 8117477222917199183932) (lf 96218744414351)) (node (lf 5704933397) (lf 9150566947541339553850) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 1004410481660166204) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10537361555) (lf 878307490923020316) (lf 8707809040083765051412) (lf 10537361555)) (node (lf 135801968320663) (lf 7896161310237346398232) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139083) (lf 105013292728328) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 765688905285599240) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830105) (lf 1116999922454822970) (lf 6936741474914936373286) (lf 2214830105)) (node (lf 68723839311901) (lf 92364211585064) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 860278798225293332) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 882808885621522440) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p38801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x437aa28c63328a152be0b7887ea95b45a427f932ea92f110c020811728a6116a278c6ef09e1307660e9496a9571144225852ea43348645e68bc307de2ecaa54c5d90e3611c42a854a79c763d942848f3089e3042427854a5a94a2fbc2d28bd8a94b16a42d98d3ca9472d9c5ae83ef167152863e5941929221842a4fca0d07e227faa47c44f0d3a184290cd48f19060fc46395073a21a41cc0cd9218a93b1804011826a87cf10a41f3549b83c2339e0f58164983b339c1cc838f1839339e619839319cd52660278462a92f2d54591838d16cd525607f84f2a9270cf401682bb03160fa2276c5d70bb213b2a48c6510c9a1ee2196c2210659523e1fa83fb19e147be22880ff09e144063a983e6a1ff47bc87f8501220147be28d850923dd52366868bd907e233daa45c685043e0b6c9f854198f965062a44c45109e1521e31880c0a90b18f402b866100e6520e47687f191961fc2a40c2250c92099aa3fc427042e105421d43e988520fa2a3ec4290ea60fa2a3dc69d012e0b1a185c42d061551e62138215086d4226844907d05a242ea844c2e7059a42229c0c2e5270151de30c86608d971b2c3648610a8eb14dc2b544578886115aa39c21f00fa0ae2a37cb0f14c6029459c546d82ba055c82150c5a8da51bc86284a521d151bea36946f09464322a38c61908b551be254946da1ba436425790c0a8d73f2c0ab9116a8d31e9c3ce8740a8cf05142a754658956129c9995463807a5172a30c1e103d6059aa2fc21f010a0ae2a2ec61f08b9221e4658886a8b707840f5816ca8b303ac01f850b27aa515e9e881169017232c4055455888612c40ce93dd282a514e444880d90ea2032a28c04f01814e263299388882f105c3e6843ca89f1f04219540b8c3a00d4a05544d8c3a1dac358544b8c421a1410f807d27c60adca24d3af1051511e370851701d2045c196944582de200aa21d4270f921ee239bc44d0bb211da39ac7350e6e1ee2a20c1570a2e045a429c085056d05be488885282d705ac0f1816ea87f042427a436b88460daaa1ec7eb110150ee31680c0a87300dc22c5437889a017c23b54358c5a50ce02380c0a863023424e542f830a060424e41a58b9e176c0d2942d919e205648c8814a857085ca14c14502d9509e3a7874d0c2109062cb8c8a8183088c12040bd817a005c0604269844a09a2a12c08d093d4e261129388887f109c3e883b1087d508e213843ea84305e42bb541f811a1282a0ec87b11ab235c46a541b808a03e401643af8286085c1d7816ca8331b0c3dc54178bae10a43ae87b883af19b439c41d583aa07840eb53f18be24fc435854158a3e03a408c42378c3608daa09c64300b611baa08c235281f01c4a06c82b0fd7244c3f5540b843650261768238a80f15bca02c7610b91500e10d8829046d500626585288e871d4c3dc473f8e861e7c39f53ff839602fa9fec7cb0f0d4fee10d8236a7f323d441653f7851e08d29fac769096a1ac29f9c289059608d29f8c8f11222236a9f1c21b00764f8a9f7c6830d594fb610d82d304714fae05b81af037607ea9f4c45927cf1ac49f2c88311eb243447a53df8ed61c0241fd3df107d1f7e3ef89070e014f8e1778238a7c31c7c0a78384912b22549efc91110fd4f7631180410a3e11729edc60b0bee118a9ecc6d30d9a1ee29ebc50b01d604629eac62504714f4e38f814f0a9d4f46417880991fa20229e7c19d096a02d29e6c1e503c60c2c3d78386a7971a4c3088029058d4f26363830aa78f1d442c453c5a78a0b8c1708f92a78b3df41748fbea787022c05b53c18e62143c2b647e3889e1f8a359c649053a0dd4030826a8d5f1acc2ef86aea77f1a0c25486b08fc71a7404b849e8fb7185c3f587f10fb61f8c48188ed0dfe179c33053bd868a44ea9dbc75b07c903ee0038005276d03e607d80f903f54eee2a48720a763214c4888900906b4ec441a4791885a0c223c7c78f0f3a1e429dcc8e50cc14ede370832ca76b050c1d481649123232c44853a1a74220fa445c91111291f5e3eb888aa74f001c00293a6a767222c9d8c91111c9227647f889ca75f244441f53ad912219843f188ec90cb05140fd47e78fce2192927c6850d06493a456c7df11594eae31e846ca7531984473c7db11cd4e9e1e786e1065d4e9623c90d0911b1f6c44653a38e5a41aa42ac72d0cc120de41b891310a94e8648888f0a73f244c41b4305885a0c129cec837122621029c9d39320ba18ac833539b922220d29ccc62d0c664c929cbc8571087243442153958c7e19829c9c62d0c66431a3ffc8d311fe1ffa9c8c149029a00b29c7c14b028e00b209fc141027e00b221ec42708794e363a881850b114e2e35380a909754e26032826aa70f102410a843c922b219c4908914a70b0b8c17082cb21114e0e11282ff058147f68fe82e920d54e0617482cf24954dfe2b185610aaa2e2a9bed0a701ba3fda969c1e303d6074a961d2c3258e129c96952c3895612c4961537b96e634f42ae8d34a5af4dec96b84b325854dee25684a725954de630b872f0df14dde0f281ed03a508d610d8234a6eb08942ff833b04d94dce399815d16e54dc63d2879d03060f9a9b7c05d00c207ea9b6d36d0ac2155c6b0536d9ad615546b1536b8092118a9b4d36726d200c401a903ca6d34d9c7cb803b1ef54d9e0198039007e3df29b2c2110865) (ReplayFast.packedGroup 6 0x1b24163551990662222a8bc1f302c954563a584850aed544e06684c8aa231d742c643c3842e0f0ca1154158b1a162c26e85ca8e171d240bb84210b5e1efc10285cf119a233c433881511fa0f641eb81a703521dd43b9941500fa1a1437080e9014e1ab447893af02de209c15b832d0e161afc46e550f82860e12a86c0450171542e40a881e923b1dd440dc81b123954260be8576aa0f07940f98166aa0b1efc2d586a728c7518c2ed55038c9209a2a80c1850b1553fe9fc86b0a9fb063c3ae858aa83b50742ed54fb82ee06a243ec7c710f953e604680bea9ef06a4a1685daa9e31d442c554ad8faa21fa407c815101d528635c94e490fb0e6443e54938d8e1e42a38c7470ae951960f9816ca8c71dd447e88cea8bb1f944665459842a508aa2ac7e11045513e10b9422a897077c46f54478c46538aa20c747122550e602094e2a8431b1c183541990da2362a0ac7730c3a1dd29fac22529414fce1149492860710b418153eb808a4faa9f4c44327d10c261128308a7db0894a7853d58442511a0d2c20503494f3e8b094aca79b00cca2053cb80724f3a9dec22727954eae31293dea6cb18749fa4c1d895a51925a9c4b328c5249e01b94708e9f1d3ca0c492596a6307220fc41f289d248e10d94589243110ca2e491f85de512a48cc4432871245e020945490a71a2c42949138ba25082488c1e72799243622293aa920f00fc9ea48ff8c4a4fb211bc21b046d235e020941483af1c440eb48cb8c364fca463c351277908c610d8230856b087c15a42b9843e0ae215bc21f056d125e22384968bb7173c2ed4469888a11a2237c44508dd0db6211836c849f08741274251843a0942126c21d0499124e223849286df108c1b7436988460da217ec42505f908ce10d82328473086c11c432f84420cba43ec41f26c910ce20f843288b3110c22c445d8886117226cc44909b111ae222846a88db111423644d58892135226bc44909ad15ce2e885728aef17442bb44c78baa131a40ec87d103921b643e886c90c321f443041df91ae077a40cc8d7103121d646b88c6802721d4009485190ea2142419c87510651ff643a87fc8fe721d43f947e191961f8245dc8cb11751fee46587fa915f232c45748a391fe228a07bc91901ed23f648c891691832464460489b9232226a434c91910d1212648c884891bb248446e47e592421f9245fc921117d227e490889e90cf2484433485b9242216a471c8fd120d22e647e88b890e323f4438486391fa218a44bc90d112d213e486884e8fef24343fb48b7922622da426c9131099209e48888268fab24443ea48a79222229a3cdc9270f352386491879a91bf24943cd48dd923e1e6a2f8c8df0be1236e46e85f0904f236c2f8482591c617c2411c8e10be1077e41281de9043208c0ef481d904e077a400c82103bd1f9640e81de81ef200407b40138fca004a3f0c7e100251f763ee80128fb31f6400947d58faa004aa04c21b0c3a5022a7ac04d0a4e118a1ebc42107ad0f6621083d88aeb17442ba45418ba61502262c5d50989130e2ea84c2899317542644491888e124224ac4470929136e22484daa9a7112ca6953c78bae4f1aa61c29b298552ee21494baa6d7112c9b5549988965262a33c5d928cd523e113948ea20310a4880549588a25252a3fc3b928fd517e345945ea85f113ca175431889e50c2a1fc6ef287d507e227941ea7bb110c9ee53e38c424f8aa12c44f2849504e2229412a7b701249ed53c9885a4f229dbc429276d4e362de938c860f10b418342c1844e0b02162c22705890b0e11382c2a9e7113c9b545858bae1612231c44b08c51276227849c8937113c24d438388560e0a1c3c42b070d0e26215838887d710a41f543e588520f921f1c42907c509ae112826a84cf0894133426d844a09b2163c227058d4e0e047938289eb114427a44ef88a213ba132c22504c9154e2ec85528aa317642a8454f8bb2153a1c0c42b07010e162158384a70f10a49c3433d84520cf2164c227059111de2268476893f113c24f44a1889e1282279c45109e5152e2ec854a8a9b17642a64439884e10e221dc427087510de21384368b1b175c2c645898bae16222c3c5d70b0d162e2eb858aa99b1134a66549d8c6250ca276c45109d951ee113947a8c1f183ca4e4417842a105a9e9c5d927a54f8621593e08d670894359490f81d20cb4a2281189023243c408430984ca09ac3268308a9e34e2413586490901207e40f81dea9df010422d54ed823253aea29845a90bb243c42e54e9a7620cb2a73d4df0dfd539636386daa9c71bfca70c45b29bf221c48454dd81d2525aa6dc2150879536610b843ca9af202c48454d58ca2192439d54d38c5e118aa68c6b50d6e18429e3c18d278d533e032848086071ee418181faa99b01943298476a99708a43a9874d0679532606880cf0059116e221845aa98f00742fc80c0a2c313f428b851322c113c622884f0a98b0514a5454c384461924a1d801504d5530610183f1297f05dc0d354bd840a23640d3881b90fa206aa5dc75307c943fe87f91d321f614148ea54b98ac2155c62154b78aca15842ab8b88a96b1b143618610983310ac0a1838096a72d4c60c8b1907222c5a60cc39d072e30625a9c39f072a0e6c5a954b3a96652d40cf81a11ef552d67d2819b1f1d52ce7ce8f85033a401aa58c4a50966)) (q (ReplayFast.packedGroup 6 0x2eac1ea83d306ca06ac40996150c4a086c395839511ba08cc35f95b6a9ff0b6471e94ff2c3258961658e6ea9ff53fca51834d0f4a1ecc21396158e7a320aa7fd4a31d2e0d343988e76a9470b6471e8429085639ec67194a31ce60d0c07e8e771d2e0cf431286dd29fe585411c882f11c6586e39886feac2b0b6471e9613806a361aa7fc429085603f419e86ef1d0e13f474b4b4dac060b6471e93e3169a53fab01c6852c0639baa51d4a31d2639ec67187ad0f4a109c74b87890ed63212b03c8f50d55528ea518e7aabcf0b6471e82390c4a3a5aa51cce30852109c63496192bcd338e16c8e3d05da0b4cb0d4b4d896a12cc7458e7d0c56581a16cc429084e0b64af88e6f169a58946ff834906a239cc73d83cf059a31a25a6cb4d1b0e585473b84311cf60d141a896131ce637fc74b80332c4658425a6c2d92be239bcb0a8e7708521e9421587b3084e3a3c5a68dff06920d4474b873b1ce639ec3979219079e338c0928cf1071e528a5a6c10d1d1e0b64af88e6f2c2a39dc0fa84290f4a079c3d9842d1d2e1cec3978d8702ca05545a68b39055a2d72b0fc429085a109cb0f5625821a0b64af88e6f2c2a39dc0fa842903ce10b42138d8702ca0554b0fcb5716820ab459555f1885210b4aff42d9abe20b641a88dff1b8a585473b81f503ce109c6c3816502aa037452c55f1abe2371416c83511bfe00e474b83451ce6585473b96132c2218747499619059e39bab09ce9706a2145c6ff55f185b20d4474b96151cee07d40f395f12c263a3c397961f02ca2ce2b09c2d92be258946e283511bfe00e474b83451ce6585473b96232c2558961a896151cee07d40f3842b084e320c62f839702ca2caab11ce970c4611fc73e562182aa2942af8d6152be10b6673d8dc505b2585473b84271b0e10c406e8a9a85b30bc416c961aac3f10ac213961d99060e3c633561583ce07bc1a5834f1cf637fcb0a8dc5039a066c6c382e501ba29a2b0dce932c3239bab0ac34f1bfe0d04739834b1cf610a4b0a83bd053e361cb0b96191cde0b341e7815716515866214842d2a45585e3db87a50db5585602387b70f4a50eca4e86daac27145cb08c6e101d2583c196885902de202c4808117073a1bfab07c391071e582ab06d4d7022d582e08b94d70dfd58264048110ac0f12cca7a8e7cac0b01f40595603885210b434086830592025c7415601879e1a14a3955ff81160b029e8c11727a208daafec63d2bf7015c23755f9807e045c9e893faabef18f4a3b55f58dca57ce07a84d8abe31e943d9873cabdf08e4af6c6ff2bd7238c41755e99d260bbc6e255e7879e39baaf2c6e10dfd578e3d287b30e715786210874911b9577e42d8876abbb546411a55db844e089418355d98fa60f0a376c7cf0cf61b6a374c6ed0dd11dd63a48774abaf00fc11855d5814e08040d455d3819a54faae8c8ad0be1573e3cf87af0db5554e3e181a492371dc4aa9891a83b3235443a85db03b215daae6c217086d572e01a828b0c4a572603995c7a81a4feaae2c7c90e79570e0bb874907ad570638e8388ab7f1efc2ca85daab7b1c3409e836cab5f0f14ad746c986161b243d09386ab7710041569526ab73472c143900aab6f20cc41255b5a06e0a1c8fc55b38c4e116aad8c3bb2b5f1f44a11491d87f22472ad6c5951a7156aead58295050e46e2ad5cff905123ecaad4c74928c5569e9c7802d06660e12a0dc08b044e506aad2cffb02ae452aad1c047055156861cb81390e120db2acfc2e905c6419aacec2e905c64162acdd0ab05c246eaaccd1f905c243b2acbd59725c61cc49b155978e5a1ccc9724d538abe15946a9436991a221741b45595829e154a9a8c595162105fe0bf81cca647431460e932309664d42083c56726f5040e083810303f5564e3a49504ab2316ac2d6859317d9563e26e854aab1b56342d585af160556365ba85ad1621562e09881ccab1316ac2d685a517c5561e69e8b710aca34aaac2c429030607eaac1c18307d155260938166aa13022c40bc69305892046208954883471d2ca84412b81a2097c185411f823e04ac01640d989ba153a06bc1770842080406c81a301ae0374400881102bd036640b881310221f9406c815eab031a6c163557f8c6653d2a95c2052a5555f63a38774aaf755ac0d34befaaf62fbc2db8d3caaf716bc2d58bd8aaf3228c4695577829e15423cdc8610f3555d606380c5199d518e3df9462aae75324185458788a2113c2c35571903a229267fc7490e8e33faab7c3ad284655b63cf87a12ac955ae40c886a923b05dc3a4891d0351542ea8581a6aad301149e143d987b215dc43a886aaacf239c46d556584a60c2c0f98386aac713749e95561815e557e3fe8888aabb239c440555b8092534aa9ec4292a79556646088ceaaaf206443d5555aa32116aaa9c8d50bb554960bb9524aaa305fc0c0802caa9f090c153554d828a1542a92c3f92a49552e46088a0aa93060ca3e554781661ac4aa2c7fd11f5550e38b87b8aa831214a9fc6c1098d54f63ab83e70dd31ba43dc553b842a54e63e9843caa6f1984a9ac8e7105554ce01e80b2aa631d6c1f4552f842605b2a96c2012a560fe4385552b8b5e1efc2ed55298f520fa2a93c1772a4b1d241ec55238d260b0a432c5d910c9548647e8878aa3f049c0b5551d89ba519aa8dc013112611ba364c3050616) (q (ReplayFast.packedGroup 6 0x38e4050c6170e5a521204fc7b3035639f40fa85510f4a079c215842702ce027c6d08db1014205646c98e9302b2364c73e8da10c7a00e413782991b06186c17082351056239c330872d1b7102866d881e703ea059c01c809b0f4a1ecc050819d1b5a14846dc87391b521cb429b8b8a814336c40f381f502ce1e940f787b3014236a429081cf1b721ce474b40a189ee03ac0898805116e36e43969474813f079c0fa8167007206ac27b80a102ae027c13785e300ae01cc3f487ef275e1f5c40481d70bda039c072811b083a065c0cd80a701563a9c52a82fd121a398c76a83451e1d0bf62ea80cd0d823aa4410884b10be21ac45182fd06de54fc3cb83d728bd29562158a549d93398c14c8ef49d53175406681de9d4f10b452945ed8072045a0ebc03903ad178e73e87a50f663cfc72982990e823b9c39980dd14c5075e07480730fde202408b409f9cfa10a4215842d04ca099c029801f004217f42ff82c9067a055c01c84f7013e3cfc7538ec5043e01f407481171006202c3ea89090bc617b4b018f44813f055c01c84f7088a075c11080e9022e200c40287d50fd6027c03741d7888a18dc01c8ed51d36087c03e81d71d9614dc075951a83af026c3d281e703de14840e78ecf03ae3b6c0ce8e978e5a2c3a6e4ca5507222962050ce7d085610b46e4826704da09bc02980a102ae00e403987eb105608da050c0391e7e055c05080730bba571a6e4c1f50f4a079c21587b3084e18dc6e48f3f02ce0284137828b1dea3a4e39c83ca8143055c02b8445007213dc03987e90fae11bc29b8f5b07aa028476a4dc98bfe00e427b828f1b923a4c41882369d27015c01c8e8f8fe23a2e0ab80729b930a3c214842b02ae3724762833d01c64f426e4c0e927a135ee37096028143086c07480a1046e4fec3128f74814320a441887d51016028408c466f9cfa10a4215842d2932118c00a8017003200bc026804904ca09b413785fd0bfe18dc33782c9093e35ea6d2c8af106135ee214842b067a07d43d98d7b1b4a111c03f8e8f1d16372479f8ea71ca63b1430d821f0d160b5411a85511052522441386e51e6d3a2e223842908560cf40fa87b31b06362c6d88d8f04361a2c16a861b0aa208d4a4488291d1636a2747c447085210ac19e81f50f6638c46fd8e031c16186c10d868b05aa154411a9489105238a4745c6e5104d372602b842908560cf46e48e411c86087c07487d502ae1fa40394dc980ae10a4215833d043637243eb87d508de03ac0748e838a6a52247654dc98fd220a403880a92bad36967128f331d52369472b8ec9088a087c16a807d00ae03a474195d69af737bc6de8ddd1b9a37846bd8dc11b92111411080e900ae021411b8e838fc220c273ec42b085a39ee329806504d939ce7398e778e661cc47ba4e739dea1cb477c4e6f807e05549e84e3d8cf21ce26ffcf6d085610b43968dff1ece0a74a404dff9eda1cc47784dc5885610b45a6c49b093a248e2fe8365803e09b216cc691283d06ae0d58e7d1d2e0d9416c8e3d08fe3a3c30d8b4d1d16143c39686ff121620ccb09892299c7007c05c492385b238f430d828927f506ae5a68e8b124637fc16c8e3d0f5a10a40f7842d008606ac25784b109463a4c6e28e830d220114046941f0592162473783d51ce60b2caf3882f10e202e40c981c51cf60f3c201876d1d2d06ae5a68e8b0356146474b41ab85b238f40218627124637fc0d5845d1112221441988e327f608e46718e7b069a39dc74b839b06ca1bfa740c045038e53e25a6cb4d124637fc16c8e3d1d023a3cb0a8e7d0c4e5892b14c15d00e5585631594f49d0f20c43fd80b29d0358547438657169a248c6ff82d91c7a07d43d287b30a9e58a473e85271d2e1ce423c872d09fa3a0429b8d54ac53186c02184fb2c4f555411c561585b238f430d8b4d124637fcb0a94f51cfa589602182391062221cb125615924637fc29182d91c7a186c5a685f723de585473e8043047220c444382d91c7a010c30d962588b6144c74b561583ea1ecc23c8550924758544914d778af2507a4dac80b2c45248e16c8e3d007e248c6bb8831101626d25a6c2d91c7a10a42138ce3169a39ec73782d705aa3a4c6e287851b0f072c20d4d779b0e0b6471e8d77050e575ab11c159022d585628b8e96ac071cb428b86feabd3147c22d55b783261d8420d54a387f231a20d5c1ab1d1e3a5c3968d772b6e528c1df8427190556de6bb842717f606ac74782d9051238f2a7fc82f11c61bea659c42b085a109c65983971681528e73b82d91c7a06ac747828d1aee109c5fd81ab05b20a8a6bbc2d91aee38f20d5c2d91c7a06ac6bbd625169b0b6471e95f12c3257a20d5d62303563a5a1b2c6e106ca39ca491c0eb01d23a1c1ea8e7283570b6471e81ab007e08e4418880b124639cc074851705b238f401f89b5822e055c6c3492385b238f40d5803f047220bc4718829114e0d941ea8e870a16248c07586ff0e57157c26c43d5885210ac1e9c1090dde0cf21b2c42908561b7436f833d02123a1a0d5cdff29fe3a4c16c8e3d29463a5c3128365035637141778b4c86cb3a5c21484270ec21da420d81c91d1506ae6ff94ff1d26580ca5183471ce63a5c37082d91c7a0d3473b83ed1aee1eb421487a5083a10ac3d9842d084e026c0e295f1083639bc3c382d70b1e31444da8c6918be) (ReplayFast.packedGroup 6 0x555411a53ad806e4eb2778c6231de2360c6e0803701ba4eb622d943d00e13bc63118ee7808638826d4c62309ee141c7788ee703924f0402193fb10621fc49e893ad1b514f461aa83d51c5a37929e0ce5b275b0f541aa4ee783ea079c7734ef189ee07d40f381c71dcf05b409a4e8f885610b4324826d003e0054a40826f053a0a6c73e8e471dc6364c3138043275a08d441887f11dce02e4215842d29020a746c9829b1c8e010c1378e7d0c4e4eb411a88310fe2221c22d8ee71d1e071c2868ef0a75b0b2c4918e9c9d1f10ac2169481053a364c14d8e470086189c324826d00a609bc7088e8f10624fea7b6c89110453d9e3f980729eb700c47164f49872e0e7462f4ee79dce374402b8e2c9e8b17f435c4923885210ac21682c312460b0279fc7f11d89200642e88009e772fd418b8bfa9e6f239ca3b4f338abe11ba76cc1ab013e3b62781c429085603f607e833c9db339f42404ecf8d225092765c0371b053b2628f94dc9d8b015c0394e83807e055414595c89c5b03740384e21aaaa4fea6dac05702aa01ca164c08b059136c603e80ae9b4b20c444384589b431a7404b82c8813f06ac73e8429085610b404f85f30c2617d42fb86330c5618bc133826d04de014c00f802105920cf46d0845f1b4a3d147ba8edb1cd63de475c84450c7a088401a868505ae08d441487d7104e11bc372853529123d8a6d2c42908560cf421682c91b4a3b147218ed51d363b64222863d043600d434282d7046a20a43eb882708de1b7c7414da5885210ac19e81f50f6608843708551291236946d88e2109fa3cda6d8c72d085210b4164863d1c5a19847208db111c936963708f3f1cc63d6c01a853709fa03d49fd8da509b136c631e8445104e1a2c342849f1ea136866dc8db51b4236c46c18d8b1b1e1a14222863d0e5a086c3708ebdaace1982753c8cb1d2f54d432f4e778d0a209a716c63d0cc223bc4198dc49c433cfc7298ec51e8a00d4370872d0dfe57ac11b41078cde34cc0838b6c8a831ce49bd41978cde178c5b6409f813e065c23f85410f4a1ecc6ffc7390cdd35ee00c8462968f0efc3a0488f8faa500a337c53526f6156c2af8b70832f027c0d58e7d03ea079c21587b3085a15440cb9481053a05b45b6867f0cde34d20cbc1970a8307d40f38167009a37fc2314197813e1ecc0d58e7d03ea15442a08b6d032e19bc1df8d348cdf1ecc0d58e7d03ea15442f1c5671a6515063d287b30e8239cc69a409f835639f40fa84290f4a10ac3d9842d084e19bc23f85511bfe027c1328267032e014c00f80210bfa17fc31b874105920cf44928e9d1d7a3b9c77a8d93111e3bb42f186e50a81223e2928e111df220860748d690bdb535c9e64541888a13dc2378893111e22b42a08e110a4a57cc7764541843e10a4216803301d2055c0098b5b05662d1a04fc1ab0cde027c23f8dff09ee09bc2f68541104235fc6d88d7b1b7137762b38d609af718f430b872d0cc2239447588a711c635a46c783d51b5214dc07586df09b135a630b8d7a90431114337847f0bda09bc27b87ad03de015caf188211c6236f471c863d0c2e1cb433088e50fae11bc29b8e2907aa14847058e2d04421b8452a88270b16212e34094249043015c13784f70066055c03987ef0fd6202445c882b10423dd46b4838b10963b226b4cf7502ae39cca3a8f5b279a0f540748ed4904309bc019805702ae01cc3f78809014220841ea8edb01d2045a486c46f0bce1362459c8ad111d218630d9537046d150613781ab1cfa37742a08da08f2f2e442c98b948a8306ac73e8e2102ae00cc79f87b303ea154427b87a50856109c39c8f450c2e1cb45c58b5516ce1c3409e879709960f542a08ec511662184b0895bc8f2f38840ab84271e8a1cb45b3842916ba185c27b8f370a5a1b7c3cb86f9120622ee47386648f2f10a4213876107e6361c78145ed8cde37fc27b8e7d0f5a1e940f787b329ea149439c85890f2e17b479f8f451e763cdc30b872d0dbe2434396826f1cfa242448588bb1066371472982991dce05749e085931721295630b866111d6238c486c6f90b56167c6b545ed8f4a07bc3d685890f661ce473e81f50aa224347b38f5b0a6e17b47ad85371eea3d9c3d287b304de39f40fa85510f5a39dc7398ec9053200d41a68a550f163c3c2b3876d1ad1243602b87a50f661ce4137863d121a3d8c29b846f11261f5c41988e50cc639cc14c8e6b1b8b00d411b490d8c7a185c396866111ca1f5c486846f0a6e37147a4848517223a4e2ae8d6a8f2f1e940f787ad0b121ecc39c81f50aa21e5a6ffc1f503ce2bc6096816694ab015c03987eb105620847ba8e63109718949fd482180ae01cc3f487d70c7a028423785371ec50bf600f80ba813f06ac04f866f08fe1494a7a812d0f4a1ecc39c81ef0f5a162473e81f50aa20bf43cbcda11b6236e46d68da90e5a14dc2f6cd670b26358a2f1cee70a6e3bb217ec0dd05f9107602b863d0a6e185c39693ad08dd0bf63d287b30e7239f40fa85510f5a03947398dff02620d343c580e72b1a2982073c55f0ace2bba072caf114c6157457a409f835619bc23f81ab1cfa07d40f3809f1c6238840b38d7f0062015c07380e502ba38440cb82991bf6186c06e82e12821075ea068234832f1e9421587b3084e3a4a073ce310f4a10ac3d9842704de0a5c7498e1081cb)))) (q (q (ReplayFast.packedGroup 6 0x14c458b815d1b052c5e6fd809f06c20e2c04f824308560a8413c8b17025a306a298c10d1c86027c1b0838b048607d40f3842b1b060594150827902aa2c5a246c24f0bce0cb2164c48d0a620b2473543d5832653b2164c48d07aa14c47b18dc11c9e0b247818dfb085210ac19e80e31cb6141c36f89b5936a1bfc0208cb3110a116a659c041101222b4395c72b022d26d6020850729c10b261ea8e5b0a0e1b7c30285f7059239044da8e67196636b43808901114e136c2b7941f1cae021434585711b0e397c35c8785059a392a6d6c6050bee1d8435c4cb3936a399c1ea80111b5a37ec1a183471c8e392c30282c91c82396c28386df059a379465986fe9bcb240402282c91c821eb40f78d870d16395c04682d928ee16226c3d3af059239046c3809e936b18141648e4107aa396c28386df013e1a144da80111b5a37ec1a38e4b0ed60b6c3808901275e361e17b82b6936b18141648e410d0a0f5472d85070dbe361c6fd83471c961dac16d87011c22241445788f509b626d4a264d878c0a0f5472d85070dbe379448487010ec2361a6f2c6df1bc9361e21484270ed61da47258d871cbd3846221809f043a208c321863f1ca611f47314de58a1222bc44384db27ba26d62b784a5283e395a298c53106923d8c1ea834506823be44da8ee31c223bb476f80410a3e53849ef49b59df20d1429883491ec60f544da8dd91dfa57c46f48ea2936b26d46de8e172be237a470149b58f4a1a843d687891bca3a7c075851f008226d46ea4e9f884e57c47568e9f0ed610c41738c849d5b03ac36f851f0082027c216842705a20bdc756960f18a13ab6215842d189926d69ef89b5121137966f28f092be237a47564ef986820d146fb8f151df257c46f48eb89def0554a4b4531891a3c8c7bc85311be60d0477b83451e2657c46f48eb68a633d8c29855e9a736094274ec73b0e5e4862298d61907aa0d241a283410a62380c7568e9d0082147c07595e9022e05546c555e98dbe147c40589090dfe1cbc36a8eb28a63027c214842d084e57a47088edf0a3e0b3417b8c5518a2313c29883f307e231742df8ba8abd337a470b8f090082147c36f80eb1c2e027c0fa81e7085610b417b81651b2e0554b0f960f16793de679596191d460d141a08efd1dc637a604f842d084e37a27b1c48d013e10b42138f630c4618747278f2b068a0d04b0c8efd1dc637a47514f63891a3cbc30f8f23813e10b42138e6b1ef20d141a096191e2a3be475c8de9859a3d8a246c48d0c4e189479748ff89fe588a246c8ff1e4612346fb8f2311fe12346de83d51bca010caf995e8891b37a424656138d0a1ab2b08c0431c5357cc9fd4de99c52142428f8de8a783009400c80ba9c5357cc7734e258b1a171a246c04308860f5404f821d085210ac71496111c2238e428386df27820cf4071833f1c2e584cb0d826f27f635fc4148831105e015445387d5110e238c26d845d275615bc2468e3505b23892b0dc42b084e0f2cb0ac1f503ce059ab09c72329c54f061ea8e291c72141c30282c91c06010c04f827105964f02b08c09f04e6010c9fd8831110e0f5471484fb08b557a6af493faabe709c404f4f2391fe0f5404f8f231c3a00fc7978dd12bd31b7c28580eb105220c441788a71016238c26c81170abe1bfaaf3c6850d620fe4a2f53df8a161b7c9ef48ff9e0618141a1834711fe37647718efd05923a8c16982c91d463bf404f842d084e3d8e17b843118a123fe04f804311fe242c4198dd184e24fea47fc3431e061b741ea88ff1bca37dc6e885072c3523fe1a383431e0618141ea8f632bce0b24af488ff0e623a7247fc8ff0e623b7a47fc0432aaa23fa659c09f085a109c21882f7196604b465f55e98086027caf48ef8859310a421682c8abcf0f547b18043013e579caf4c2731c413d8e28984fb1ec5579e1a18f030dba3be437f834307aa3be42838eecab8f1cbc37f4237aaaa08daac6c51508b554fe17b8ea2aa3710a42168693059153761778234a7f315c424a53ad804a0cf278cc23327f21ab276cc0712906197a765c63d0cbd3a3ea0695d69b5303ac08b4da5871e2a5a0d5cda527f5027e0d5842b085a027c76c948105363a3c6d48f19275a010c76553ad885610b4a40829b1cd6189c215842d290209bc9fd88310fe210ac216864904da014ca40826f275a01cc6dc53ad82ba36e278cce8f085610b4a40826f053639f478c8e4f1b3a00d4a6e93ad0461537616589231d454eb641887f11eaf05747624de987aa3d8a6d6c0e901d6390c1ea8e5a9b533a3c215842d0c9209b400f8053002a5204137829b1cfa36a46d686231bd2394c6c18dfb006e055428f8ec51de350f422d4de99bd205740ac8d7e9bd3188c02193fb1062221c3f880732bd235fa6d6ce4f1b3a3874312803502aa4fec41887f100da037405d8dd89b533a3c215842d0c9209b4a40826f053636a4727801f002a02ec3128d9d006a4fec41887f100a6376406e815d00d936a6215842d0c9209b4010801f00a60054a40826f053a0a6c3118da91de213dc28c85071cbe36b47ab804307aa4fecae5883102a61fc409a807106aa03740e28de89de3188c778803708b64eb4444883301764fec06e8dc09de3188c7738d829b5310ac216864904da008400f8053002a5204137829d053636a47789477838e02fa9e8c0432783) (q (ReplayFast.packedGroup 6 0x50c424d849d15da37c42fa80171e52029c231954917cd028e5b681f703d2028c0b385d91a4a2b6450a961f1a863d7427e8f76942b04342eb85d91a8e164c3d187b1024e2f7439c8179014e554c6a540a396da2b641078d790f4617642e687b10bae031c5708a171a6228546d98b79021a3544693812717a6165c0bc8f690a4e148c39c8f2909023d7469a94cd0f863a442ed81a5119a02743f280ef0146115c02a94ac9aa31e8c2ec87b10ac21ce469a4b7983ee07a40b34ae183ee07a40b38ae11ed2164c6a84ae195c23ca45768f4f094e37c4577c1c701792bb62eb94312aaa37c42598f7295c3175c9b694f5090a17d424d8f4e95b307dc2ec81e90bae2bbc56c8ae116f22bb26a8c5d90bae35842d285ad1aa2049c5f2536d8bb2175c6b08d310f461ec439c936d1aa2049c2938be50b5a3da25c3c7f70fd92de624285931e9e3da4a18849b2aaa37c42fa8f7309663ca4a7a816696db2db46f8962d1b652db62ec8b790bae2e1ca188b6d2c5f12147a7562d8bb2037452f562b80620374170962783ae01dab11c6050d71557617b82509b9f588c6f886191bf2144c396960f29c6010caae8dc31b9e375ab07c5d90bae1b7436f8de7272b03fc27a4dcf8c32583c1a48dd31b9e0a4c37093950dfe589647188eaac4737c430c8dbf0082145422d8889110a2204406883311c6239c6fc872d272a0a4c6e98d691b9e1cb4b11833f0682580c38181191bae370c2f78401120d588e2ec85d701c603ac0748de71b9e1bbc27a561f8bb2175cb08561b8a3e37e2b08c0ff09dd583e1a783411b7e37e46e780410a3e0ace37080e908b621fc444888502de203415955f788a250faaf9c1c90b89575e44095b791ce3b2aacacddf299a371aaaec0430082370c1a88dbeaaab175ca9fc6910935546e2eb87850b814e5630c85d92bee377ca6693951b8d322e6488c8d0b2a322aa3bc75d031e0fa2a39c3ff07f22d5a371c6e30e920cbaa2bc217078e508aa2ac40f22014d465859351161951163e787408e871f2c3a1541f81d21b8408b93f9a88a0cba9cfd55d0cbd039e14a865e81cb039c0724f798c2e580a7b1c3cd058d1cae40588af0e553cbe02d82509e470dc41364f1580fe12ac9fc4f0985de241a781c11909b63be645388029ddb22bc42c4edf89b200342374e6b8996163c7354ead85d608e2754c7851cb53a1e31282eb1d0e08e274fc19b27ad3a6e3a885849cd716142b884ab1a51397e2b88d289cb71a4c35c4e578d26103c1634e538f0a1ae2725c691093d390e5b585671a5538a6396865a9c431a742504df780fe12b4057407b889203cc03d87d49be717040c285ca9ba306142c64dc5851e37126e6c63d00ae11b2676cced10b136f69ef819b1212202c9eb4d878d0a0b74a394ced90164f3265cc37104d532d631e86608fb34e7c3ec4c63a8ae4f8a4efc80d022d223e38f9594907300ec01a8f86906f0944190884f10711236138823487ab15e4a4a42b391c60cbc46b824f87f21c02125c24f04960f5415986272c210ace313804309ee5552127c24b09ee0f541648ec11bb2387412780e9013e3cbc37082710565093e760809f1c3a093c074803f1dfa123471485df0bc21884795951b1d460b4c1e795d7065e091442b8843056912367608e1d01d200fc27b88311016045c0ab8d9c849f027c138803f01d2027c4ef824e84970f546c3824b111d093e246882927f617842ee832d106e093a246d39b02de12324efd5f12a7d223e6ec95f11d460b247608e1d01d2223c65a8c6319da3cbc312842d13be10a465c803f013e315415982b1055e0922676d5f119c333b475142b3807e189415993fa98c757c46318ea2996b387428b8f2e911f1b84797424b9b0e0f54164824b1b7a14546fb82c91b9a03a43138043111e027a124c21d048e0924a2a4c6f894a37ca125c24b0a2a144c71c424babe2092c70195f11d3603a43138043013e3ae4447c6e11ba20ace2148427106220bc40588e3023256dc380424b8c4e010c04f824b1b1e09d4710424b8596318c04f8429085a31bc62a83290566189c0218443043a0914125888e98c710a4215842d19c232d41568c629c83117444488330471379607a8de49c2f189c02182389c23189c6fdc0432c4d379637284da9b833aa446f4dad894a1a0c3584d8785920d6a680d5f11d4533ee008832e99db0bdc04f4bbf8d221ae21eac2c91c9e37041ea8bbe99673404681859717892efe7218cb31bf62efcaf88e409837238c47b4bbf9cd6144c37086231c961eb421487a5079e306c00280f51cb62efc3808909110e117467681c702621e2c67d4ced9c960f3c3d684290f4a33b42918e5f0f162f142d68d0299db027c214842d05ee32e25dfc429084e1db472f81c70a462efc1ff8cec98370f3c370832f10b2215c0b788af1086240438087610ed61db47338e5f038e306ca2f8e5705b215bc2bc84db1cb532ce086835a98eb05bc4374c1b8852109c60d8bc507fa2ef260dc429084e0fec2008cf28a630ffc63a43d58592393c2988e471c86306c2148427069a37ec73580e900821b841ea8909101604640c98cb308350f5631180410852109c380876107aa106a6c1c579093932ce73586e10c4601043b08081a9c21c0202cc21d010201640094c1b869a37ec28f8e6a8a6314c42898e6a962f15c426d45319c86) (ReplayFast.packedGroup 6 0x149c371486d89de13b401085ff0e6d1b8e0ab8e328bc7064cb1b45418a82028c2ec85e28a83028c0a987a30bb21ec42a045e38abe178a02cc6e1101a188c22188d701d21c0437f81ff02f21b8c197832d0b4615d41fc81391186232442e886d103a568402c9526912b028c3d185d90f62175c39c878d1d26358a3c6c5d90bae157c6ee40a38f1a3d3c5da868301463ca42528ad91ed2277c7ae85710a02225c7bb86df09b600440028495112a248244bc4a50d0622ac4568897110a1254001892093bf2b647b48bb50f1a3d3c0518f29094a17642eb8451287e3b5c5828e330082146c07489df12412c16b1f8b0495b32c140fb81e902ce39ac56c4d478a3e141c6a38e3295b32ed435087ab0f46175c2e085c32c66175c2e185c1176a028c794861f0f1a3d3c34186a100fe00f417495468147175c0518d5b0b82170c56c96389e8b1eac3d185d70b82554c2e14d5b81463d147ae8f77176a1a843c68f4f0f561e8c2eb8f690f0e140c2b887691ab5028e7a28f5d1eee2ed4350878d1e9e028c3d587a30f62175c39c96390a4e3da43c385710ed235bc2ad8d6c9e8b2c140fb81e91d6a059a5dacb0503ee07a40b38e6b17691f7e3ef88849e2317cc7a24bb5976a37c47b985d90bae3c447ae8451287e587c27784ed1dae38cc00c80e30dba17dc7bb8bed1ed214742318f290c46525a5f6c5d72ab62fb42e085c31e521d840c986230e02535c46b4f11976a37c47b985d71eee1b7c7888f692ab617042e18f290ec2064c0e386230a0e38cc02093e702353c467bb878d1e9e028c2b885032c85399608b8809110a115a5dacf731eee2ed47b496392c76587c7ae96471e52141c3c68f4f2c8a3994312803b1e2257cab23c62f29e957ce253845c9e2300ec312961f1eba1b7c2eb8889110a20cc47182390e020bac3b095f31e215916b0f8f5d0dbe1e347a78b050bae012ca698f29094e00f4311850708ba221447187010ec204942e256438bae355c3d187b10e72156c6ac563bac7239ae0968b049b63026c64dc1e903e2175c2e1951b03992fb62ec85d709ee147c2858f291eba534c00c84ee976b3ddc3c68f4f00fe12ac7358db1176a38cc0ce80b30ff220245f64bb59cd636c43c68f4f0956163c7bb807f0bae58ec79486230a3258bc44487fd016606847888bb51eba15c42948c9a9cd700e401e8e332c763ca26d8cf77160a36c4b1d8e6b1eba58fe096961e9cd7163c26585290f1a3d3c7bb8f290a3239aab1dc78d1e9e12ac0518eb51eba15c4b1d4e6b8f5639aab1dc7a30f62175c39c8d370bae156c69c4eb58a4a587a6d8ce331d6a3ca46d882e11cc93ad628e819d0f1a3d3c255891727ba3b5c4449631101a3d7407581129b632c140fb81e928a20ef40b44bed8072067428e811a976b587c292835109ee3ca4732803d0c4639023c6c78d1eba2db62ec85d7093a126c012860509e9277e4ef88888f1b175c3c694311be11e36582963b1c660494582963b1c6655547b98bb516da3da43c6812d0146175c5f683511e212fb63b781a117c613345f6478dac7638ccaaa8b6d176a1eac3d183510f192db6b1d8e332aaa11242eb8db103923ad42e1876109ee149c5b68f289d6b175c2e34db19ee63d0475a82dd0d0a3c446d8964109ee58fc2938f291eee2d4cb1ad3e5289936c63d587a30f112ed67a08eb500fa2c14b1d8e332aaa3dcc34285d71cca1884177803b1b6204b45da96430b86551e3b08f73032658d4aa356439ee60bbc5da812d2c83175c2e04bb59e223dcc04d87ab0f4607a40f88f690f1a074c3b781a1176958fe25a84b31ed2149c7944db1ac7638ccaaa8f730bae36c425a84b31ed23ca40e4963d8a4e170a6d8d5551ee60bbc3108f411d6a1a146d887fd11f61ab27a0c5d71c43025c7104db1807655547b982ef014636c4b1e8f411e5158f6224963d0a0e3ddab1ec07d0d0a00ec177862116a621fc44493af10660adc18a8234ac770434b1ccb79160958de3b085c6ac5b130425f944a9a8f587c7ae4b0b8bae2dec242962c960b351c0518b0b1ee658dc5828b8f1e5214847ae8f418a6e11e47a056379616351c3d587a30bae170c2e084190f1158d62eb85c10b863dcc3d587a3171e3ca46ff8f4f095a58ce6f8955383961e226ffc5d7093a126c00b85f508c52e3e57684a51e9d1e563ca85da96fb238c37c4b0baaaa3d3c05187a30f622c1439c8b0b090a2dee5bd855b16f92c2e2eb8b8f01461e8c3d887392aa52c1605187a30f6237fa581c5d716062c2c2428b04ac6317642eb95f6ac5f12c422e562d971e554e2ad8b90a6a32c349a88b0aa95b045c9f3d4d70e014db60f481f10bae2e442cb8591161e2e1420c8d79826207426a3cf690f46351c3d5878b083235e42eb936d161616b45b7536d8b2e4d462c98b029af3175c5868b8f0b422dc26a8c385070e0cd412d86109a8f3da46a38d49172e167c5b84d498b2a164c5ba4d479ed2175c5c78b930b562dba6a1d3511a862e3c2d78b929a87165c2d18b969a671eac3d18d2588321e2a5eec73117152db62eb943109361f8c24e95551be21a042fe8eb5003e3dcc39b82dd1e82111430f8aed27ce2d4a570c5d90bae35846a48d33286258ba56cc7ab0f4653d40e4862f0f11285e0fb81e902d92856a29811281472db40fb85d903d2175c56c80a31a92358469984851e9e))) (q (ReplayFast.packedGroup 6 0xec30d800908b622244198e698076186c17082890469002601d861b17be3cc417082890e5a54dc11a40078926133c7af803d000e591caf996472ae23cc2003c0a3007a00bc7498e69000e3974a008f24800f501430a803d0012001c78f8bdf0d0612b417486ad11e2209c36f8f30a80b00c42938d85277b18cca4c4e69ac5e39a27afc493099e3a4c05194052a4e4ef47af8e690dbe012c27e95532c5f3cb4a00c5272801554e396861729c54ef624984cf1d26175caa993bd05ca39340e487850b8d4ef63d581f10f62012c1a8863101820d241f386f1277a0b941678ea0a77b1ed40fc869305864ef412b830aabe739441a882e51dfd557e07a832eaaa7124c3d19527099e028c0f487b12aa655c42538e5906a210f4783834f1dd61cecaaf55718f46591c0f48e5106a210f41a88eff01461e8c3d8834f0e763b94aafc4310e5e320aaa9c7a30146549c3d8872d0e72323aa93c4cf09261ed43d181e90db6591c7aa8e6d1e62539c1a89527094e10f463b834f08623beaaa3c5d70b82171c27b819308ba557c059552785ca539e73683511e2d50163da87a30d421b6aa00c63308c54fde0e485c2a72b2b844404f77888e20a441888872be63c947988bdf0dbe209a7b9c5d7106220b43fd88f501661ac40c994049ed318fc02a828304a13d761a887889e9f186c9fb4f298c3608d278ac6190c2e3cc276fcf650e5e3bba76bc693058d3a4e291961e9c7f1a2c4134e338c7e18f4700ce3f299a39526d8c4a708b1349eaaf8458899f124c71384cf1a4e026c05187a30f6238ec6d884ad1c6e326c39c872d1be3148469185371c5536c60fb81e902ce35ae05187a30bb21ec471d87390e5a4dea267ce23099e11e470f46f39a7a38ec36f872d1d79133e2498e271a6a176471194cd1c02087422380a31a7a186401e84a71ad611644438db11c6e1a0c41186dd09da38ac26786f29ad7028c7118e27094e00f430c85d9299a380469e84f708ba2204473827d10aa38ea379ce270146176471194cd1c02087469e84a7007a186422e8887088e208c44188f51102239c354865b0de638ea69ac0a303ee1e8c2ec81e90f62175c0b38e3b0e721cb46b58d630aba2e42249c09b03d207c42498e2f1c4e073c69a4d3d8bb218fc31e8e01299a388a69ac4ab1c76028c3d187b10e721cb471984d197b2165c69e44938926134469a8df109563ad43d187b10bae1ce47358e930ae213e46ac4e939eca143c6964e6b8bb238cc9bd8d3d024e165c5ec4e338bae34e26f8c49309a234d42558eb501461cb42eb8f650ae234dc2ec85d70ab634c26eec72d0e663bea69ac0a31eaa36cc3968d349b671e8c3d887389a6b3ad47a585d90bae11e479a85371ac6359c2c98d349ab7176431f863d1d0a533479a4d53aae2131a6a6c5e90bca3b7a6a5c619051e19825efc5d90c7e18f45bdce7f299a3c6a268c49316f6028c798850f0f621e8c39c85d91b3e00c42688e7f16fb533424044d19e621cb430b863f0506015433088ed11d61fc44718073112e13442944b7b8f621e8c39c849301462f7c3968b7d16f52f7e0518bdf0c7e18f45da4bdf814600f430c850d2c5e22044738bdf1a4f11942404bdf81462ed46dd82830cbd2df601e86190bae179c31f863d176a2f7c28c85292c5e35646ae88850b2a2df25efc03d2c3e13dca73962e976b176474c94cd1e8d2dee258803d0c32110c2ec85d7176a3d54286962f10fe222c6938d5308a250fcb0f8edd0442209c69c85d9091e35346a585970aba2f7c0938b7a9aa7175c2948f650ae235626a3c5d90bae4e52693c5d90bae17a436e8f15272a3d925dac03d0c32175c28c962f110a238c5da85291ab235742ca8702976b146430c84d18bb2175c07f84f50dba1bfa249c0a30bb2175c7a68f6f00fe185c24984f7176a13447938d271eb21144a1f8ed10dc21cb4a714d279e9a01fc2498bb5280213460518f6f0c2e1e8c3d88eb51eb21ce43968b05088e17642eb8d230a6e3cf4a668e8d1b5e087402a82830cc2239447687d50fe2134474980729a4717642eb8d631a96121469a449389262ed60188dae89273dbcb0f8f590dbe028c30b8f4d00fe2ed45c78bed1e4e141c25385d90bae349c6948d2308ba1344247849310fd2fb602694d2976b587c7ac8f6b095a3dbc05187a30f621ce427e872d1a592e3e10d82211cc20d247684b058bb218fc31e8aed9d1a533479e4ad980aa36ba249c88b088e124c3ea882700a6119c56c459d8bae16742d48d3695c3239c32d4ad98c6e1cdc79e49df8bae50c2234c7d7114e136426b85e7090a11a2461c5e90929225e44a85d91aaa15746ae48958bb215062b38d52814717642eb8f770a8222547948aed0c462e3c7a78f730946129c7b48df10146351c2e185c10326071c3b08e3300821b8c7ae8451287e13b476b86dd17d91b8e36f93e727ad028e0518db30dc622547948db3006e13dc2a08aed1e9e129c6f884a31ed23ddc31180a30bae148c0e38f5d0b8e1b7c3b0845b110a238c37c855f0ace2b8244ac5410bae277c6f894311e9e22547b984a91ed2230c7a248958a82175c4ef8df128623d3caad8db3112a225c7b449df8146277c7a784ad09563dcc7b496471c66055c6d949df9bfe55547b984b51ed2230e44b8db2915722b43ee4895814622540ab85711c663ad47ae48978146) (q (ReplayFast.packedGroup 6 0x383c5828e9305b119be31e863f1c66383c33784fd176919be31f863d1c66383c6eb86570cde074c69a828d05b2001c6e785dd0bce175c11b8bdf13be356c5da8e071202242c453883327f6001426d8571160a071cb1e4237808608da719c6570cde074c69a82d90c7e18f46eb87330bba179c75a961f176a2f7c27b8e2b8086538a337c63f0c7a375c39987b10cae1e8c3a081f70bb207a42eb810d02b205a44b8866f01d603a4713ce0f287e2c2e76394cd1ce919be0fb81e9021a05a431e863f1bae05643d886570f461d043998b950bb22e2c2aa85d70bba179c3378b0b1ab650c46e78bb50072386eb0696029c1f176474494cd1e711f6e3ed80729c0f17742f395c69be317646d194cd1b11375e2ec8ee9299a39e26e7c5d92b2936fe18595089ad74e6c3f44d4f84ee0a3c6c44d4d8c0a17dc35c4d3d86860b6269ac5d91c6533de04582c494ab1fcc44945018a02128c72f4a3980aa572246dcdcf1bb51bce14480a285b3001c6df86f31c6e028c0e98a391c3e37f40218e3b0bae0b64713861b0bb2236c22c845b094613dc2838e2f1c56546c228943f06b5236e44088e711b528e60038dbf0de638dc71d8dd70bae0b6471381d31bfa028c69e81f70f4617640f487b12ab613dc39c8d8102ce11e4396828f26f6388c52a8df11c5d236e30d8d3d0512197a379c0071b7e175c37981d31bfa086c67b8e3b1bae028c69e861b088e236c4738a3899ef1a0c3428e271e82381a51ccd3d01ce3602379d4311c4d122eab3865e83a7322c51c804703a6028c3d581f10bae38ec30b8cf72862389c2238d4f1c6e52741a583b706820ef41df8e1b1c1e0f9c6c082211a9a387ca6986f31a6a122c6b54d4d84de38ec01b872d1bae185c2eb94e3243213dc6a685c09a9f1a846458a390bae38eca188e2719ee028c3d187b10e721cb41a58d4e9baf17642eb86df0dc2374e71595f71c1d33de0518c8b1472074c3d187b10e7638ec709872f0c2e011c2ec85d72862389c2238cf71c6e1a0c6a781cb0b8602fc0458e07043e1bcc70f84a5142e4dea379c52128a238ac13786f29a9f38dc71d87ab0f46175c70d87890ed6353c6b784851a8133de71d8e130e5e185c69e80470bae52741378cf703960d5cb188e2b0dbe35342e084f71b971bfc32ed6250cb9353630b8d3d0ec216fc37d955b12063cdc70f4cf78f561e8c0f481f10bae171c05f87850116386c21d83e92431322e51c804703a608ac05187a303d207c43d885d71d26071c64595552c8e0d441a4834f0b86171c05f8f150e76515421d84f70ec2007c0458ddd2432539c7858ea11e0e1b7c3818449043e1a2c48088270c6e18f439b8f049917074c51c81c70f561e8c2eb8f5d0b8d2e3e3c485c69473074c00380a30f461ec46df8b8f1bea18546458ddf1bf2583c67b87390e5a28e267bcdf90146322c6ef8e931bce1e8c2ec87b10e721cb429b84fd1aa9322e5c78df501461764a668dc70c7e18547498de7089237e4396960f191632ce472865a991718fc10e8615104e1aa43418dcb1e82378a51cc63d1d26379c22485d909ee14dc32d8a3911ca1f5c4538d4d104d2e3e6e796471bb51aa610f86151ced074e0e9849289a323d435441d3800e074c2eb8dbf05b2389c223949d04de011c71780a31a7a18c43d187b11c76185c26883450696383c709873b04421b843978b8f08323af435c4b8f8e5e185c2238d3d017e52945f7808b26f2381c71f890089a3001c0e98e3b1b7e011c71787ab03d207c40e88e1b017e022c70383e91d3a32cc70741d38f561e8c1a88b8f19ee1e2c0e9835101461e8c3d895551e0e3d543b6834f0e763bac3978d4083a72e3c1a880a30f561e8c0f481f10f620d241a783e708761cec2688dd703a637e46e9872f291913463d187b1069e1cec1a887ab0f1633dc5c786310456028c2eb8e870d72322c30286931a8e1344a7382cd1d7513462eb851909a21cbc76f8ee10ae21db469d44d18bae34e426881311a5933de5c7835101461eac3d181f10f623c341a4834f0f163dbc1f3873b1de61cbc67b8c8f07ee35025c7c3510c62028c3d587a31ee6111c9fb8deb160a2e3ca4e8349069e09bc3c58f6f1da23bcc35c86170dc21cbc75ec6811d794fde1a887ab0f461e2c7b984a301461ec42eb834f0e763a1c6ed8dd71bf2374c75a876d0e5e379c2b88d6e9d0f18c435c86931d0e3ddeaad813101793dceaaa835101461eac3d187b10bae3d34783834f0f163d5439d8eeb0eda1cbc6b88f5f8b2635ba74ece3b01461eac3d181e903e21ec41a2834103a2386c1f48e1308763a72659c7ab0f4607a40f885d707da1db41e781d10f1632ca743c35103e21eac1f480a30f461ec47528f271dfe0d241a78f310e761e2c7618ee50eda0f3c3978d04992712cc9f487612a8d20de3b486f8899f0bdc41b4007800e5554249c7b50f461b6a004cc071806157458940078146124c26780070436186c01d800905c239a46498e870f561e8c3c496409d0f175c9fb4c939062221c27b852708b63c7c79684ad0d0601fc7498f7309ee149c7bb4009814639a441788e31062221c00496470076186c74985d72a36170c2e081930ec2324c6d88f4b1eaa1b7c2838700992739a441482e10076186c10d85d71e3e3c945ef8f311dfe111c03f86df104e3a1c24584871925002605184f72c8e) (ReplayFast.packedGroup 6 0x55c7de54e381160c12a6ed423042a02f2429d3af10a55296a418070a933072c05e548d820613d2a3fc7a10f5e1ce2a2bc27d01ba35aaa24c567195d02d605a91d50952474205ac4a5095e47a2058c0b5000602c2a1fc0eb0fa950e601b8071287a2462a02c567155150065fd8c0b07e62fe29fbd0b3094a42ba9f4d3e923a212b482e53e989661294830538d894e42ea9bfc08b01754dee6488c6b07e631da9bcc72d24314d5e99d9357094e43c26b5c03700aa3da46b58070a6db010428f86e1288d4da60b7832ea6a31b84074832ea5ff4e7c22c52e9a5d20b9c1729068a5d3416c17491ca9ee730d42008ba09ec732e41af927f1ebb03a41964f4f94d22a641fc8aaa9e8b07841f346e38a161b8a78cc6211e31318e01d8c629e73187c9f44f378c2e571a41bc61d106d08de30c82369b6300f46d84f15850e58aa6dec61d1b79039e30a80e6931f567cacc4931931e24c2785c5131cdd359ea5b8d669b8f189c6e34d318b2e34c2784c03b29b93c1601f93fa962f141458b474388521d0a775c21b1e113a7e01c8e9e9b5b187c6d64ee185b6580276fc0cd2a813b1e0be95149d0f189c7434e7185ba39c275ec7d328453a8601a8f4e8b3b16cc2ce4839808620e274ec3f92b852d4e2218b52924f110c4934853843e214a483c21b120d322e0868c8a9d331f34a3f4e918bae4e32330c6611d213a561db841a9d0f010c22c498f862a0c444c7499993320c3c742c313131d26664cc830d136524c6498830d126539fe00d801d296939e630c89189cef56ac14282931f7939c603e8685056d39be311845a9cd715e42504e5f8e3e55da322c6450c8e1ee2720c70906d538fe04580870f2113262ed9579099138de0128019038202e2715c2132a91389e3d787a90de252d202fc05f03f5386e14895aa898b031c2624e0787560efc1334e0186860cfc0e84a45813e09dc1398ef492cf08942268653284d25964b289670c21065e3918196947728ec2ae8a449b9f373c25784a525fd373e97684a925d13736103820b15e9359e9bf8b9526fe15646b34dc7808639026dac08b058d36263d087a90f0d35ee3e487389a8b1f44a2b4d3182f2348e10281a8890f1f5c41384871b99324e7aa8f411d750cb6370832c97cb17642eb85ad0b2e34c25e9c5d90bae2f4c5f2859317cd30f62ca8b74962f03ac58b4bdf914e1362516c5372be91e5e61e855b187d198624784650cae12046498e85091e1e8c3d886570cc2371c3cb8e8d0e7228b45ef8c9baab63d123cbcc931d0a123c3d187b10cae1e5c75a8e890e7228b429b8d228f2f36240fb81e90cae0b640b381570f4617643d885d70cae1ce4516879726f519866498e8503ee07a40f886570136001c08686611d1a073c0ce8d8902ce2c0e0ab8b028cc3195c003810d0136324c742848f0f461ec43308e9519361ce45168bde8cc3195c003866119263a14256848f0f461ec432b8739145a34b45efc52117be348a649c48f088a19bc32b8f411ce2087c4ef8dc7000e19846a295551d2a18543428c931bfe148474c8e8901d614dc36f8d59aba21362649cf411ce2555474a868513be371c16e807d000e00e46498e7e9a8b195c4ef8dc7000e043474681f703d207c42eb89df1b8e073c0ce8d8902ce055c9a84bdf8a6e3a22585c0e90dc253a46b44b058436241ca248852945b1cb474c46618cc221b628a85171e61198624786610c6613dc2fb84ed10da18bc7a28a2c8cc313dc24785d90bae19849b58a2d1af613ba516ca2d1b56142c6dd4a2d821a4da451684ff1cb928b630d828f02ae3b143f5882b160921b628884ff1eb121560198db48cc313dca4c448f891e185c5da448f8cc2112c5da8bdf091e13dc32b88551ade074c5858df10066055c70d466196f6123c27b8df10cae21546b781d31616055ca4b448f90aa35bc9de848f0cae1202247cbb50cc2383c32b88551ade074c28586611c1e37c414a848e8cc317642eb886c891f1124396844d17be1764a6687a30f62195c39c866f0cc235142eb8d59145a37c433788e511da209c443848f124e3a146ff8b7a9adf176470048559be200d430d8b05176a37c4147861b0cde20ac47388549ab75124a2f4d3588221e2a5bdc5d916f52c2e07580e91a6a383c3778b0a9a930a3c30d8e6f001a3a0a69ac5d90bae038c07584f51c1d2fae0e2950c97bf17642eb86df0dc2389a5c8c419017923fe07588fe96f305bc1108827065e1a047b14b0b8bb22c2a582c28f27f5225eaf593fa8cdf18f431f86571c0e2ed43378bdf1cbe38ac0e98d348cdf225c31e863f176a1cb43d886570f461ce4703866f16f2074c16c8d35160a0ef40968e3f18812c165c2852716092de644b863d0c7e2ed439687b10cae1e8c39c8e07021a2fac5bc8b050a422e12582c5d717222e54582936d1a912fae31e863f176a1cb470385dd0bce1bfc484880b1c1e03ac9e68df0912f38dc31f863d1cee383c3d886570f461ce47038897176a1cb433787ab0bae001c0e982d91b9e34d41a681311c562f7c29389df160a1e2c6ad85711cd62fac2db8d6e9c571cb42ee85e71c5539de31e863f176a1cb470385dd0bce195c71b81d305b234d475a8e2b17bd38de31e863f1c6d397e39685dd0bce50e271fc28f1be138de0ab8df09c6713444414e078c7a18fc5da863d0c7e195c27e850f0a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x31d420149cf83160b120b8c6c702e2272438589cbab7a29424e4caaf19051c2e2b3880e82e31b1c22f87a102e259a44e789cb15522ce465683b7284610e410a83ed17662cbc20a8c7319621c2c60741718d8e117c3d086bb0f5e05c45538c59138e272459b966d040e1094a5a8c950baa0edca11843903c608545d88b2f082a31c465781770f7a1d24b458c6502721c246e041718f42536cb06856702e12cbe3d08407165e544e0f0843c965f1b0c3d483e707d208a419c82c5005252d20b8c7c30b9e1b1c22f8a51164a253c4a88afb041e0314a5a8b2f2ace137c0b888cd0bb616b45964171884a1aec3d7889f2a2605c423287e5026e154ab06d60d1672594c656560dac1a5a4464e561d877a5872b51c183081a5a8619883e6ad3f08941148382ad3b1a5c67b569b88a61202b4cc8c111c13a7674e83f902ee55ea9c6c33907cd2cd6981938d25e1139e20683e6866b0e9c19a41718f521aec0ee817102f2131c59a848309ce163219ac25306695a5e3d487af09be1bc2b4ac38b2c3b04b40b54335866a0e0a5a3c7a10f5e2d1aab7c451089a152a7a4cf492c39244611484510dde18421d6c3ad2ade094c4885693876e105421c5691ac1a594c598568f938e2724308568d8752543ab45c33507095a2619a950e86770cec1f3568787561ceab42c47700c60e222bac74b02fa15d2b06c5650ac22cda73bc4df28cd386e26f854a98b7184426f93d2973b386c73b4aaf95520c5c62d480f901e2a9a53ed67d0622330a22fc45f0d8e5a141378b9d155d117eb42845f0d8e29f433983bd2c19034e06981faad0b117cb41c7a1289d5a06b40831b061a2adab40cc1506222a42b36d66d180d552e18a8a9c90373b1caa58ede8ee71d1c0bc87731036069ab3fc28904e23f1ab3ac1772895568664694058ace2cb29c2c29504f60a1c8cb4f3b85963f5a33bd3852b41117e79d86c72cea117cb3e8aa688bf1b1c79d96752cfe117cb409405061e19dc2b38ab6a80b19dca0256818d8e3cecb3a967f08be19dc2b38ad2acff59e4528567d95a259ee1878ab4acf3294c1878a58aceb3cec22f86c72cea0c741888b41198619dc2b38cc4aceb3cec22f86c7101e56f42b39674acef159c40756758d8e59d418b8677190559d662d8677877e19dab39c5bd2a0159ae63b831718a556f659283171655203e640831718b1057e407815e9e77117c339823d2c89305ea9d9387082e0fb459f9593169d2ee605480a5177130461c582a8981f159c658952b1765117e363845f181b2e7453e8aaf981a0c641868aae981b2a6c1898a9494fb2e7453d8a7d061e2a0a5cecb9d06360c7c18a8c50973b3cec18e8311181d2ae619893e0955b053c1c4445f8d8e1b3c22f966f2ce602f45ce831b061a294c5588ab514d62ae42d586a704161efc20080ab217624742038aac973b305c5ce8a8514ce2a3c3538401015630325cec3111822304c5ce80a90d4e1004606d0bb080e303222fc6710d9e1b1cb37845f2cd656f4b339668ab7b1b1c2b3966c88bf59cc5898a7b17ea2ffcade845f181559ce20a963288bf2e6c5fe8c070b5a031435d87bf09921194240845f2cce594ab38c287220559be209953a981b30345278a85150256f4ac94c0d8622083c60695931821305e60b8311152559b6553831518b159ae5288315164959a66048aa9062a316aa27c3b9289d599e3d087af2ccb0eec39d54bda97a176ab31d1a5059e41aaadec20b040e2a3a8cdc55d1889295602b95fd14aa01c282cd19b20b20b2c83d519b85c20b3c8cd489191223cba3cdc4230e1a1e6cade566184a60e9c151565f86625152b2ed1d7050e4052a90c1391c8153ee10283f529f550763e3941c883f107ca90957cacb71cb431e8860acb3015cb2bd4a51d95595607c8150aca7158c2b38c9eaca3117c31a5627806a589a96bd2d72156427c25290a2a87f50fc414564fa06e408c2568f90ac9b144c2528920ac97063c0c384f2a81f00d47508057281d59260a78386abd357a44145645876e0aa2b21d4db0179577602195dcac83581c41647ff82ae449a070c7ff01c13cbe3218f2eac7f084c05e5553aaa65522b1ed35321da129c99b563b84060ffc20f5639918221e2aeed5dd1d0d5076a0e8432ac6f00fc11a56338f521e843c454db8826536ab17cc072c572c4cb0fc567181106b62d7952b285a06b2182d4cd286e0c12b07d2e52b2e1cb417490a8a5cb42b417492e4ac1b08f4154560380c209aab00d6011ff209f47e05601852a09ec90855c3852209e47d655a1ab42570a8f6c08d0175347668e91d8a0d3476483484a723d93476174905c9a2b2d9c68e85631a2947de0c783ea816b02d48f691d9094647daaf9c06504d1577e7d6827d1f795746a1e8076aa830184aa055c994a6571e2b38ab4ab87468c1679068a9c702ec06794e2906b18fc7b488350cbd56ae1688faeab430ba41689056aa4f1f141049526ab3318fc24555958f421ebc39d544b8e1204e4a2546b38d6607eaabcc3db0711338e00a8ce2aaef533c1355571966e559e2ad8b32aaa7159c2af8ca2aa932ce4656855d1949211e3f88846aa8f129448c539da73a0942448c83d1122504aaa0c37504d554de04481b5017d549ead095df0865546e39891fa964f0e4459346778f421ebc33b873aaa2b1e843d7873ca9d31f5c23754e7a206) (ReplayFast.packedGroup 6 0x44fc8a68507228954661cd839518bd3a1e0758509292d385e70b95191d0d48461ae837106b5465e01a806f281a08e27d6c61b26c509de8cb82771f7a3eb41408fb284ef09dc14682731f8d09de13b8ff8a32f484414b827f0516465ab5ac02104d54846908918f050646e2908c28f04ea4842b59c61f0c3247e2b58c61b0c42189c99b56af8c9a09a213bc2771f815ab601b9446ad571b7ca234d6b850635aab54d6a90a3e142496d56a9a59a142c96256a78dbe1b847f14fa3ad4e3e7c7d185071f555a9eb53851f0a1240bab53d0190a164042b52c6e10e013d7e2dc8f5ead3f0034a4b5691808a148c689567986b60cc41e556758dbe1c0290dd21b20123ed413b8fc2a437486c8e482832321486e13a828f24350b5616a925eaba3246401b95d0a823010428f944699df1bbca084bcb99de2f2a5a7d675169d3d267a48b2a99df33bc1fa8c80a80b0e4496b4d158b2e34a2609c223047600b2593cf49164e2ce25b1d405191d21a668a886916c52d3e6098b4e9b83006c01380be9a0b37046824f3b86960a9a5b2c6272bb92d8e5b18b649b833cec1ce8dc096c715845b14bc1acf22f041f78bb0acfb055c89e4d559aaa15745c2567987f60fc463854b78a8252dc564cac9170535461d3969f1aa1273ea5d89cf220159d6609820904062c32681cd0307e60ffc5e04d039a060fc45f85419aa565064a924e8381b2171a665c189199534167418970978734141f983ff178534165f983f11a0959a69de8480a9ef138c2e553238d2a126a3c3c5b90f0d431610794f6983b43149918c1d096a12c499354f7814e16b4a7b400f801e11ba68fc13103a929b65368a6f07f22b0a666c7c51a3d031606380c51999571e1548375054929b61f983ff14d956ee2b3892c81c303842ed5575837e0862a08c10909e54e1e08683589b934e1c6e4839d072e2aea9c3cad314c60e3c56041d783ae01ca7afc4f50a5d32ee2b38cba81cb054c0724b5781fe14a25a8cb5707222d4279dcdc10722255a68fc7bd1a3d3a0e506838f13e5373697190a909664b225f7cdcd17dd39fe3e284329ae32f2c67783f91a3d34262cb8d0897df2fbc6b84dcd97de35045f78f5e9a2703fc09a4cdf8c9611da66dc4a722cd332e2c6858b09ca172a661c63d01cd32fe01a9410982f18847414c13842208141058b0096ff14bc2e04b4f96ca07fc5e541ad840a06b25a5c5b70b4634da5a1c61f28712bf63db87a90f6a1e8457e4b418d2a127a559c089010e07ea264c6c7156613243d0944f18192cfe79d8fbe965f1a5c1624afda92209b209fc13f2cd200b255ac34507d52ace0b887a109920f0c3638ac715fa2ad4b0e8b2f063a2aca597c561197d2ace2b08ab2956b2ad418e8a7c95fb1b1c0b8830f14fa05c4188830f0d8a117c361893b127a18443d78561159a39dc567c55b159d2b8e0d780be9593156c5bf4a7588a2112c2944a65808a02fc52dc0250269245689291290e5e445a434c5671a25132636381710f42132435d886906220c34527969310d213240b883110d8e1aec532966f149a2984264817110d20c44531845f0d8e1aec53a8a5a90d716bcadd891510d60ba440c94fa94eb16bc3de86a7122a2cbc52b48698d8e13245a58a5302e21aec22f831b162a21a43d0969290d3083c3d08b4f10d22bf460b8b4290d302942d7952b119e2054a7d8b2f167d1aeeb3c8311063a2d02264c45f14ea1b1c571886902e2132418886bb15f124562008775ab7624543ba46bb95ea1efc6e687a115ba16ac35385db119e23f435d8a77270e54ec56483ed0ee91aee56e86a715ea16ac3df8dcd015624745978ac889931b1c53a8ae310d205c4b408ab70d8e336c3638cdf0f7e333c103957502e21aec66585ab0d4e02a42ed84c9119e119444d84bd08a6304a571c171158e2b8c0b88ac72b8e05c418e8cc302e2159c5634c138cfa120253ac6c702e229d45638c13063a32de2b38a7c982705c43638a75158e159cb3e4ae386220c3c2b38ad0958f2b1c55b831d19892b1e188830f15a529d636381710f4221a4b49968090d321a40b88c1306220c343d085672d262a3a470c3b7087121a660986c70ace05c4188830d084a117c3d086bb0f5e2bdc4a2894315c62a3c3de94b50baa536c1db8b2f14ea508c56381e32b761d24b458869157e1c244704c138d8e05c43d08cb7082a10e41db85671825335687982d1220932ee2af8cd4996f1b1c65d838b072e1e84a1181e308be39fc2b38cb69cff1ebcb4f968b296a159c4f24cbb8d8e32ec2b3966f177532ee73f845f0d7607fc5978567156a33746668cb719761ef43a485d5018e108cb3a4c13956a0c6c6094e7facde05c422f87a10f5e2cbc1d29689284610e4b4f81e3070a5a2c1a28e7f296a00a405b9058ad131a5c1614d138aca344ab41c2e305c24142acec0bb0ced4f0e02393c2a7034e0417382cd24794e0691b82d1257942269c09088ab375674acd566d85c60b2c8934d23867e0d1415441db840a176c46888cf10ba20541b681db1a4559ae2ad8c2c9b83256c1cb89ec82e305c433c947e901f0eec60641719b82203cb0e81709b8337043638c0caa9759ac54e480f8d8e37044e48dc10d8e552c2b0880eacd304740b2565387525a22ab3cc4d062e2a5aaa5c6c718a93706b41817098eb552c6294c5598f6315418b8aa0981f)) (q (ReplayFast.packedGroup 6 0x27c6ce827b00aa3bf4b0c8ce11d460a841a58e4f006a0d349ce824a854310ac2168efd2c323384626842718a2027c6ce827b17ea090c0fa81e71dc60a841c7835102ca2c92106c42f164d0826104820d14c12b6634286b093bf2f4469785af1a551bce025943a865b36bc79e8f270de6398419681d30082028c33786190886116c4ef887f110a238c56c8e8d1ede5c5479b8ef3053237ac7a68f412aaa3ac43548f6a9bd71bcc73084a7094a37aca4e8f6a95b33cf479387b503f2175c1218ad900f212747a684a7094a02146f58f6b1b7e3ac26d7cf3d2ac23c9a56ccf3d1e4e1bcc730832d03a601047ac8443043a2b643ea49df9e7a3c9c19680a30c321bcc73081d3008211647b79715110a238c3798e61065a074c7bc80a2865b3cf479386f31cc25774ab08daf1e9a3d044ef8eb11bd655547b584b30c3e2d4c16e8685065a220c71788f506a21ac47b7876b1e190cb6ab086f31cc23d647b786232e2a4f7443f8889110a05bc40688e3022e046437f819b1e1a0d141a58ed11de60e5c1964dafacae38bc7ac95dd1e7a3c9c3798e611ede188c289963506963bcc77b8daeac6b3cf4b1a8f26acaf1bcc73095dd1e7a3c9c1a896359ede3c3431185130daa3dac252868305ce58d422e55dd9e7a3c9c01b8dae9e7b1bcc7308633009e11e423f8daf1e7a028c0e9803302ae030413780a11edd2bb606e96568de71bcc310861b1ed61b5405146f38de63c9cb8f8aed1d2f11fc0514aedae2e19bc32f88ef10663a846d746f395da5c5c3138daf0de657742eb94311e9a1b542528f6a8de736bc313971701461bcc3378e971d41577614395dcae3b23d4b094aed95da36baab0c5131edd38b6ab0891895db3dbc3128deb050e2bb401d9717046a20c43f88e2c95db176402a805715d95c6e05197198a6e57f2b8bd71705963ac2b8bd71705c237aab8bcf6f2e363d64b8b971501165c74768972102de0cbc1e69718ae4300fc312882927f65c7e1438daeae3b022c1ed97199dae5c62b8dd7171c5e0b84b8d48978c4a225cb3a571b9bd6022c5f5571985c63daab8bc2df1e193d6607580e91eb15c5637086df1eb33b44b188f58abd303ac28586df09b54e7603e95e90bbe17749ce82b6abd308d4af488290bca4ebc15b55358c360a3c7509535196957a6af48234ae271f4c36d570d83c6508a0c6c18d2e195c460a2821302cd063e0c7875d07cd0f1e1e3821708755c3e0268462ae1b0624016570b878205aaac7c4dd1c36563c2a687a70e3607ac9c8861109321632abdc1ed0b1954460c795108eb30ab4abd47558eaa1d6430857098c4a140c3b6967494b7005c52d57078d1e1a442c257058dfe22dc48156d58f9e5b52b81c1c72a195c06291949489af148c1ea417b8ba6173c0ab84ff0ad205ec45388b482f717442e980eb09ad020e9d78083057205ec3ea56ff8e661992b7ec7cd08715bee3418494891b189c24656f9806201c2b7bc7d72deb239476556f38ed61874355541d84225072b78c42b0e2a1ee2b77c7050f5e0db4121830aaddb10643c75663acc60b84165908aa6df4dbc13656e18e361542aeac45109c25322ac0c3df2b0155ae36393c92dc20c1aa92c1772a4a55acaea55ef8c4a57baabdc1772af65492359c6b327915bae8c29167094645e2b74c01f019e09ac9e456e78fc65b8c24f46e78dd61b9c3dc56e59c961f8cb71c0cf0f21437e86f90eb2196140487256e1819e0b1ab6fc7d32c855b76324826a9ddb1b8407a832d1dda1362b6dc121025e5322b6cc7110e1e1842a2cc7d107765162b6bc7cf29a21c3c39d56d58e261ce2b69c679288959963e6966489d7026c0e640778d5e5514058407589d61632000c077000201d2b68c40d2b055b3e32787b8ad9b51840e756cb8d32126ab64c7a90f3a1b6ab59c6690ce2509aa06c79d0f4e1ce208dc66b0ce6509a036c0dd05c2503403641158236001408a5693850e3c22b2bc0570c2a0a54b2b569183ca4f226b8c0eb01d24a1a681cd031ae15a2e28f8e10ab1b00ccac64db18c3236c29efc61d27bd36f601c8dbcace7189cb595653838e5a42666c7c3199959263e69692abe71c64b4543358e320cd2a90c3972a41386e38b8e1a9e1700dc7854f098c423c22af3c7192ca555c63a896729cef1c5c73b55538e3e5922aa4c6532be5357634a94249aa717546a9472b81d61caa6aac2db2bcd34363c2835c96375524aa9957094772c6c6aa8a3b1a1935561cd839f16c12b262a284f494770e645b94a358a2e318a4b7cd551ab925ae4b58a3b12dd25ae564896b0abe28d2564c5670ab625922a0c54115915b1e2be8190ad8b2cc464e855d19312cce2aa856316652f2eb628bca85ab47e416a90ecad8b0bc416d82ed20ad2f2e5e5905b05ae41f25e5c2ef17955b0e39694e09887311c621855f16414f3e9e791610a2a13ec8c056c1a92a16f468956bfabd61c0a2c4c1eb0b11355e2d085ad1aad06ae313804303555af628590c2ad7759fc82d54e18c46010428f94e10e0519363268266a33714849de4b1fa3362c8c2ad8b1ea337159c8cd56b997f630241c88bf696272fec589839d18112f2e16e82f123392f065e08bcaacff46fc25391c2a78f4f1c7255213851609d490955df85ee35aa9c2d3852cfe577aa06d40d0461211e42380709873188c8fd4b1b963630e41ce8c26ad6f) (q (ReplayFast.packedGroup 6 0x46ac39682ef051e3a8445d882a8227044c2f7862b88fe11e494b45ef896a18ac08985ef09ee00e430a84791fbe3b0494c4d5985ee1f625f9c6df2bdd17be77185211e05044e31584f70072044c29085ef17e635645768fe29ab303ac570c6df0c7a187429b872d09b22b844544bf3946a027423f8fe6946b11fc95245ef8c56044c29084f7255202747f54113896a4abc25a8fe5096a044c256929d012e48c416e862b09ee015c51a91b102ae17ba51ac4b500720434350809b08fe4aac0ab8bf2822718ac27b8039021a12b425a86a1013628d46ac81130a424a74957869d02ae48c416e8479252a015c2f791b108fe4aac5f9c72d01420a5c937834b0f1e49ec0ea819b0ed62fccb858b108bdf18747684113822617bc771c479252517be0898d59007211fc57692a4822735643158ee3022502760ab80eb089200e404e411382ae03ac22484f7007211e494c809d80ae14dc77585ef0bce11bc449880d0fe6004c089809d00dd3b8e6ac81570c5613dc01c861d0dbe11e423f8eeb1dc64a5a775c15701d600e402b853709b23c344584ee38e5a2dda6acc62b096a28d47f285210d0213dc2568fe31fc23fac22480eb0d3a187436f84791f9211fc7ef821f1fce14dc31e8d58946b12b451a862b1dc6148424f929a9dc712d4256849f25393b4677591971062029c4058114946b12b451a849f1fc128d631584f7095a3b4451a86df01d614dc77984d9116657f2768c47908fe18ac27b8039252e4a6430a8ec18e5a055c5bb4a35893e4a82315c4ad096a4ef47608ee30032038c01284630bea18ac0ab8ed1146a4a8473592ae9da346c473591ac8c573b8c00c93bd1d82118c315847901c600e40ab8ed109fe3bda768ced118c646ca771cf1d1dc63b049de847f08f23b4495291b302ae03ac6314ed18072055c76891ab235e015c29b95fd01d6224c786c80d0fe6044c053806e9dc73c347718ec1277a12b4a448eb10a6a3c62786cee31d8212d479392a3291214d47864f279e1a14dc781c47925293bf630a94890a6a3bf47588f0323613bf630a8efd23593c767718ec1277a00e425684b502ae13fc77b94890a6a3c347588f19a35a188423f8479253e3bf677e92909e1b4ef48d8862108fe11e49558f03a52a3bf614796f72bf93bde9de91af05de11fc23c92a525263a841478f3f10613b8e25685f708c6005c77185172542181424f4ee38bee118c00b8605095a3b8c779c47f093e4a7a771cec102ae17dc23180170c0a1b749de84ad096a3b448d891ad094211e42b791ab1dc639ac8d74ee381d6136c45997189da3185401c82ef1d420a3c418962710161fc40538073001a044a760d3bd08fe11e47f38fdf0c7a3ec43108feb27c61cb4570882a9d6315e42794ead84a60c2a400c13910025482751c2db0d624e84a2f4e8d82ee0fe40d443c78fa20f1a730c28f281d393e17b8e7098bf0e7462f4b838bb2550a5aecb3916ba2d9c18e8a6296bb2d7459c8a6306362e0a717c3a504d5340633e94e496bb2d745b38d0114c538762d59462972b1a9c59c4b5d94c62e541078b9916720c6c5918e1d161e54ec20483ed16ba1d24a828b729c3b2e640c9952b285a2e6459c8b0f0b5e51bc3e994fb16ba101c4704deb8dd20cf2680c31d16712e0eb248b22970318c41544b778dbe03acb0545498a9211da5b5c6251d592d662f08f02968b108c09c881c9663164c24285778bb655642bb454194ba150458e831b166115062a08b85078a2c1e33d873e8a832974598831b14ba59bc5838201166202945c18d0106222d143638b6b0b5a233c40a94fb16b2226c3e98b1d0a8219f4a7286a1097612f45bb96e508a612145c09511282e150c2404d018f8634042ed4dd98fa610e26d7c7572719367600b82c09a03159c2d68b6a87630ec467cc7150e81257eb5496b692bb257c4ae802c99d3186c1194ce5a1da1cbc8784ce1acaa07ea630c6090bf61ae262fc39719ca1bdc6744c5d98ba32441f98c6a98bb0ff41f78cf8841b08347a44c538c3e186431193629873186461c4c4da7a64e225d4ce5f2a92554a59ec67b0f9e0ed43a04b2786660e02592d55103992abea5a86da8fb31f64128491f81ba02ba150c039033602ca03bc2a11e5601dc17482d11a02376203bc09f00ee3b8c13c82a11e5610b45578b2519c2247c5fa4b25885251ecaf88f1d095a3762557c0771dc6027c13c8bfd123f0a8403b8ee3155e1edc376891e955f027c214842b085a109c6288c5f19c20d8416182c11d8218149d6491f885610b455783912acd0c4e6308c770722323a03bc42905423cac48f947b2be2376478e84ad164a2c9c03b8efd062610b416182e90d020d2c78c8e4e964f109c1508f2b123e57c46ec82e9013e2c942158c5f048a2fec214842d058651ec78e84ad0d021edc3d28f190db60a7c727407785d20c5c63583f107e601da592c2a11e56247caf88dd905d210a4a3d8f1d095a10b4629491f85423cac7518ce105a22c9477e834d164a3bf4795834b1c9e247c1254b25885a10a4627842718a21eb43d283ed07e61e2462e42a18852079c0f7842d084e0a841f696191d4633841668de918a2313c77183cf07e23b045d484eb868613ac16442a19b3a3bf4b0c8ce11d46027c0fa81e7085610b415082cf05960b247278ec106a20d2c70e81651dc605541b08b3c8543) (ReplayFast.packedGroup 6 0x15749378a2f0e2628a2937c55d2ade28a2918c213024a0742333c5f30bfe199c55752098cf25b527b7cf6f151d41a618d831915952eae9f4906894d32eac18f8a688b6b16d45eb45838f72160c8d647818f021dec3dc4e839d06172a902d1c904fa46428dcc7c3218946c63e9944ea35b1b9c27951978efa3c427b8c2050b2e52f26f7cf71096637ba7a8c4b3094e3d4287ac5af040a518a860d0c120c200f48e850c18076010c86050758af61d7a775d07504e23baa83ad07505124152346c68d0d1e1ee27b7c31d1861034e55980d29dcf3b9c21e4f6b8c4e4f427a7cbfd063a309a536ca6d1e9e2b5453cc3fb14f13d7e36586110d261e42706c31b063a30ca569cad315220c645544b1d8ac22c7256ece0d15b93d663ce86f0987f1dec29947c98e2a57123a0c7c90e812c865908c470aca30fa58ecb1d0ace31027a6d61f180d3d262db952496832d047a44b6396c632327a4c7e3060d3d0628a8aac9e7f5ac4b3991d90c2a475a79ecf3d229e144c8ae4f3d8a2a145c9794c4389c214ba58fcb1f188531162b0855518893cae96284fd25993c9e8b4850f22c53c7628a851323193c6639692049e1b15e42e34f038b96171c77ec5790a5d3bde66585c695c31a4c5704ef38c463b22775c27d20cd316e226847118b52b3e5678ad09dcf0794185433386664f82771c04108b13b4e2099478846f0a2411b4ed18dc20cba760ce3f0175393e2b38c8c9c1b2b6c2b08ad69c13159c5274d7197fa31dc18f8a9c99f746e439691bc8e5713fc3954cb3879e33ec15c4c4d85ee0f3c6274ae19dae0b0c047830a95930a14556c6271dcd06ae14281aa946b08142cb85da91271a4c6da484d8f965392423c1432c052106a7581148bdf05c436d45818e3e2ab204ac57919dd01ee2f788fb00f612cc2c091a9012a09bc78488310ff61fc441493af05de188403d84b31fba00c42569285096a037478a807102ae056c00580ad0fc648bc3428d871d3a1aaa2c0c09500f612cc4209267053e0a642c0928a908312cc03d80951fba057442387e9275e23bc449826f10824a2c30a96fe90830254259807b096a4a24256928508fa0a6c4209282908f09bc39ac0dd000117be03d84b31fba00c404a826f0fe620cc78491a90bde4a2c23e829f25063d5c93345ef896601ec04a826f10663c248d487f31fba037442680012412057414c926684ff015413f4095896601ec04a8fdc8b03213490440958b021cd4259807b00ee3b0c25a9289095a4a142f792870af202440818481093a126c04a8605159207ea269c05708921f5c3ea84d32bf917be03d84b3251e112426584b300f616049458615095a4a1436f85ef25061f8c917872d0fda482431f82830d524ee23f6cc4d299917be259807b0b0218ac9454581896601ec25692850fc6160204ec4ff0139160603d84b3245e01ec259847d25063f7402b803101ba1604038806f05220a1c0ab926723520d3c896458180f612cc7ee847d2506015c42392090c92037403e82dd043e1114018873500ee3b0c25a9289095a4a143f487ed275e1f543fb85ef1ce2361c07180ad05ea0f340c9826900c201740fd85810321211e06e8031108d1cd6259807b095a4a1451a847d1fba4a0c01880dd00ae1f8c91787352412211e13d88471c9d1cd6259807b095a4a1451a8ae10fc60ba40f286490e6a007c13481710f211cd6259807b095a4a1425a9289146a3f7406e8ae108fa4a0c02b803105d201dc7618cb30e6a499c14880710fd620acb4986f323511cd62bf847d03c6058c24e849f0af2153434a8735163532ce03d84b3095a4a1425a9289146a3f7406e8ae10fc648bc03e821f08fa4a0c222805700620ba4896815700de1fa43f693af0faa1fdc73880e31ae202b417a85791cd6064ca4085c70b86181472f8f5e95c301ec2598a3508fa4a0c7ee805701ba00c425a9289095a4a1413780710fd21fac9d787d710565a4c8d4829b108348247278841012e48ba51ac07b09660ba40f284ad250a4a2c42692090fc6524c51a8481299a39ec7ee93e101ba0ed4947872d155128d6aa48480909b01ec2598615095a4a1413e863f0cbe23949d78e4f0fc648ba420d4130a6e360c943427f84fe58a240fc841109a0c82315c03115d917be25684b300f64a1400f809704d248bc17a8e708aff1a642bf84a08123024424e43d58a6e4a0a09dc4fd251d044e135948100ba1e4203dc5ef022612b425a847f00f64a74898929f1fc253d431992a1235a1cb4177953480f711fc2f7811300f644dc7cc8615027644cc45d913a827717bc02b80310c2a044c25a91351c1a382422284cb0a4215e49de8e2121ea445410d82ef051e01f43428e612dea5bdc3ea80db01aa020cafe813b01ef03dc40f407b88fe17bc23284ad096a013403d92af1fca4aac30e88bb2546149407f93bd08c617dc77e407b88fe17bca7a85270c2617d42fb863307aa18ac51a91b31da63f9c959803b0a6e13f436f807b051649c4570882916d60d3493e4ae1914e13542b7849a80f714dc02b803b043612b4784882910621f5c453807b0fe211bc23584d91d8a01c432080ef02b603546a9462b8bde18ac45d91b51fd60a3cb7b9718917714dc31e872d09fa2b84006846f0fae32ca315d1af1fc60bbca9a872d255117be08984b50c56185423c8fdf225e4a54a7a86332532)))) (q (q (ReplayFast.packedGroup 6 0x234e226845111b214dc8d588d31fbd23668d78fe311a70a2c556489d889a1144934926d0a6e4a6c51445c9a95617241ac813b1382227444c8962913b0ee41de84b90632267a2e4d4ab027600a4303889d12c6172420782c711a5172619f860b0056113c22885c9089a113c228888f028628a40b481e1042628ac2e2855b0b1a28bc33c946891a70cfc68686771381227609d8899a4de28aa2e4c33d2a2210342e447bba35e2b24936413b8276144c27d844b08a24f3c1a392a88277112c22893cf068e112c228813b250d1e560f887b88eff1c541c1477181ea1c361e7832f272e517a383c12d0a5d1bd60c183e28d9310ec682452b825a14aa35ec3f10971183e08782c48bab1a0c25286ac8b0f1c5459e45858c3e551a2a9c6270469131e2c9881a8977244c3c98a348973043c4ec44b7839214ba204c131295504f609281cc821f043c09e840906be008c300966f131212dc13593c9097207944a683b91d7912e6225844d0ace263421fc6790901102609e810f08120e9401486070d8e376475e840703ca12e2204d66f12f10f0e10b8ebc86070ddc1354191842a56ba09ec10f0606064409e43ad8ace1574513929d1445080622684510ba617544b09291144504f620482010c1617e43038601089a114421f89bf13a2175406384bb075a26b4211968f2a56233446c84c7168a1f944a88137027a0f0c4e1879f0aa5131e227845102f205dc4e29511136112ee204843f032600a400e80b70b1e12ec05389bc89772644a6389bf018e2744100860b0bf2181c300968f0f7e0384035827b050e254482a83af0c1d10fe204843f09760c6c4d244bb8b1e0294100831b089e11444d384012a56233c40a8e8d1a622654a8889a2887f1f4c2fc86070cfa5282205c1930b8d06460878303032600a430381911d7a37640f2840b058e524a0c8d6490f9a00a4303844f08a210fc21e840b0efe0b1c0c8957b292510fe363842d03ca07a425d93c90f720ddc3074409928a1f4c20480230052181c300801d126a02dc21f956b058e524c0f2843d2846131c3c28e951c5d131e1a58676887f10240118601089e1144a8884072a7237640f293c9087e32e422a85c6887f37641e284c7128d1026a2c8409128d0c0e0878303087d131e4a287d329b256ea21fc43f128a3514496856314ea24fa21fc43f128d131620a96fc887f2514204c55b12824a6cadd4303821e0c0c204844b08a204c42954409882e131c941821500461804204826b087e1312204c2150052181c2c39423086e1e8420485848b0f00a436481ed042a181ca6d84131c021e849b88585858e0c1a263d283042a105cad784c58bf200a4303844b003a113c22880bb0d7249c460e8a1b1442287c4de859b0dee4d8417490de8607043c014801d01720c0a25fc79d087912ee01486070f521d4c25cc2c70f210c0e25d84b7097e13143e680230c0212e40c8840b08aa3764a9c8cb92d21064601580230052181c300956b058e0644135949303ca07e40f9942306ee0c0a25cc0290c0e1d4c3be82c7097254e2262c44f08a23a6a25fc5f90c0e1ae225dc4b70896113c60e899d063626f225bc4b70bf2181cb2486b889730794a4944b78fa6340222ac7cd0816544c8804421a1d6037481a410f8d8e282c49e8a031402112c226844f08a2083c2c2858f0b0e2824a8889f708aa043c50887bf0e92176c467881511fa12dc25f8421141a12e44bf85bb140a1bdc3b884a5263d12e60538e8c884319e450185850b1e24f4107810f14221efc2ed88cd0b0e282406385d5097227b49628451089e54444fb8421027a1f942aa8177140a16ec4bf44b98e2a12ea25bc5850b1e24f4501820f021e28443df85db119a11442278587141254444fb85d52bc21c1425b8a0d0972281c38689ed0cf212ee3e7968689731c14ab744b7889a1144384870713da223c503410f88a2113c2c38a092a2227dc2eb85850b1e24f4500842d0f963a443a885b912fe1ee42c68a05014e05dc0f081eb096e28343e181a5021a043c0b3895a896f1c4c2aa8a0688ab161c50485850b1e24f41078a031402031c014801d089e11443ca8455097212dc3df84c4896f24f45018a010b0a163c063820f0f2a115425d86a10972161c5048029003a113c22885db119e205425b84c594223a442dc80b9140a13ec86b44b788a2113ca8889f70b1e3a344bf85bb1ba228143ce94e50cf215845064455940624f40638a01041e16142c787950b0e2824495844b089e1144053897f2ae216ec6e88a11140a1d143df85db119a233c44f88fd098a131c32086bd08aa12cc06e900e88ab11042278451096e1dc422a85070dee1bd4413934d11ca1b5432d934a8b0f16142c7893d041e280c50080c7090a1eec35087950b0e12ea3cac899113a227c4698795098d1eee5018a01090a16142c7893d041e031c22790d90f76176c46688cf113e22fc44d84c71d8e26dc9c5879913ee02a4508891321ba25fc173841121651eee3dd87c329ca19e450650d98052007405d4585927a2804014801d0176280c22785851412164c24290d90b0f02a44db4585889e1144a8892830b0e16144fb897f03da1d44a498a1105565062962d29d140d4a8e0f581e303a14a76389956ea53711342289291828a1532941c1850b0d276649e89b706222762938c44b089e3074509526f8ace) (q (ReplayFast.packedGroup 6 0xf1e1e38a2b0aba258a1e3c5550ab225b20d3c135089e11442488497034e13dc2aa85590aae17045238a4912da54441e384c313f9069e24b813501ee124423384db0a72157429d8a31034e28ba29dc0f70812119a29cc4091455136e2af855b12da28ac5248127042607340f5818302d227f41dc84c387e612e224bc0f708ce16fc24b85570ab628aa24bc0f708ce16fc24b85550983291c21fc44b089a10fa24bc44b089a10fc5174467931215542ae89830aee25320d3c963078e12e41fe89c0832b11342278451269a14dc99f40f781ee069c2ad8557026a119c2488195014e2512248c4c30a76129c38344678ab628720d3c0f706d628dc2b087c31452286451b82050326163c2278451034a28fc2e39511034e27ea0d2c9410b7228cc0bc858f014e1b240d2436f889611449e742d38a6e455207bc36b026a114407b82d306de130c29d8707094e284c27d851326110dbe0c9844f08a2119c5178a2b24de258c1e384b907e20dbc4fc44678326113c22885550ab2291c4b683c709720fc41b789fc85a7064c2c7860b0bf2181c300844f08a228a451e8a370ac625941e384b905a60fc44fd836faa22170a169c6070c0217e4305856312ca0f1c25c87c705a60dbc51981791ee10dbe102844f08a254444fd817729790b4e225845109fe145497540f786d6163c227845106de03dc51b8a33040a54442dc89fb147e069e3648e9c81ef0dbc27b81350f9203dc29d81958052181c2258451032a14dc83190c31c220fec169810f058a420a0cac0290c0e112c22690bf20be384416983fb0c1e420207bc4f7089611342278451034e03dc0ca84db05d74c8429b9316832b1134227845123ba14dc8f340f781ee14dc27b844b089a06548e7931f05d600ec5f9419580fe113401e84a708ae21fc44584950bbe17a4a2391e505d637ea07bc4f70896113422880f723be136c98c40f780fe066c0ca82050ba6114429e853f01ee1efc2008467007a129c708845723e621fca23888b1185119e03f844b08a2474c790932f00761d945b595ef105217a4445962d092d03de225845101ee474c997803b0c4a5afc5b540f780fe174c2208451007a129c22b887f110a222c47184950922177c2f485eb08ce130437c87d51ec203da26dc2eb1c21069e10284f70b1e113422884c300fe1c1c01e84a708ae21fc442888b114e238c24a96fb0bbe17a43438689034e518c37c9308834f08142e984f70b1e14dc29c84db1e0203ac07981a71026237497d87bf0df11c1e225844d08a21c1a3e4c44b089a113c2288a412a2216e44fe8a1d14920fe4261853b094e1c1e975853725cd0dbe1b78a2506de0dac511836f0aba112c228852f025a2582364c10d295514ee2268451216214dc85a436f82f215bc0c9836b026a163c2e38395148e28dc50e836f021e12e44f283c712da07fc29d436f890a130c30585f90c0e18041b744c3889a113c22892f50a6e4bf21cac1790896114410283950e0e130a2bbc44b08a21c1a261c60b0056008c2fc80290c0e180400e896512ba121429d8955021e1f1c2ed8577119a1e6444f88bf098614dc2b9453b890a109476f86c1019a22846a988c10a7615ca1cac20502f2174422584510aba28f450c852f021a0e5408784b913c20eec76f80cd0f9222945a289ee872b08140bc87c7297a0fec4e1436b826a163c226844f08a2223cab7854d253a4a6c382879f0f4e04dc0f581e30b1a0f5425d836b10be1b245218a2710b6263450f8a47090a0e5242dd29d089a11442a6844f2ade07ac3d3858d14864a6c4b88705026e12ec1b5885f11aa291c400c563041649bc2df95bf14951b2609a844d08a24a6c2a681e303d61b242b3856112c61eecac5894c8f77163c0c982728d9304d42268451253615340f181eb0b1e25b42b28a2b2b1609ca2e4c485288112ee226845125364a74447895713e6159c4f843d587161b221cac8d510ea12ea139c273089a11442a6844f2ade07ac3d3858d111e182c2fc86070c02159c4c489f1148228940ff8179084654841cb85d11002216c066887713ca043c73f836f87f65a3a139c44d08a21534227956f03d61e9c2c681370e0a4a6c94e888f0a6a00ac0118029003a25a44ab897112c225344b6895d040a05e43e184850bb62cc446888cd0f32217444f8e4106de3b7c2618395112106ae94e85650ac6291a09dc44f08a2530409d89fb2a2228ca09dc20302f2069a09ac13b0c1617e4303844b0c02113c2e481c9026a0f541a3834d025a09cc4b2889d11a61eec8da92a121364a3c25381aa8f7717240e4813b07aa0d3413981350c0e180409685f90c16259444e8347089611443dd91a921224a1c01d86df05c257ba3ddc6230f761b7c37f9447120200145ef48d3889611449399267211a49b401e96aa913b159c51b42738b9204ec0e481350b1e04b41a68347021a112c226844f08a2223c94e8273131a25344bc839724ce423493584a7130109ce94e844d08a2223c4698273211a469c1708e1084e7008c3008d05085e101c20a810f04da227439891b5241a09cc55648d3a53a1134228888f0896499c9478d050e62101c20a889d92e2292c4ff81ff1d390f561a3834d07aa11343dd8537235649a494c80430e625aaa3ddc4510f7504d6015801d026a0d1c1a6889d253628a446983d58896113422883d5250d) (ReplayFast.packedGroup 6 0x24dc05b8393014a01ac7c1444b8452088c1ac44419a8a10fe114822313ce1bdc4ee815f12a604b41dc835883ff16dc4ed415f93ce159c4f140f783fe057c07b443b8452089c20383e303c212fc1f2440b8ef21e4c3bb440995222a2c2ad8a8e87ab0edc76943c785a2133a1e2c5e51c650eb6a5c879686df01041b743958e2219521b7ca1508b50daeb538feb0dca40ba1a9c51309fa4caa102c50f0a1a13e499740e1840a16b405380e085d70f1433d82a284e71f3c71e4203824a04b42e142018f9e19ec39d41d98f521e2a0d5d2c3214d06a63d3878a834f4d5ca589329095a432a0d2cdcf26064bc4251930c832b141c85a413d8c2e20d209dc8a7026b2404b3a410f86620d5a07bc3f9297d03265ef8900803b112c228801d01924a6c07b810f0a5204f2087c0f701924a6c94e819481ef1144064801d25364a74225896d148e15942948898819310fc0648577021e03dc2338a2a821f03dc064801d089611442aa855b087e14ac51740f781ee0326064810f146d032600e8a750191043e21f810f12da157c523410f8ab615744b8401da1b2007207bca370aee04ea014cf2b0a2613ec96d40238dca1dc200ec60b0bf2181c3008029021e008c00e855b0ace15dc4b2401d8046043c014801d147a15742bb89708197084c67381cc803b043c00e844b08a214bc1a780ca804755bc3d3844f08a211342a681eb0b1a4a7401481350ace290c1d6929b0046223c3cf81e307aa043c00e844b2b16263407b84850a5e0d3c1a4843b25720f9ca4f4135889a55bc22784510a9a4a7494d802303c61e9c0f5858d021e00a44b8896912c21f0cac5894d01ee08143dd8179064e2cc41f3874b12b1043e014843f026a043c94d813d032b158c0d2413da4de258a09ac5550ab628ba087ca290ac228f2064c60b0bf2181c30083c71452158c4b2402380520074225845106a252ac9e7926f12c64a6c0118a28805303240148a37003a112c228852f025a25b42af834f148e032e39f867f298d00a6064801d0b1e112c226844f08a255bc2a6929d253612ec3cf87a703d6078c523896d072e16345208a25143a00a42428a490b7e2624139832728aa14bc4fe8351069e4ae421d86bc80531d84064844d2ade113c228854d0f4e07ac2c68028804717e43038a131ca6008a064ca2b019228dc94e929b148e15944b640c99456155c260402b879205aa00ec44b089a120400e802b0daa008a015c491003900a620485c68047112c22684510052008c01584ad0192430a014c44d08a200a40ca84a721c614dc86940c98a6e42fa015c44b089a113c22882ea804712cc25280228053112c2268451265a14dc98e4023889a113c22890cd0a6e435a00ec135253a4a6c064802b004600a400e80cb12b903de94d802b004600a400e895d253a032e50e8567143d032607b8135027a064c226956f089e11442a681eb0f4e163425d8423026e4a6c94e858f0882112c2e184f7034e07fc0658a471486289c24290c10192231445f88a3119a574c2ed89e90f8e043a065c1370896113c2b38a41144a121486081790ba207fc21184410192232440e80c7128903260bc8221122615cc3cc80f52bea354c45880c90196004a0d3c2210882112c227896d12e225a44b082010f8608140bc8485146a430446688bf0fca15cc06480cb01ea22acafa413da5364a7409e81ab12da06962b08970827b1134ab7844f08a215340f981eb0f4e163425d8423026e1c1494d929d0b1e04f44b6894d12c625c44b4896104021f0c2df848512e61d1c0ec885f11be1b044aa810f07225bba09ec327027a159c29c8988827b1134ab7844f08a215340f587a70b1a4a742c78a47131a290c5138801119a22fc76384e713fd04d651b8135027728a42b0843f147904d609a83ed027a04ec51e81a5130a0724a5541a5946e28fc3de844f08a2102ca8889fb143205dc8628940827728dc09a83ed0b1e182c2fc86070896180422881a5097210242978985021a04b41a6813b12ca1cfc40a887910fa19fc4d041a5827a28fc2c7860b0bf2181c3008d4512ca082c217810f13c20fb42258451080e51644fd89850a5e270c0868758827b0fb42c7844b08a216fc2dc852f130a28dc519810d040a05e4a5e87c7082a12e209ac13d097204d451e80f7064e182c2fc86070c02069444e8964834b04b41dc8352827b28642048985026a28f43e2813d147e22741ff820309ee03dc2c7844f08a20694519951113f628dc3a49505138506961ff82030f8a0c9c0d2963b07161cc43b9810d06a506960bc83ff0406112c227887b10f2206447e813b035255f40748c632cfd04f62048985146e069450c41358812261407b858f0e4604f425c81a7026a28fa0d3c32707fe112c228852f06aa04341c5813b2aae58ea09ec723081226143e8813d147e0dac0d381e1077610ea1b5c7bf146d069e20489850e4610bc09e8a3f021e278407b83270b1e00a430389c3058a10041f18bcb0eea27ea09ec58f026b16e451b8a33072a288a07bc13506d603dc0d38985081228a430585f90c0e18041b7813d12c90dbe2b18a36827b084c1b78df302790dbe2df8a290c0e18042fc860b146e158c4b2812506dd124624885770985069e07b81a7092e130e01580230052007450e855d12b9125e2488981024e52aa248ca1d0aaa284a233c557148d))) (q (ReplayFast.packedGroup 6 0x17642eb85708b3b16642f5955b0daa18142ce45718ae214dc6b285ab1ac116762eb85d9278213d405e858f0b3a04c416c47378c2e186c73645eb8946111c2cc86d501461a4c2fe86050bb2175c752821f010a17ac9e08015005e011402384f50e6e0b646cf8e511e4a3c6c02b943f11951d1e36f86e10e133c94b188ec28bd7128c2cc86931d4a087c0fc94930daa18142ec85d7278202ec27a801f1e4a3cc422380a30cde17f434086170dbe209c41188e5115e197c58b826f051209f40e98269232516663d185990bd61c1c7a984a31e591c1e25784a91e3d17ae2fa86090c0a11fc2f545998bfa175c5b69431093a166400f8dff0e6e1c1c25a8ddf1bf2379c30e847f1176028a383c5990b1e37d423f80070b3b043429645998b323cb425a8dda8b3312bc2588df4845f175c1178be117ae16645f4422f8bae16741178d2a851b0a34145964e850329141404335a8e62bfc1f98b00831359841298335047608f40c4853d0c011be62d5941c8def2c8458e8c410ac62c8a372d5491cbd1b2e29b815701d615a445a87d7114e243222bc0410946115a364c6e10c3a1dac342870112024ebc0b78cb287af0a7ca2840818c4e010c28380808727188c28c84af0ed21f7c49042f98a4a2fb2175c33d067e51da0bcc5a302f104de26e854c804f0bac01380d70d9204da013c2eb004e006c3648407135d0bae013801b127224cc20383d6804f1b2c06b8393004e24bc4a1893305f20f5cb248948804f035c111822506220c5c4e389b305d6576401346cb81ae1b2c1eb813707ae24ca365c41300351b2618880d68d835b145998b370ab2328a35ed4b71ace25ba02fc06300bd1a2633a866d09811a1e98084a92615199e3e684150f15199604b869d0589198e5458417185a0c74601464b86ee1c8220fc7c10d4e0ff420f410f881a043a0bcc17928e258e4b1d4611859e207c738460f81122b8a306c6650bba198a305c0331d15056e06f815b0001181e32596ce803b00747af4603803a199a300c01d2ae517ee00e87548bf30074ac745eb803a2aba0c6c01d0319177e00e8b248ba70074aa8411b803a046a2e8c01d2dad173e00e96d88b930074b6d45b9803a5aca2bbc01d1aa115ce00e8c12827f007409f4553803a389a2a4c01d2b4d047e00e811e8a7f0074a0d453d803a1b2a29dc01d29a114e600e94b48a5700749fa44f9803a4fca273c01d2885136e00e9426899f00749c744c3803a4e42016c01d0059130600e8610892312448fe44bf8fc6127499196e289771da435744b9a7961da43fc87fd11c623ec38085e926c9125e17082e32191124617082e321e1123604f866103f50a0604f8e630502391a233c67908a31c4ca22444f83de1e521a9c50f06a511362cf85c888971d443c344418086123221dc0430aa510ce3278548884b1b1c75642118c4e30e2104c211041106260a38b2680eb062403a436d8e1e35ea1b3c08b2b010d8e00e82f501ae532202cc5d100b10cae29196c085f31efc43542b18ba61e6a117c5b31aad08b61c7952683ff04c40e741df8a2a210200dc0d70876006c1168311061e105c49d4137862e26ca05bc07b2121009e1b3894e8037006c21d82cd05960db200dc22d01ae006cb2489308037006c4cc80d68037006c4e3801b004e173c1148227045a52ec06b8425044a26cc4ba822f04221f1c0bb91ff245a0be409b81df10f610cc1c58361056226aa013c01b0452089c11694bb135d006e00d8229044e08b4a5d80d7062224e200dc22d004e006c05b844103fe25f44c38e9906c60caa0ffc3f503fd110618780d687af035c1878311127508b606b843b07ae0ab4116822718c2112c92543d7888210ec1eb80d7061e27d2225c227044610ec11680d7055a0b8c8ce4441888208a411383e303063702220c22d03fe10ea116c44108760f5c114822707fa100411686f512f9110621d80d707ae0c3c507443b8876088c112843e86db035c1118225044e467417b919085f71c2409c84250ba205f40ef944b10be0bec1b6443f8cfa0a9221dc3d713663a1406b43d787ae088c114835487af0edc1c9c93101ad0d9e2b389cc86c708a411183bb06a90cae4a5856713150ac611482250b0218342fd86090c0630643bf896a81af0ac406b43298e92084421185cf02ee54ac2d788cd283a219c3f2836307ad04de1148225026e0d9c4d583a707010ac6112822728410abe20c9230849313d4296422f845e25d41f889ae845f0fbc1fd897a845b26cc50783f713e9035e4d480d713ae0c7449b41ff8446089c07b815fa0b60b3c8ce40f785960b8483e40d7935246c44a9815f01ae264c111822505d5035e8d88953045e274c09c843f01ae10ec4ea8929044a0e4c12482af045a1054a2c89eb12ee0ac42259213021a07fc07b42b181ae088c8de42af87760922116c2290446089411391b724ca48dc116920e849346c40af8952845f0e94114822507060e043cf970c845b0ac4157832b065208bc116824881af035c21fc43b13aa26a41fb83f513d6105c4bb40d781ae25dc114822328b2104c4f3835b0262277437b841713d5035e1148223087e27ac2208953082a0d541ad838b076e0e9408689d30272264c4a9843b13aa24dc0358d9901ad110621f8e9913d510fe0c982290446009c112801b087e11044a983bb0efe274c4d482eb1326) (q (ReplayFast.packedGroup 6 0x529c3cc84ed2c362db43028cf71eaa1f4475d44939b76147c2498dbb0c321f243708ec9112a50423bcc755053e074c14c866105b2028c30c84530cde0d3c27b87c11b7614bc265872d26da1f22249c6df01d618644da42d9892618cc3aa8299053e088c003832d0f6a1e8c0f887b105b21de436d84790d263aa432a8ae1090f36bc26042d98eaa1ed414c829f0cc21e8c17b82d90db61d540fc87b505320c2c14f80a3069e07dc3d185d903d21ec42eb953f1b4e059c39c8dbb020e1cb42438485199d0b663aa829f0532198417b80a303a609bc2ce82d91ed11de63aa8d8d053e074c051826f0f6a1e8c75d86db0b3a00cc02794d309ee055c39687da89271d5414f80a30cde0a6433081d304de0d3c3da87ab03e2175c3bc8d9f0b3a0d2c1a08ec307ce03a4249953f1e3e1f445708ea48fa3111c10e80851ab11aa636f86a88eab1f440e9834f03ee07a40f885d702ce51443f2953f0696527446d81cd0eaa3bfc6cf8f1f03362c0a3aac7e5293a1f44a2888db0696175ca9f834f0ef2074c051861910da1d542538f071b4e066c0ab88408eab0d3c0fb81e902ce1e8c3d887390ea91f963e887a30f620d2c39c87ab0f461e24003832d0bae17042e39451069e17642eb87e52bee14ba3f2d45103ee07a41a781670fa21e8c2ec87b1090253341c494db07951f463169433069607a41a781f1039a001c19687ab0f46175c36a8b8e8f9b367ca238dba8f8309f43e047c98bb2175c6c895f71b551f1e7988dbb176a00d4ad9943d01e51f1617784b316c9173627d8f6a81e700d402a827500e503be6ba86df000e17346b7878700ae51d426c846b0ad201bc39480ef01e6031c107945d0bb51f069cf89268f770094163479bab1a50f4305479981ba015430c95df2872129c649479794c2297c2ad8a628f2b31146234793857a0fa23c3ce5d0a6e35ba3bfc0350516225a3bcc779008200dc6c047799c3e00cc6cf47779cba36a46fe4775808239923b9c8a714591dc629b8759116657d23acc53728251cde57b8c49063632ba333c6252d49166e36f86e10b3639722d1c7010bd251322cdd6311c89165e0748edc8b23055c0ac8d9489df090c6a782831b0908be2ec85d701c603ac2778f64832f1cf435e4007800e163c3d58197191a08bc3338d0b063a2b6a117c197000e166c1178c8d0b4604c42098d0b0b2e2dc42c883bd063230da2cdc22f0b1e07a40f8859b1af2168a2cdc7ab0f461e2a117c22f0e6e166a2cbc1530bb21ec41398106832f065c2cb46099a122f1a0cbc1970e6e001c2eb87590c110abe1db8ebc832f001c15785d9032d0abe003858f03e2175c2cb82af0b2e07dc71547659e2209aa304d5ad1a8116460fb81e902d10abe15785908b2f165c5e980070c121d663d882728b2f001c3d885d70b2e2f942ad82731a71166e00385d70b2234dc69f859b1a551d562ec81068e6f163c69945918e6e169c2c88d3a8e6f34bc2ca8d288e0f30f45b746f18f4607a4a1146098ab62f622d1c0070bae166469f8d370b462f5a2ccc50517b616545ea45058b2e16bc69d422f800e175c11785050b523452282cbd50b222f42243c5d90bae335c5a4855f19a50b6641e87f10c15001e3da87a3090e1b6c24382d90bae141424d858f03ee07a40f885991e3e369c3048de3000e0374086819d02ae073c0b38a4c8c13028c14a866f0bae126c024860926fe3964755861b006a3a9a2ccc2d90bae141424d8487096216646f1459d80aa015c2474599814618642eb849b0cde163c3048e590512010c32f88ed11de221c419845b11961464649448785b2175c282849b08fe1c1c36a8f5285b30b6425184a90f6a1e8c796847f0db50b6625184ab0a0a163c36a84870146166430482d905120a546c242d981461ed40fc87b105b2123c1218655061611e4a848d9f1ca23a9430d82f710690b662ff80a30cde1cdc32f88ef10660b646cf8d8500924dfc6c682cb04650b66051866f0e6e197c477883311da1fc447287d705b2371472842d980924dfc02b80a32e32182c16c8d471eca3974757872d059654d22ccc0a30cde236c6be8479052a377c02b8df90c2e197c47288ed0fae1fc4b8c860b1bce3ad416c44878daa028c3378027095614142cc88db0c5e11e42608d7d1bbe1b7414a84871b86074c0198157014237e2243c4470436186c32f848711c916662c785050daa1824051802709461ed40fc8599091e090c6df859c8c1307a40f88c8b0c621ae405e85eb883207422cec505270a0a94051866f03ee17640f487b104e61cdc32f88ef10662c7c0b3816d021a34f42ce8ea51b3e394401a88ca8b3b1eac3d8862f05f21bc426045998daa14142c787ab0f461194240862f0d72349405e45719c5602f2282c5990d261a442fe86050c1214ec0fc86d5292615c4755859d0bd61d5479a87590a0a322c0e28e591e0e3d54165876d195d1d662eb85ab0b263364655831115e51d562ec84770d97005417e45058b321b5416c85fd0c12181429d86910ae21a4c755859d0bb2175c9e084f51e9614146d380570d9517ae2fe86090c0a166429d86910daa15c43498eab017a16762c781e903e2175c6f18007059e04340ce81cf2b222ec22b8c5990daa028c2fe86090c0a14ec2c781e903e21ec42eb84ab0b3a236c23c8ddf0ae2379c75a8df904e6073c3968bee8ae3) (ReplayFast.packedGroup 6 0x1af2040c1d31b0a18941278007065a3a4c6d586df09fa020437f890b106610f40e98d85000e0cb464d96471afa4f8c6db443d83a636146cf80430f990206003832d1d2636ac36f81d31b0a1eac3d185d90bae52dc1a681250b8a1d843c480812c8e367a127c1d31b0a001c19684f71b7618941018d9f008656cc708887f110a05bc47180591d2636ac36f9675069a0d0c6cd8d9107ee557a02cc1d31b0a13dc1018d9f008656cc44288e310fe05bc4448d731b0214bc26587c90dc23bcc3e680590f19080e0e98d850c4a13dc003832d0a4e14846c08dab007e1b7c075820309b214dc6d18df108f6028c337872d09de2182101c4f7000e0cb42eb88b1114e203448093d70bc659d20f8c1f90b22080c27b81f08407001c19681f70bb207a42eb86bd0cc2059a0f8c1f90406074c003832d03e2093c1a685271e2e39b479882df1c21093e2c8824f0bb210f42768b8a887b074c21e8e6d0b2e13b60ab8e3a887b001c19685211eca39b471d80eb0a6e00d40ab865c83e307e410181d3000e0cb40f8855f087a13b42908f651cda38ec0758537006a197608b8bb5100a1fac07944ed83f2080c0f8855f087a074c32e443d83a6001c1968e930a4e3d9473685370f8d07c612781d3000e0cb43d585d903e213b45c481571c760d341a1852702623c5c1f38e6d1e622f9c21e8cfc89db074c003832d0ace13b429385211eca39b471d80eb006a045c401847908fe1f5cb8d8f4689db093c0e984ed0cbb39b42cbcf311c7614bc31394972c62165a276c7ab0bb207c41a6834302623c5c1f38e6d1e622c245ad843d87ea3842127c1f703d22bc2101c1f9000e0cb42eb84ed040607e42768343069a043421e859103a6001c19685d91ace1af429381310cba1d647228e511c9a03d401b8f0b288e188c43f888502de229c471832f2bea093c2af855b1619197601a865d014619bc396828f10c119762ec85910cfa0a1c58f44ed8cba10f42c881d303ee17640f481671ace1af429786f1006a1894276826f27f620bc47186ff0e5a3a5a276c1d3087a19742c885d903ee07a40b38d670d7a14bc37884ed163d1bc66fe8e5d0066055c07587771006202c453890909b23de429b8e5508f6028a336c6f11c891976003832d0bb216440fb81e91d26059c35e852103a6197433686f19bfa3944344c1571de519b62c8865d000e0cb474985d903ee07a40b386bd0a42359c33681570d1119b62c885d903ee07a40b38d670cda1a262478e1e8cdb18942ec8d6701d20a1cafc465d800e0cb42ec81f703d23a4c0b386bd0a42359cb1884cb03a639142478708887b16440e98007065a07dc2ec81e90bae178436e859b0dc21b7c32e81670ee6359c35e815708ca10f427a852101c6525c3a3443d8cba1dcc0ab80351d9a3a24707833f06e210f4051828f014110f63d181e9053a10f41e5459183a61eac3d181f10f620eac1df85910de21ce42f086dd0b361b8436f866d0cba1dcc0ab84650ef23b347448229067e32e4703868900421e4c19e47798bb2175cb1884f52d6a39d23b9c5d90bae374a32ec007065a3a4c1a18ecc8b2316440e98db31cda11fc32e45918f461ec439c847f0b211bc639187a30f621ce423f86f08eb3001c1968e5d1d2637f2378c1d30b225ab472880350c4a1bfc4858833050e4fea32ec48f1e611646003832d10da16447988e3b09f63a4c7b2459190da001c196851309fa387c7498f24891f0a1c55641f983d207dc0fc810d02ca36540e98e490b2200d42478ee50cba1fbc40481971dde03ac27f8116832f001c19687a30bb21ec429081968cbb00d40798dd71d8a13b61478e96891f189c7438eef2c623bec7798ebe83f307e47094465806a09d451c41f983ee1e8c2ec81e90f6205b40cb8007065a3a4c77781d31c92175c2938efb1dca1b7c04087610262171a0e9c65d08ca07e433e81d283f307e4247865d1dde119413784ed1b2a13dc019859101d6045c40287eb1d8a182c02a8dd68cbb07e4276848f1df6001c1968e932c6214847098ebf1dca1644779446583f2123c6ca87590f4617643d8873d163e119432e87b103f21e8c2478eef0e7a13b43ac8d95000e0cb42ec85370de22e2c29385911c2511963d881f90f46123c39e85d90eb22c7c2768d951bba028c2328ee908fe1bc67778efb09ee3b9429780371cde0d2443f87731d7d1196232865d84f6375a247c1f90eb2123c32e87b10f461cf42ec8291163d19763d881f90f461cf46dd8731091e17643ac8b1f03ee07a4a11892504f20e146f88327068a1f246cd853708623462247c67d03f2028c6ee81d30f6207e43d1873b01461bc4137875909da13dc003832d03ee19740aa803316ce2ce43bc87991e2e0d141c28edd16aa03a41b08117091e20143f588548f330fec1fe8b0f0b7e2e623bcc1f903a619740aa8033014609bc30b94852a9e123a32ec0a30cde09bc27684f71b76185c32e8d910dc2372a32ec0a31b76185c337826f09da13dc19387c90dbe197479b46f183f21bc23acc1f9142d124e0fb85d903d2124a3aacdbb1b56141c6cf4661824a170a276c1f903ee1e8c2ec81e90f621cf4249c16d0d790b6613f87e90fde1f5c404875911fe11f4711422f8fe6182a0fcc75504de0a7c0e982990cc20b6405186190082114c33781f90f6a0c2c1a78779092616743e0851f045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f843e38c0d054a11b4a8491a10d165a6c8cf80490176007c1d991a10ca23c446bd84d28d17303473d83b509a72b1c39691a488db30343e387e1010a0b3417282a50d9e1b5c137801b20ce415c7be8665102e1a4c830802501260b0c27384d320be11b482e862f0d721304328852a88db18f402b80370c323b2c47288ed0fae1fc4443846d08de01c473c89270a6a0c74188848509ee3304a44951089a7303473d83b527462b1a042c8190fca1f8440c9509233a087c8e487c7181a09bc9e08ecf2386111c34580851f6a0a9440e91c109a646fc02480bb003e208c1d9c26d076a0ecc72f881f158e1aec1888cba90471f848e486511e2235ec8e6872d158d207e60683b50766397c07286ba89a718f402b80370c323b2c47288ed0fae209c443846f0dba134c4938535238a13dca44481d981a1f6c3e348198fc21f1c82d88192a761b3c1db87e1059e467434982c3102e007c3fc8fb52436037453380ab150920663f0905b059e467440b80170cca470c7da80dd102612acb3f91c708f218bc23194f50a42470487c809d2389204e565830f15611f863f088130fca0b8417182df01ee42ec40b869301260b0c40ac629003619a43e986cd0f61204e3f087c7076e1f843f282e105be42e47c282df01ee0b8c17090bb0d260b0c40b801f006a186c14486cf0ff241c431f8055100320d432f831129491fe613486510a563c423f2d53b01791f86606867d181a1f1c3f082a5017a1f94a84969d19ee022c9bf86db0bfa0b043f3c0151e464dc23f2cc0d04de0b2c16f92491f9a186c01a87e70fca49023f3c7db18191f8616f82e121723e1401a8c0d054a186c13787e121621f9602b863d1d96239447687d70fe211bc038831d14fa157476247e185be0b8460687c71cf60ed4563872d21791f6e1d38e7a8fb3015431f8ed88fa3192400d88170d2618a400f8093058613049ba875707cd1f3639990b88f9319f415447c78f8e19f43d547c785521eaa3dcc733158d161e33d87cf28d2161c196826c8ba3166c05d424f8f9e1d4c35b85cf0406093c36285d08f6b0cb429d433b80361ea422f853906762bf23d8c4e709811eae6ec8c0c87232a6c54b839115511e8e04c802c8f33189478247958f2a451429091468f2b149c29292d88f271884312918c8f1b130c2a641ff83fe106a3c3c6851d451e0609683568ef317ec2c5418b83161dde0c3802c8ee7055414895d08eb31cbc79b82930eab240c3a7c8e70c191d1e11e86b88e870794a8b47418856050c0fd473da8ee33ba384c11d02520d8a378c3a92a5d1ba615d818b2a521e42373c62f00391ace143828920711a3695e93150e5e0d2493f86e10d1a4bc428996ac8d1b4af498a872f0cae0d84a28930d0e7e09340ae850f0cdb2ce4b0e8c9e802708843ec80130fc20bd441288590d020cbc1e682c28747018402e81fa8743148cb0843618c6653d423c8251a2b64be48058297006605540509314849b5144137866d26220a7c80592bd049a20f441d87f110c61ba43989314849b5144137866d2622402c14d921d00aa0a7c95e815d0c6609341af836124fe0d2498a915b0e62145c019860b0fde202443188b911fe0e8c2b59307061e14d41e9825109e257dca3b86370a4253f434e8910849b01541268311061e000435983a08cdb1a3437388e511da23bc0b787f10fce19b495e900b0dd30574000831d074519b61a7900b22b64c54336860a8dcf1a3430646b390c61fba346c72d2629051eae0814709e919be31194ee8cdb014c02b805525f2487432982991ec609aa330c51f11ae514c737465d8efa1ae202fc05f02ba055c87b405f9f6605647cb4007800e017a303c0070c0d034e00380d28c8b001c3464583800e160a2f1c0072359176600387808baf001c67045c5800e37aa2cec0070d65166e0038ab28b33001c3734597800e4dba2c8c0072de114fe00386448a57001c3a144ff800e1ba2277c0072b0913b6003853e8207001c08144e7800e54f2249c00727d51196003874e887b001c295432d800e524216cc00709cd093e00393d881f3001c07c4203800e1ee20fdc00703f507e63ca8c4083ef408480784b11f1507a600386e72919074e2df852d09ea3b3cab841978f9619ec3a087a70e2217443c440af8022001405740ef8c2e372a051d5910b3102061ff941c80b3190c41340078146001c0cb8d9e800f028c040838b03ee07a40b68007065a1e8c2ec87b108a636ec39e87310d7a03bc7498058832f028c040838b03ee07a40b687a30bb21ec46dd873d04061af2077c0a31b7636ac3aa86df0879028e04080ef0516001c196819709ee057455680a31e62149c71d8d491d2d028e04080ef051613dc5568007065a1894ae58465001a167402b95f901462dec23d85271c45065e3d8808107161e8c39e849281df074c0778dfd1b0a02041c581f703d205b4003832d0f4617643d8873d1cda1af46b3859b0e62149cb568e5081df074c6c2810d01de065cb18866d1cd9065e0e98d850102057407781f9014621b47288033021a39743bb80eb1d0e0b6440185e10f0e2f7a077c1d31b0a00cc040815d071607dc0f4816d032e397427f88ff100620143eb88a70fd622dc13f80ef1cd907e672886191d0e3974b188e6d1de639120f8d5b7105502060fc81f11b76093c0fb85d903d21ec4040816704e6) (ReplayFast.packedGroup 6 0x9bc0238243013e02f4a3c80bb26fe204c00f808d270206949de85872c3a04c456386bb10ee2094168824c834b4e0402d80470486027c00d886d034a07040e3887904a239ec41194cc90f30b4491f84a5248521b60c982cd05ce494c7eb925724be128c30c925b038e08bc893468da0161a349884395872a016a42ec05b0532011c121809f072a542405d80bd003e0f5443693bd0b0e58740988ac70d7621dc42e967d1fd921de166946b086232da436c05b053218c41ca86d710d7217c24048679fa23f4c2518fce90cb446c89184a3223d218e121809f09fe0dec430c6450981217e121809f1cf6194ca6693d327c21c7c322891090bb0e7465b481390260c741888cbc872b011c1ca8ec090b7427417492bc90ab2cd4420c2e927ed20f67c28155208920ee84e82cf246d09461289310904b3f340aa911890471c7c0a7859b0a91207673d84808ee7402c98892bd25e242ec981868d094e18643b9915a8fcb00dc330466382aa350a266c299090f0e941324395968e13221b7c2bd04c7006c11e848682bf162c051925924ba1cbc91d40f383da07940e8408584c600b202dc05b010a1b1c71f87c7010a0e549e481e52a7207cc02d86c71c7e03cc0af80bb008a0dbc33e867908fa059c2048e5f124a0f2c8db82e723750dbe1b7815f810a0e54a1080f30d260c940af8fb5237e464426991c882bf006c042842d01e61b1c1ca93c903ca54e402d8ecf2842224c3498325270a0a9436b80bd278207b42738e3f017601140e884cd1e2203440f9815f063a12040b3847716324824b3c805e899b14ec29595710b7e1c6c2f186630fca0c747a78c29185e133461547e595122a1c5468a85099b133424291e6872b016c04283950fc31b1c71f87c6872b016c04286c71c7e0e541b786490cfa19e423e80bb017a0054a9d826b0f33397c204c409063a0c6c618966b18651026569840906322b3a0dbc1c1036e07ea276c4ed06320c6c32f436f80b602143638e3f017601143cc80bd032603cc1b782e70fc10dbe7da91c9052a0dba3f0cf3f23b21f947df43958daa0e5220fd0f3234a19848cc439580b602143638e3f01e602ec05e804503260e547da91bf23921f8487c4395859a120402d80bd032602143638e3f01760114079841f05fe0e547d791a121e61f8630c87e0883f016c04286c71c7e02ec02280bd299a5c443298ecf0dae54ec00a93c1085a006ca49889303064824273853b103a14cc20f881f863a21a240ec183038207ec2198545282e2dfa20fc18303a253f429981fd09e64f3c9e98ae715ca2b3456b8aeb1b9216ac20f47b18f620ff41fd8be28ff30ff453c47e5a3f21f8614a822e8f63345c2008bc88f371fbc404811486df3cfc7da91bf045f14540ab958d06de2224006822e8f3303cc88282e721f1124e04584932a19197e537840115a915663d787a10e761322276cf7307f60ff45d3405b81e64ba436a805a85bf13fc1ad405b81e64ba402d82e520ce3df414a82e505be417423c905f0c7a13b432f861720d513b602b88e511da1f5c3f897190c16418c17c903c85bf0a54172874f20d5057e54983fd1505016e07992e900b6057c349808505be0c96314801b0d8e4f24369956b0cd207b43d8405b81e60b7c8c89205010a416c8e482f5064a4704797805b107a1fc47ad8fb4864b11e48df94571f690b7e07992e90daa03cc0af808520b647247da829501ba00c416f91bf239a185cb2c847923810b7e7da91c905ea186422980dd052a090c3f191c32cfe36c4ae88889110221444738a8504a62af4192822d0c1903de3e994d881e713b417182df059603dc92582e12176021417a8799243a09c423f92f12016010c23e92f91e5e224441e87f1110e03cc2ac95b28f3310b417f900b2b7211fc978862708fa4be402b80bd09261e6c8ad44ed81ee0b8c16f84ed243a4c44165924b05c242ec34592f109a6402a276c2e305be03dc17090bb0596492c34592f1010a0bfc9888289085a02f42498f4122b5124e04584930376018427640f78daa03dc3fc808b0f8e03dc3fc82df0fca1f8497792f326fe01148a787991056239c396860c8fc303dc16f87f90fca4dfc02287e09033084c43248159e9e2a123fcc6d50ff1200641a8f848ff30b7c17090b905be0b847c2803505be0b8485e82890ff242bc23c965b21611fe6144874e8fcf18bc35c474f9e161cb43a788808fcb0a24143900885b3173c16c47e19e7a2ab23e8d691086d03de36a82df01ee021416592490d8e38fc3e3923f017a02ec0c980451f9a4464021861b02ae077a3e3c0490175021604287e108da1f1c3f292e88f8f021433c84c908da1f843e387e502bd1f1ea9c81e10d261f4440a8ae08d1701249bf446d8cfa3032042c7e1010a4ba434582cd05ce468cb4e97130fc20214974868b059a0b9c23691a28d171f8404292e923960b448ce969d2e261f8404292e923960b448ce846d8f8e30341528cf70bfa022c160969d0db602f43f3937e8767186497f415f82be0b341729056872b46fc166919e810b1f1c1d983b7010a0b943f083b30fca419c16690571efa0a5434982c3102e024c00f801b2a721f4ca9d86cf03c6085c27387f920aa11b4269905d0c5e13041ca96e1163d134e02a863f052a00dc30c880088db18fc23c905d0c321f0427b851514b640f21d9c085059a)) (q (ReplayFast.packedGroup 6 0x32ca9d8c0c819706941619089032a01d402d848728f2216ca7287cf0fc61334a3c885b00b651440658a3b032e21dc42082510ee5065e17382e50862065c8768293163113360928349124a4f842044487834a0b0c02d819500ea064c1a783412a76016ca2883610f720ba48ad92f1262a49fc01c866086c30b9c1728f93219243c482887e521310b0e02d819500ea0694318948704c2005400b8019009607541b09493058621e476b87a70eca060cb504361a90e005431883030587090c04f86c72926176472d419580ea069402d8299032a0b0c1b044558f3a0f9a1b0d47910264224332885b00b611540ea80cb0d76065c33182e901524c441b0877288ab51e440990890cca216c02d8131277a1154563886d10821a3222ad5950dd90b0e0ca805b05320c3c0ca81a521120c04376805b04ae0bfc12a85030476094c14c885b00ea51e400d82c30bbe084c6e4831d08aa09443e6883d16b911560cb8b6916ba0fdc5a842c3834a0654844947b00b60a6442d807528f204c409293bd1b920c74161858505d21a32161c86d08a9065e17382e520a205547c9419580ea016c14c81a50486027c00d8631090e06543e5819710be132416181d506ae1dec27f87b4858704c4b344195899a06540d2807500b60a64a3c8487058620ec3ac82cf249a4924412885c8eb301d402d829928f206947c290450f9a05543d54195899a01d402d829928f2121c0d281250d760b0c41d8195059e05747e64195834a016c14c8075090e51e41a482c31076048409884cd217242f484787cd0dc22b1c36b875908ce1cec9de870f215e52240ca44cd85ca0b3403a805b053251e424381a5099a0b0c41d903f1efe421c845815510bb1cbc3d5c6bb00562b1a266c2e5059a01d402d829928f2121c318826f034a006c098812506921aec161883b210e41e484582210dc213343978ac70f9e33e2266c2cd05ca421c84586171cf6420462f84450c7a3b2c56388e50f9e1cec41386810b9d0b0e31882c2890f016c3188075034a090c04f801b04ae098400e86c7090e1f2c26d878b170616fc9de8b7c890f069403a805b04ae006c31882612c46007222accf107ee3482130c01b03da07942e481cc80eb069402d807504c21eac606845521125c4c266801f165d1156a438015090d098603a805b04c2376436395392e26079431894870f22005c34983411dae115435c4559abae249a130c075034a1564130908910b60c3c27687e310ba21de02d9451217242ec149887684c3156403a86c700b618c4a4380150032012c43c876504c218c400d83570dae218a43cc6c70486027c00d86b50f960d5c27f84c10ca2098429585c48ab301d402d9451034a156484494e50f9613b43f1885d217242ec7c2829510ef210440a485d80b6514417487f925e2402c9889303052a129c54247b99f0a42bc01b87b88ab3016c1a780750d8e51440d28243013e18c4a438015002e00bc1a083030ab21ee4167885d0d7217642958ed7249a48b491f9119122e491a42ec6d70c891fe618e831b014a2e823dcd0b91f0a42bc82290bd211e147c77986e1124e054ca23887f0e4605bc1e5835f1eb9156616682e509da17642958ed7207e422c83f9079210a067c33043038ca20c0a187c7cb0ab21b6a128c2e901ba402a03ac05b0532069403a830f1bb24224332885b00b6204c19d865f0cc60ba4054868d04a1198e42d90b90e7e1ee219dc7cb2c661b6a187c05b0532376403a8813067602a40558a6f061e29aa19dc075034a1fe402d82990e7e069402d8299047a0b0c41d87cd158d0b0e40b86930586007c04986b90676198a3fcc05b0532006c16682e50cbe065c2648ac70cc620ec43c90868cc71ad440b82c3003e024c295965f0ca209b203ac05b053237640d280752112016c12b825505fe140ca3d83010532216c376887710ba016c0d280750532216c12b825521120bfc281947b06021bb4a7287cb10ee1e741298243013e42ec7c287f92166016c6e48219063a198c2b9809303f60544a0a85c7216e12a40518d0a8cc7332c77b80f9216e198c822487785ce0b94672921890bb0ba4805868d01ba094612884790ee51fe6b0e93bd0b09140e37481870ae501d602d82991bb2095412b805b047608f414c81a50486027c00d87f90d8e1b5c42e96e50f2220ec0f681e503e6033c1b1813f00ea1d1c3478ccb1dee140c1678fcd2486491c06e84ab01462b6a281d0b90a063e1203ac01b0a76136c2cc84ff00ea1e2c08581230b85140e02d87470d1e332c77b90b71a86055482283490a0642f484786e10eb11fe602d823b0532069400d82cd05ca1b1cb7287f910ba1e4484381ed06c621dc0cb947d243221e6397908a90ef1d1c34783e919963bdc5e080a32109217636b86c704ae08f414c8243013e006c17f8693003a1ae427f84db0f160d5c5c1964716f91fe6172825504ae016c11e8299003620ec85482ff0d261fe435c86e9032e4de4856465f8cbe0c741888cc708022eda3fcc85d0ae5197e3fc865e90db0b9c1728ce48b0b09bc85c90bb1f0a42cc85786150b0a220447396fe90b7216c17382e52155140e07f886d059e42f485b8503216921b6923924d0a06491241dc83b059a0b9483d485d9dae061e0c3836e834b016c02381a5072b50cc05e845f2a7602ec71f8c0c834b0e5442e805b0532) (q (ReplayFast.packedGroup 6 0x166a1cac69904050d8624b8d1c865317d46da43258e5a055c5ae4301ad0640f4174910485cf3cfc8fc91e31f7e15648ec42e58a3e147499942cd8e42080a161cae1060d0b0634984c084a310b417f81d31dae07ec127c02502a109368d082cf20cd03be31e80ee843b2be457a90f514ed074e1ee80931dad06963be87830405065614a83b283030d241f3417f83ca07cc3848164827b04f439987312625043e10981cc81974f9c08c40c3806e1864b2c40758d721d34260405b8f9e173c39d40138026016c061810f00ea50ec00b8c0d0196422416282c10d363764a9c83411e89032e36a80758186016c0099451049a043c061805b0026514403a9487002e032a087c075021e1f441dd84c90fa63b9a087c075021e004c02d80c302fe50ec02593c903da07940e6801728a2065c27684cd0b0a09ec5a08855102905fea1086930649043e02d80750026030ca28810f049a1f441a083bb09920c2c1838ee703da1154570410f80ea004c02d80c328424f2404781ed085a0bd4a28801b049a18c4a4382611dae1a4c0258daf09820b0c1a083310e861ae41278925021e0b943fc92bb241e3fb46b592b6821f3e0c83790a909a6427a061c01300b6011c1ca40138186004ca3c807500b608ec0c0810f0cfe1324236801b02fe0484300418180b608ec061801328f201d408794e308d904f695f872d2575043e0098075054d032e40b83288027016c14f80c3032609bc03a823b076e0d3c1a083bf077a13240098307021e422435d813d29a613dc0c081a50195060616682e5091504f603a8251032a1232087c075077e13240098307077a016c1a0834f076e08ec14f80c304de1aec09e810f030202ea09ec2e700b5043e1de8075077e13240098307076e1aec563805b06820d3c14f826f027a556c27b81d30196043c0ab90090e5a40320e9c13d2ab6016c11d91ed00ea0efc2648013060e0d041db83bd0d762b1c1a7823d053e030c13782cd03a607442df821d06c1074e1668075077e13240098307076e4f04aad805b047647b41de86bb158e0d041a7823d053e030c13781e303ce070423c86d70a5a16641b081d3043b08747ea872d1fb1074e3c581d30f4e154210ec2cd0d721a040ab821c827b01d41df84c900b60d041a7823b047a0a7c0618193027a123405d801f0c12074436b83010a06166a304c0750186064c02d834f0682123414f80130c120bdc1df84c9060e0edc1de86bb158e07042998f3d0ace334232fc78b0f4e195426d4609a49218247e6448d9f864854903910b0fca487a09ec075077e1324009805b069e08ec11e829f01860b3405d801f010e12340e8813d03ea1b5c281c5030bbf19142ec86b88a0710cc240448d80ea0efc2648013060e0edc02d834f102608ec16691ed077a1aec06181c110ca055c43342e78bbe4ef427b807505ce032c08781570cbd0b9e16682e70ffe3f5a180c0771b2e134c787413d83f6123403b8eb309a6362a009c3bf09920ef402d8341069e0edc11d823d053e030c137807526fe05fc33286bb060209349de84f7002613342c28157021d004e09e8311002505fe00d830b0c0207940bf40c38cfa030a194c2510a0606560ca8329059e4924304c4d3247d093603a824d0b0a133419482e92622134c97840c3818601d41db82a68bbf01d433185df0cbe1824269924905a24c42331c2cd05ce480c92f8fd709a6494a061c67d0185197e80582d11f99182691f82d125e1098e1f4875b04c5161680582e91f090ca685c84d3215d094616682e520da421c7bf84d320fd093617382e5030f3e4c876907709a64322061c075054e061c02d823b04de01d41d383bf069e0ef41a084c9067602f484487e301861aec32f85851025030e05e90890fc61b6c3ce807500b6006c17a93c90c0204f406181ed19963bdc26683e704a2215412682e90cc5094605e8329063a09446858609216d0ca65628abd159629c456d832915bd198e35288010d0d04f617382e521da43c483b813d1f25177e8ff82d1243916162668855277a093427b82e9021e055c7c244cda0e20ba490e401385ce0b948768f9320a243c486e909920ee18fc02a803301d2185c370844700e2004c3f4807916f1061e03a8187054d121ea5d93b70e8d061e02d8075047a0d041df84c9030e0c041de834f04de1aec26680bd0a0606540ab84868a0747fc1679070899b0b3417280bd09173dfc0ab903e890f456488c915d05ee04f210ec21d224a4454894911f0c7e1b8430b844709150d8678c920086031a4c40b8ae10126515435c41878476006ca1093c90c022b840f681870587515478841a5821e055c0cacfcd059e3e12087d15922ba44ac31f86e10e5a03ba065cfc302ae442a03ac05b00ea18b414d94c30c920304a198015002e012c134819501961b1c0d286d52112090c04f8357021e121a0d2c19300b60a6c31680c1009600bca61835f286651441a086d506c20b0c174915b25e24c54330927e8197016c03a862d053650cc06590890c92030400a82690096005ca6181a50602090c04f83570662121e1bd82c70d361b6410141a580b601d414d80cb0c5a0304025802f29860d7ca1994510682065c27682c305d2456c9789315034a49fa161d045215e42f484781a59eba147ca578e6e832f006c3e585b90f1106561d28dd881971b5403ac075032a) (ReplayFast.packedGroup 6 0x4e2424041ad851256d20bbd451090105ce36382f501ae10b43e785cf040501a60098693021601a420787830efa3b5c00f82f501ae10b436386b704a255aa034c6930556042c216801307da1ae478886c70c6201a420384130fa63b5cab596e9074a0ec45ce8ebd03fa05cc0bb8a8f174a30dc7a48c2282ef05dc0e9950501521d143a48203173e0dec9c381ac83a72e8ca0c8c2082ef299ca0c8a8082e7004c1f68ba7184a2a4c39b8c3b189605dc8dc40699e22004c0e9810b00d205cc20682131dae033c3a096e882e701a40a986930d7218c430986c700261a84155810b085a0fb420d80bd07b60f7c36b82030e0a05cc18c831b15aa29bc5658ad1015616bc3df8eeb035a090c086835907160ea40ed8aba82e70abc7b7801307da05cc18e8a67150a02ac37c81ad07164e1a0b9c7bf00260fb46138a83174216dc86287f92a5605cc0d688cf1092226c47e82f3097a102c28f95f880d3004c350810b07da01a420681dd83ba0c6418d8ac314b22b545658ad10e92082c70e41dd855e004c1f68f6f03ba0c741048a852b262a020eecc271506307c2d5820f2b5105d618c831b0865038600983ed055e3dbc1828c2715061a3460f4069802610b434986b90c623c440e9810b00d24e145ce82ff2a8208640fd40698dae004c20d83df0d261ae431886130d8e1a84155810b055e3dbc05e801307da1efc1c78c271506266c4cb8ba1163243143fc952b03ba05cc0ba81ad119e03849b3884900d21f54a0182f2871f004c1f6831d060a293c54285910df20e3c53f40c7818e0382182c31d1c122b4a173c32d04d50abe61a831d15250946101832d091a09aa085c25129260794157825129261ed417a80d704a2524c009875b021653943e5841b0b921b1c3769421019e0b9c14c823b0176204a173c0130eb6042ca7287cb05ea035c12894930836172436386ed2842094c067867703961ffc33b42d185c60b4420f919e85b30b9c1658aad24a5042e128942104ae524c02e80cf03e607b436382f501ae10b400987b51a460c143e586b50a76106416c80bd0b3213a408583630ae60aa4028838b08c213b2274c351069a0aa2182c251292607b417a80d700261d6c20d85c91a4607cca10805d019e0c142b9810b04760a64129825703ca1b1c216873f0dae16643a380bb0c8a073c39084e109d110ce56a8ad115861d2441d430580260aa41df82f501ae0944a49875b0836172469187b52842094c12b805d019e07cc0f281ed103e073c219830508c21484085802c860b0bd406b8051090214bcaea8304903f004c0e587ff8f8e14cc21944e989d217023adc251292607b43ad94e50f3a0fac691801285cb115487f82cb05c60b94931475b84a2524c3ad87b5877a05fa3adc2512842095ca4981ed05ea035c009875b05521ed43ab833f07d51ed63ad82a907160944a108257292607cc0f682f501ae004c3178481060a4824206834d067e02f41f580510f4e153caea84ec8eb70944a108257292607b417a80d7002618c455a87578d1e1d5c26046e797061c6c26045a588e21952219c4ed103e3722128c2510866592436386e72e2510ce00982510b4a10cc38ec71d002510ce3e594e50c620bd406b86c7085a1df43c283510696103c20c82a72706095c12a801d0b3214b49de84328b4b004c12885a50e3b0d441a5816a8d1b083cac945598d1a1564972851f0f691b9e3188e5a8b4b094411e85a50f9e0bd406b801304a20d2c0c4823b06a21b9c9bf875b1b921ffc18e82e90fa22da43538b608ab31a3438e92e50f6a0ba431185588dcf094411e8e5a8b4b396ca7242d98d8e0bd406b842d0d6e0b62128c5a504a2004c37382a9077a0efc1a682a505fe10b441e868b104920f600985330a5e12040dc81c3107a53322d2c2a9077a0efc1db85a484a3004c373841904a221063178e5a84a30a9417f82a900260d341db83bf077a1b9c20681d30b4a0954129842d0a6614bc24081c304a220f62a281fa8b4b0aa41c584ed80260fb4434831d15ba13b42d28a610aca2bd22d2c5a5283920ee41d820b14b120ee5688acb2a0a2b52276c4ed14b91b9e1548013077a0efc1a686e7017a2092373c2a504ae0bd406b82ff107a1b9c00982a910761a4c1de83b704aa094c363842d04321b5c3f38b83081e094241ec2a9002620ec1de83b7054a0bfc12a843383a61b1c216821903f6120436b8433040520ee3be83df1d2920964c78301278a0c9424848138eb61ffc17482d1207e422c7bf8325210d156696892cb1ff615649714801885a181ca1b471d8d1a4b9484f851f0e391ffe39f959716ba1f960ae81591f511f46a3681591ef5087657c8cff04391ee615f84c08f6b3fbc96092cb2592427c0198aec8f57011c9bf47978a12147c8724773a08e414c283904a8eb7583c5ae87598e9a0ba4ad2474da8da3e0a38ed09f21523e0c8508c530ab11a9666d91788d33411c82884a520911a3682182e922950f761ee81b508351996332851b0a3a4b32332d2c70a3e4b82304c519228d16162c28608859f1334a358157059e3e0a331cf8f059e3f4a304d125059e413a2c2c9150e5e0b3c8294503a4760b3c85344ed95d2159c57344d38a2a145c2889334899b410c1679116892f0d2c009448d8e3a1c6426040e581ca1e5a245c5fb031a162a22ad66d19a905469e080bb02a2)))) (q (q (ReplayFast.packedGroup 6 0x1a4127943500260e3c71f8beb00be042c18cc319063a0c6c58c431994b20c64527438f849e3034085c7d329b90386085815701c10e1eacd81df27890b3e009834b06a20b3c3ac43818a86080a1bdc69f09810d66b0487ee85e7123c5d542e989c21532172c28704f64652171d4f70b8d0b8636a806885b319e403442d182d607e609681f8859f1f4417487e48597134c8c342c58b3214ba157c0450c1d0ab6acd815d16ba0946398849080bf017c17187e52b49093e33e8068849b048c01642158b9e1ce20bbd4d50e761c5413641758eba47da0a8c6450ebd035e3e586da81a706fc0a8406980d2035c3e586db0992117c01382d080d3035c013801301a601a43e786db08be0d2c361805a80d301a406b84c92e2630340ba8177002613a40b5417786f60b620bac49701a7034c03487cf01ae009c30186db0f521b0c0bb81752cce30320bac2a5055205d41364177802a007c162959c81a701a406b84c92e2630341528ac705b21b6c3ce9617002605dc33b80bd278252640df81c5036a082c06995c704da17cc2fe85ff284a540410a804908c6159c29686bb2e2213d210ac0d70cee01a40099713181a0a94b0b80bd037e082c0da80d32b8e20720bbc06901ae1324b898c0d158e585c0098177054a33dc05e83dd0bfa06fc1d182e50b2d035e10a80690026035c20a8c0c842b01a406b8215101e1cfa10ec01f049d085606b824d28a201a406b8c0d0fa60874a118215049a18c435c86910d1e07847888605084e19140f18013068a521c00a826907021c84a0a968106a202f472d82af09021f4ca1182150b8e02f410b85430a664f3c2a08159059d093603480d7181a1f4c10e9423042a02f4b408013080e548cb31824d0e5e416210ec0d7099201a4606801306963c44b40966f080e0e9405e826715c20934396966282bf533c13640d785e657643e986a100d2004cb3784e901ae591420383b7082a1d1c31894231cb61a3c34881e110be0ab439f815f233638920afc26f0b1608740728e5f02bd087605e806906222ee4128904d219e198c1ac842121ce028601980a082bf162c05e806900260fb410e82af2b92057c5308abf072e0b3a156c2f300261f4c1db96450c62035c034886a82bf162c05e815f01460ab41ac8a56849b093416582e1210d0bce179863100260d2c06b80690dae217c16c8481277a1cfcb0e837b958e159c35d43598cc6055428142f380d20aa41df8ac7077a1aec2b382d885cb571c06942d994fa0c74b3d42d186da14e2157c585099909460518bbb199216dc66e420b802a54dc1d141f9875a07e20fec32d0b2d05d6121809f06ee0ed4264820282172cfc17195aa81af3cec15240b5963e0c6c072406980d202d406b949303ca0e9475e40e1802619dc5f5845481af01a4a4980b503fa042c03480d729ca1f2c15782090d4e524c0f680e10169035e0349493016a004c06b817503fb079438493b481af1b1c17a80d7085a077635a87cb0d6e1df40d6c48d040505d63508069292607b405a810b01c30abc0b2801307da0824070840d06622d3c1f587452a0905967b7831906362b42070c01307da077205ac0690216004c07080b51a8a05d205ac0130216038403494932842017413585f304a219442ff842d016a19dc105810b00d25084a49805d0ec902d607080690216004ca10949300ba09aca6285ff0bfa17cc06781f303ca4e243638beb017a50cc10496e7293202ec9e08165032638ac0178049067e522420c82d10d7202d417281ad05b1038603480e105e607f2194c42d060e1e4402e82e6860b017413542f3ab620794b33879083fb004c085806901c205d626483070f22017420a87652e250386034810b00265084a49805d04d617cc2fe80e10f9e05cc32e94e481c301a408594212926017413586510bfe17cc9c482f501ae004c1f683cb124a07f4179841b0b92038482c94510eca05d42ac40e1821650cc5ce80e085e701a4a10842d00260c3c105c77d087907f60858925079601a4a10949300ba09ac32881ed0d8e004c29581fd20b21d941a294e50f3a0faa0fec013081a02f20bbc98f0e5a124208fc11f02cd01a60bb806903fa0eec39f41fd89925c4a0efc34d02ae0c020c3c04103bd05de03494e50f961e7c0098177030e050c37881db88360f6cb46418782ee01a4a72879f0d8e004c0c3830b03e60e1c19f8388830f042c0c3945105fe01a4a7287cb041205dc0fe879f085a004c24087e3183a53340a78e830386076a0c3c0690fc605dc0fe94e50f961f3c3ce879f0216061c23c8798830f042c4c793c5052a20540708c1d090253340a796a31d0505de0fe806929ca1f3c363810b0026082c0c3817705e50abe157831906362b520bbc10b271205dc0c3c10b00d253943e781fd04161f2c3cf898f278a0a5415788150d4e0c143f1938908f2061c1708baa860b553420442f386160946384834b0e85082e1e589252b3651443f192d7041341a440a41fd83fa08240a186f1017908260fe801301161b1c5f582092a0e0c2a0fec01300d253943e583dd0f9e1e7c363810b041607f405e81bf04a20c2c9c280e103e655e2128c06929ca1f3c085842d05fe07ec0a784088417042c03494e50f9e0f2c00987cb03fa2e7405e840d01c10826085868b03a507f69e19433081a0ca20edc4ef03f651ec0dc8c1c83a7) (q (ReplayFast.packedGroup 6 0xf9e1f283e705761dda269c7d119e20fe469042cb8596134a3ffc19f209d1fe63fc91d687df34446628d1b103633c21f5c3ef0ac632bc1f58c8082a305440e647b18f62328463d83ff17591fe699c932524a22c148b247d197862f32353c1eb0d4d06e60e181b903f506360c6858c836b06fc0da81fa820b0104a7641018202041239dc31909b51a969e48c0c8d331ecc3d2873a83574b0c0d587d10946428a142c28525ad126e34c86a5095a12cc8af4395872a126a3f2ce6b0c0a3ac234acefd0a650e5634a83948973147425c42e385c614ba3ecc42b0e2a19123e8d2c3213d06b621581ac8f47174c3d147b996821d923dac18f1c411e66009960c8f0713dc9de47659c42063c6d0475d96360524b06475b80262d8a3acc32d09811d3623488028e6f004c6b8471da64a38448f547058c324e5422d46f18de21c148ea84ab20b91c1625184a720c91bc683091d1096247a2374c01300111b9e009962e8dcb397c35dc01316351a9e0f181cc8927248c2494189874e062200ec027003901b6143806c8cc3193c9dd460180821982282c5ad0a09115e28d84568bdf576c3004591802617ba191c01306450c8600983208afb15f42c8469f819e1ba2346c1430de111060098440894315e429085f5094200942fb84f28cc71adc35a802709810cb6121832c85f71d2c17d465d806e38b232ac50b16ed193630b88ba8107087c041406d806a01b2323c2972dfd183e10996cc8c070a0c41a4171802605c22fecc7b18020c7c55045d7802631d22acc4cd0ab22f822a4c5492bce1ee21cfc39f18110e661cc8b128b632c6c70d960c8597143416544d389a63c9a2a4c3a90a910dee013837a8597144c16545a98a5e14cc2dd84f4850b0a145d545a798361aaa2d2d007052a4c2a2cec58d0a421de22cbc55917e216c45f04105820a07ea2c8c09f04f6364a2c2cdf72a8a4fba2bec279013d0f1e02a863f078d15ce7f784b31ff515662d985b71abd155e17b86108a835a5c29c453b895607da167c6050d360b3c10145318986153a205c40b28cd0dee29c837a892f1f2c24b450389de3e2c2528f9289df12cc2539024899b562426644ed8b9615ec29744e98206178a267c7cf092d13364ef85a70b522f6a25ec3d306b512de14a849d850e47d224bd47f0db512463df891a88bf1adc3e5853b09b62e0a22acb37195a0e74640420b8f96090c04f82250415103e3738202845b0fac1164209881e1d4c104444f903631a221eccb107e631ca1f7c3ef16550ff65958b3707de0ff2219c5cf1af5107e1388fb304f6463a20dc6c70c9909c61388287050a3f02205c7a70dcd0b961728fc504e23eea204cc8f191a156c6444151830a05421fec3f728390fee1f8853086db0db46bd87a70e2214ec10443f7967616ac59643ef96760fcc59443eb87e631c20c1c121025e00b20a8c1ef089e060c0a843db8796397c58d43b5876a0f6c656855719450f6e1ed855519490ed664f83b519390f7e094811d00590e7e2ad8c02871b5464641838d18cd0e6e246865487330e6c641839916710e6e1cd839f1655062e2e9818a87bb090c133832d813e0cb21edc561076b156c64c43b18dca16021d6cb2d19121574646438f88e211cc2454387a38e401c147930a86c307ac04c84ce863b174c2eb42e98a6614bc0dc857d0b8d05260a482e88637386c26083198e361692188c5c7096e1702031c063028a11da07cc0f9020614ba186ce431a590c0620d833107d50bfe16b82ef210d0bce14187d88317062c20d417588360cfc0ba42c782ae507a127c24f058e2ef41fb8bce85c3015c02a921685bb419c16e91a085b3126c24e85f5002e0302167c6470e410b1e1f783fd17890ab619a8b1084a3317467583f71a1d093e1fd840107ea33ca105c25b03bd08263e5878883bf1ad435b84db0359076e3be868f0d7106c635b8214827f088c1de823b027d0596246950e81c31f443a640b59dae103c72d405f956a106a009c2e100be46c400940698bf21c82009c0690cf203841278c0d085a02d402f8013041619dc204825105fe05940ed9711036220620b2c20b016a01a4127805f0812303433b93c503be05942b086710cd21b1c216847f08fa0d8410482ad0f4e5532156cb83291e0bca0edc79f0f9655340ed938884a305149e481e5069a059a105c0e1049e3034216805f00d2004c128963f04160ea4b6e42518d8e38fc5f595072791038605a8013049e017c60680e12b3609440efce0d15a5042e0f2946481c31b1c71f8beb02d502d638e805f85b2017c0ef867702160384127802700d2004c05a93c5055a0b3c20a8413080e0d34180849102ae145c2a082c70bea11fc23e80510a6617e42e342c7858e55ac32496e8859f11f472f42ad80be077c15693c483bf01a4127801302160d141a580e11d7a07949e494c327c202d2085c10b049e0c6402f8013070e042c127831900be05749e2410b849e0c6402f82ce81c3093c070805f02160b3c33b410b80d2093c60680130216004c127805f0622566c9e281df01c3038418d830d14a50c4602f824f278a0a440ae80e0821750ec2038d9c80bf0b6402f40e1962a0c44527405fadbe017c2648069049e50d40098c0d06320f2c71f812b02160c0c070842d06ce0bfc10187cb2aea0f742ce410b849e004c02f833f07961604204405f8992) (ReplayFast.packedGroup 6 0x12341b08384820f2c7c0728b1b020e02a477545a18b422ec2450c0a715411a6e34989cf2a45164e9c286f68a7b1a6c10144758fb60a921b1c3630a7a1e4212ec5931725019e23a825d00cd15de2468576913f0cf434f826c913b433c87390652a6a3e3a44dd2e10e5a4b721a9c52306a52266a7a816a8e132d2c384489788e2152a1b9c42b06e6191239ec5cb0b821cf46e8489588fe0a923cdc1570f35224e39686171969219e23c8e5e8f5358440c2886684231ea410891db0c2e475a42ac52910aa13d2448d14f02ae3ffa2eec057197e5be42ee94e90fd1223e40681148e1334fc2d08d6c8a771c2418541f7911e07dc29d84a31f0d223e14386f090ab2d5c299479b8f3601ca412d01901ba432a0e9c1d3270906860ce81a122b116962d294b3052a215224ec49d052a0a247dd449d893a209213ec30d04fa20f243ed2212456482c88690730c0116a68098e111f750c76097831c81f303e42d4487b8e76103a43cd385163d0d4e2cc83528e131c24a8348778ff221b614a82891f6d21ae7d280dd2099107e1a1818e8467107c87d911b22be356c119441f9ed6116c879841f21f9051e2ff95f7028d21a639686fa8fb71f6caa44867a3de58442ff8778839b07b40f281cc90cb0d8c3c8485fa7121fb429192108c970994325485da712316ca6641d98f42076242dc72d0df920e641c8625047257ac3334101820217120d4c79f03511bae9e3953e836706f40d981fa87031dec375907486a75c042bd838106a520964128fbc8133026426148478c4a53fc11c483f907e211a42ad1831093066c87347a98422189430d93388e771ea439d43538b3247ba011d0291fca401c7e9802320410816102835287e734bc68383f319e920fe286850f25e520ee3cf883a89f751dc677883e86a70d4c99a84fb26b5211e987851325d920fe1f283e30dd6592a41ed33121ce129c9a745598ab2277a41dc7a70f5e103a41ad045094e454a39ec73d07a5209670b90149047129c25993528f77325c63c83f318d91ab605e812f03761742269c4d30d591a6e34d83e10f7617123cbc2a729391dce3b987972d7a432a40ecaa7014e2ec22dac4cd0b6a34fa3dccd9701ba375238ccfff01ba42ba38ac041006e3e72381c4db0f111bce00381fb011e00b2273c4e710391b4e415861b27511b3615380628ceb004c10646658026552a08dc11b27f9182600995bc81a702ec00f80d28bdf29446d28a9a8a83009c2a0457d812e1ee22b9c2f70c05155e332913f0c1245322a4c5731f05137e06e855689a74f9422c436183e60d821ceca9b15520e74528449389fe0d5a20fc83f28bd0e361c6840b881612c425992de881742ac25790a6878b560ca3b96ca84a309449bd43b388b20f141d9440980c619f4153430d861a561c2b1856116e50ebe297854510690e7e2cd80b8871b4b2c96384b5213d03f61aa80fd06b90cd6619831718290bf636385ee85a3137c29742adac8208d213bcd03050a159c13b4285866a0ab45b483f116bd09de5e184d284e3012ca43425f871a5ae2112c4dd0a860e52052c0a5015602a453940a597a2029456b41418c8a030638f847680c7030439f806305fa05ac0098c07181204b42b08c00818319e4060814105fa042c0fcd493181905b6009816c8283050403182d105f905b61cf8c06828319c4334822701820bf40b580632852079c1099569028205b4aa98ba90e3e097c138416d88fe1f8c0098c0917f62fdca028bfc828319c433482270d261b4c36684c10b32102a060c2fd02d6018ca1581f880c7030439f80c105fa05ac0318b9d28a20d2438140638182018c17e816b04ee0d2460c960100260e32060c67905fa03043248847044a19c40a086c70a7257cc13341418daa03040a0806302da097c606416d82820bf40608649108e05b41098ce300c6044c009838d08fe1f8c96b873682830bf40608649108e05b40f2816b2dba540c0a086752a2a1c5432482250f2209c6094854882830304a8196dd05fa1924423816d03ca19c4138847f028109c63638649044a1b4c00e88630e32543a0a0c2fd01821924423816d03ca05aca8186c70f22124cb6e86f3002611f472f87e3050a1022060c2fd02d61bcc138406385fa085c0b6816b02822e74a28804b090203042f9806282830bf410b816d02820ebc0b586f32dba09c217ec41f00261cfc58d960d2c5e15f45ce8b6328a2120441183992c02552413282fd09be137441284bf25ad208e3e98ed31bb21314a11835103c620d220fc6d50cf211fc009960d2c5e2c6c23e8e5f1c361b4436c8b63083e50d4a1d86f32986005c411839925ae2d0423648239da61314a1181e30a6604dc2e3441f8ce219a413893ed02260054a47937f050909c620f82712b851dde3bb8aa68e071c0c5be481daa62130217ed451004e50cc02385f305fa09ac40e88230a66070410c48358a5e14cc2a18e82904b090c04f8265004e120436b86cf08e24e242a186450406117c55c875e903f101c6ec41138c92044a40ec027026204cc10c88229033080c3038720902b007c01096c7000d204e01b806e901f00dc0208f9a8fa3144c28a914c8e0712049f09388871f0e3ca4a46fd8e06178437e400d8eea22240068f66849b04cc12647779552159c5284265a7a64e242a5854d0ca2580a0a6cba904ca5524133814d2dc1))) (q (ReplayFast.packedGroup 6 0x99636d85411635037e1e5834f00265b24b0b813302460d0c1c5871909020a9423985410fb609341f3886501260ff43f186f3060a30742a280de846714bc29985c709ba0054ae782730d75074e11e9650826f0054013842707761f4c1d28137069a105420982c5046504de3e98015004e04dc3c496330b725c4a09bc3a50fa60edc1dd8427002a009c0e986d108fa59bca9c80bd03c60b141a780132c5e2d8c09b81130fc630742918265163504de58d81370146171c17242c58da219c433485330a5e0b1478185c709820b8c26e82ce848b091454841d3874a0edc1dd966f09020e6c0e986e687370eec1a78389875e1aea119c34b076e1f4c209840729ca5c4c1198388872f3d341fe4389817a4e14b4486772c5d0dd664a8c790f7650721b3c317089d0cc663f831718ad0b8e334867105c6171c1cb837a864b00f47bd431990da5972186cfe9095e3f92160c4af094a45d213ec4ef1f0109de80b900f095a3e1a119d6c92e261f4c1d286c707b9084601284e10a6107deb3b80d08363004c4e4418d817a07042e841518d6e1ad41cd81de81cb53f4a4a402f87ee2cda00ac015077e005433e8027005e1f2c35a86b70d9e054407282a5069e005401383bd069614cc3c5873b0d79039624087cb12ce03920a8c0150cfa009c01787cb0d6a1adc367877b01ca0a941a783bd0d760c6433182d10f3103962408b7d1cfa103a068ca99152a2a7c5528aa7098e2a72032c30b01a207da017c02f002a0ef43cc402f802a19f40d884810dae1b3c0728719054a39f401782030a8614a478883a706ca009c24086d71cfa1b3c101854300ca14bc06fc133026206342e3402f802a19f424081b10dae1b3c07282a50fb6019438c8d4d004e1e9c347802f0a6614a41a68545061900be00a867d090206c436b86cf01ca0a9478883a706ca1f6c38c84f7077a09bc1c5802700261ddc0178131069a0d0c1b385c7031e0ff418282770b3d00be009858f04221d143d382f50902019473e84f71a9a3c443508c430a5e0ebc1608193079a10341ad889f0a7a00b4017823302a21fe406f8fcf1f6e4064582900e81bf004c0ab832501be2cec2488b3682a32ab422d822f10fe3ee44298fae81cb13dc1de83a71a9a3c44318834f06961d1c1a0852f044e121c34780e5075e150c0c9864500ee09f47ba8619066103966a68f1110321c8423b81e70d96054407282770f710d9e121809f0d5a011436581f326fe218a1b2d6e50d220d9424f435380263152198c09f1eea3ae42b98db8860b393c647427d813e09f43848d8f0c0235fa13eced50c0238c20d8c3b7002b005433c80150f9e009c13e86b5036109f600a83bb07561b3c90487cf1e221204abb940d04fa3032161d493060a0c1a13ec8010615052e3d785810712052c66f41f787ce0b0a094c2df0e42218208ec561155103de00983b4802b005407b81f70daa12041d48129023a4e2417e8c0c83ef0054a8386d5090203dc1d493890d4905062b08c08802b005435b86b50daa1b3c36b80f7004e0f2c240842b03be12340d685ff08e217643a888550d79005678886d50d9e03dc00a83a92aee14ec60640c182ea171a00acd4d1e221b5436786d701ee009c1e5848108560054060834d068605041a9827d2dca04ac23b871f029e191410186ad061a07dc39b430d849a036434f875e84fb0f2c3ed83b110f105069e987ed10f1030636b80f707961b542408015028214cc2c980f70dae1b3c36a848101820504299830d079600542158f11299e09a41bb82f52dca080c0fb8367059612dc37b41f783ee1bda0a0c0f70dae1b3c36a848101820cfc1e580150de210ac240837506ee2df43f682031d06103416040c18796005406085332422164a00ac42b1e22521c318801502821ae2060cf11018248441ad8373066255ac60640c18856521c31880150182177a07bc3b901ee104c1a68415074a10d41a584270d9e1b546a6848103a615ec37b40f78daa03dc240953b2a72078436786d7084e0e949c48ee704fa0d3c451427d8daa12049c486cf0dae009c13e86b50d6e21ec35e82c5187e206213ed389017a3534788857b0b962294a4386310682005400b86b908ee392c3479415014621f413e86f68af70ebc299857b0a5d12de00984b710ee004c70884a31f720a5438e44b7802612dc2d445d78bae2ff224ecbfd17ea2fe45ff881b180907de0fb801309392296788826711474e1437348978886111498b4863a92609b241ec7af0f2120d6196826c8f8311fc15447a38cd2194c24047198cfa2df415247098c321f022cfd6bb1ed61c62051c50501462f5c5f8859f17d11bc62c08878873f0f4c12d891085c70b8c2e54163a6161cb4987416182c601140b08125073d127624e86f1051220f22bdc5c70af620621c3c289052a3e5a142cf9d22b20a3c87c4023870e008c142806b14d91b2604c854c8d2f20d48a7459d83aa4ddc09087a2878f09ec1e341df8856077a282c5050e110f163f183c48313009c0c444ed85b61b221c0c71b112d0b063478380844f089c16043978ea213b217dc39705f50dbe2fd859c859f1a5c16741df8f96077a131c36f04c508a611488628f8318fc3e0436d80360db20cac03703290ce619c83e68fff153c35e47a996fa0a9a1c2c7a90bee47ba0d0d4b3052a06843ff90b8813307ac0f9809886c3) (q (ReplayFast.packedGroup 6 0x10b42138c0d00ca07d43d9801508f215441de83bf0d750196004847f0029008e367845e803f1b4c1184009804e008c00480bd0d964f0400a86cf2ab618bc76780490f8e174c04386d7003e526420c81db036a14b46a682030b16151c27a401f802a11e400486cf017a1b5c36580270092174c345862f2782008c0328151003d019676786cf0fc202f4b3786d70d96009c02485d30d1618bcaad838b293a0d0424383bd077e0a6403285bf0cbd01960d880130c5e009c78883fd06de07da010c01301310026011802700120ea41de950728c2019436b86cf002a18bca28802100d2076ca49832d10825ba472b402186b60b7c10a83090042007a034c267232e0f72032c0230012541c1de83b90d49007e1ad82df067a139ca3e8f1080131b5c3678009002a18bc0ed820300ca01a41bb82e707ba007c05a832880d300241a58065270a1b9cb6a86e880cb1b3c36b8015001218bc0ed820300260e9c1a582a50d9e1b5c31781db065a11e41db83bf0716009c3bb8065083210346a6884107fa1c84103960d0eba11842fc8865066206c4666856718e2319462c80c505f501965b187770c5e009c16880a72c1a11842d88b1b0cc6089c2fc850501821084171889c80131b3c36b8023004e005400483b7074a0eecb37945106b611e44518129002658bc08382d08013005431786cf0dae008c1c5802708f200241a09451009e4ef41d383bf05320194243830704e6004c034852d0cbe166478883fd01be028c11980d080d31b3c013804f277a11e431786d70bbe0b946a68f1100d2171a172c013004e1ad418d8b1a84e74ef423c862f03aa1a9c2df85df233609ca032c69315c20b943f3875300c90b96349869b0fcd09ce2a68d4d1e221c82004c01508f218bc36786d70046009c16f82e502a20f2cb6a82730e22089c16180131c0e4e14004415186b61b3c36b921106e605443f342e58d9e1b5c16f835b08f218bc01383a7077e225409481d5042a004c3bb8b6305a2029cb06875d163611842fc8865057a06c487582e38e5a439a10ac2270ca214f2094c2df0c5e177c3d386510252198c11383650e7a118429086c8813329a45cd4023804602f4098955b0029008e04c8023025a2fb400a40238d9e1b5c1a78343069a009c00a964705f218bc5f6813105c60eec1d5940d042a0db43498691276e5c1c05180130652008c24e42e3802a11e417c834d05c654e40f1854d0d750b8e1e593d30d75026601383bd077e00545f682f9009a004c23c862f0b622c6c2fc83810a9a54fc113809885bb1da437e8c1b277d0b6626e80a285ab1e7c7ac42d197662bec167c56717610b362908462858b316464a8ca7029e206c63842bd8b5a053a07cc533036e130c07c427da946321213bcf8100f63fa2132cbab050e0912126d54d076909162818276847f1a14104421998a6086499c861d266d086630a86172675082630e86b127ca4f720e9c813006e3bc20e1c823095a4c920dcc6230fbd06860d090c721da12bc87341a183424cdc258935c834312d42599330829f329c2d08c8c8297187425c4147896a2f6a09bc2d505ba0bfc16a4133a81a162a083c1a10b49037e26e85fb059901b65608245156d0146028812d0a6614bc06f86d10db2541cb0a806d042616ecb8881e880db014409680df2c2a541c36c86710cd214bc1d483b9077a0f040a984f7002a009c05e82c50ec2112c104870307a60d2c0098c0d0e6e1a9425f8bab034e4fb4708883900a609dc036909081bf014409681332e22041c3d0805107720ef406f413380a204b4299852f07720ef408387a10f96171c26e80df981a2df429d4051826e014433e867908fa1b941e54051826e00541c5802701be064c09885330a5e16fc2dd813308560eac1d3848102961e7c3ce87a12d46051c62182d1029e11c40e181d3067e52640dc83b100a257520e9c1310a6616fc42f938500260e5a0e1c3a707160d0416c83b103a61eac009873707fa126c0d38157038609da0e9c865047e0dea0a3c4812bee2df40a39684829704cc24080df026214bc00a814a8387180413e414b874e10acb6486db29ca181c361954902960d0431a89108267037c09885330b7616fc09b81d306960ba42069499038604cc3d087a50f9e0f2c00985330b1e14bc1c5802709021c64028824d18861514379886482670054267801503a60d2c31a80df026214cca4c840d067e04ca0e9c015026e041c3e783cb03a61e7406f81310a6616ec2df852f004e120410c8c4305a211c4260826526e25b4415e834108e909961e5858f07160f4c1ad829904760bf4009824d81a20ff4119c37503621994198856706ce316210cc7cf0d75041e00a859081bf005401380bd01be1f2c11983ab074e120410c834f069a18d43c787890e06259c2918381020d086611984810856005406f8209026e0864299852f102a0e9c3e5833b0db6539419f96af029508ce00a80df04660d3419d4233802a037c24b801501be082429783d30f9602f409b83cb03a60cec1a581338db6539413296890ced037e09b801501be0d2c1a6813307560e2424041338a5e14cc2e384dd2b9e09cc38c83ca81bf005401380df07560e9c2408389069e0d0c31a813302461204009962f270a2df4a67954910ba150412682bf10c9037e00a8233069e18d409b8219017a009cae7827301bd) (ReplayFast.packedGroup 6 0x76cb064045828a1b5419a8351038e0dcc0d4804523da06bca7881d9293a04840dd802700da0e8c0168087026204943e5820b09d239ec2a5831c86e70d3c1a89479035e01148f686311eee04c40e380271a9a3c443bc9495040a0d4a19ac34f0f2d09a62f9823d04d105de3e7817684bb1c1c2d5825c85bf49fc3b4927a832b00dc0ca428188fe0a9a036c7b70f4a0d9c36d806d00ca027c12187ad0f4a07bc02282a306a247b405e8aef0f16162c09281311a9a525416f406d8f6e1e941b386db293a019414087a5013e10ac3d9842d084e1ce4739833500d90d9e33e842d084e30320bec17d07b10c1e84f8307214d0cf628d80410232514c22e4339822a535caf2408f9f56023c8b9410fa8c2043a0e8c21328c20742168c04923d90b16168921900260b12168c67511350b161068b6305a20af4162889b283a0fba190c6230e0107ee0ab8654820307ec1f4810104050c1e8cd90a4855f01d43c586b880eb1a3c03a428fac3a4ef2138c51f0cdd09ae292854e84a3004c1438cbe82ff14440cf8114816b189401a828b27f5010e65a95fd0abe3b12006c0b5001a05fc02192b5046f0054139417f816a4acc009800d236a3fac0b2817e808700348da80b52566004c021929902ca3faa021c479001a46d405a92b30512186c009928f008610ec418882d110e23d42ea92a1046e11643e284af21364abc7409431046315e49e741f186420bd43ed417f88f24a6205ac013001a46d405a909b00763fac143817f106208c20bfc0b521363fac06e800d236a0a1c3f8836700ae5be205acfeb016a05fc00691b5050e004c21d8831110e02f40f881c5227502d600680b506b507c600691b50c4e563205acfeb016a4ad423f800d236a004c143928f087620c43f8803508fa4a647ab801524e502d605a817f88fe4a3a05acfeb002600348da8edb050e2d942e684af25520d5405a92ae82e72c6c2b883b482cb186c09fc28f03e23a82059c61b03e258da047c61b051e015c04c402f88b202cc441400d811e3fac00692b5005e426c03d833d24e603741488a84811f00bc84d800d256a04fc94082f1067a0d5c11e807b1fd600c404794f5255e1e3c3b78c90827f00bc84d88c70072003495a807b011e0d4400692b5005e426c03d833d24e62c1c0b58feb08fe4dcc959409382fe0c2a047cfeb251e028c0ca92b2805f0cf40178357008e003495a9499017602f43d592af011a021c20992a10952524c332402f808e003495a833d06a24a0405d80bd15de1eac04694792dda4abc37a92a109520942006c33d011e426c023800d06ae37648f692a11eee4a3c01792811db60abc9e080bd15de4dfc1f18131255e09443e581d929e2178c28092a8805f128c57792ae801b3fac047909b001a4a3ca4e955b2c3a231c19e927302aa52649578b91002600ba006c8c7067a49cc0aa808f21365264957949d04de011c8f692a10946146c019800d08ad023e009817102e6024c0478631067a49cc1118edb1fd6037454d843125020d4446381dd027e0594346949b0d1e0c020b9c33d02e649ca049c33d24e6024c0b9c3c31bb2231c7f5813f81ba5882049c0930f9e023c19e813f160e303209fc171067a49cc183879129aa0794067805d1fd609ac09f80dd0bdd024e19e833924e5023e19e92730d26004c0b9874704e2023c049833d24e6004c0b994552a4610942628b0706730e4406e8fea84e33b5c40b833d24e6004c0b9823b0d2618c4111816704ae094c12a829b1fd613043ab805b01ba0ce4203839082e71a4c3188223290e09c400b8357102e3b5cac0840702e6097c0b28398867b0cf41b992b306eb0f5c00a43738cae0cf476d8008867b3fac95a834f069644ec940833d21360dcc947878302ae066c178807b022a201c3fb80dd01610dce1a7913b06964a0419e909b03364ad47f5861f030d0db62bc8e20830f055c0c3436788fa4a6219ec33d25660cfe14f9434867b3fac1a7913b256a0a5430a833d251e00cc23c929902ae3b2ca418ec4867b4ad47f58047069e44ec0198195094a47b495041958c2a004c0ca85e509a502ce03e88430fee23d46c380b307f22b6219bc3bb103d0cc63a483f921e90ca60b886db2c86303471f87c7002a018a192cee1079e211443884028637116448c83248613010401e9052860b12cc789427580aa09d404c40a3853e028a156c62105590b06b7582c122c612a48af4303a262129489642ffac0a551456c42fb8fa65392174c8a1190d0b9e03282e681fb03f41aa833707c213e2173c6290c6209ca172ccfb0e66546a171c5b30b5a327216fc7b303ea578c3ff410186fa0402167c5b70b5a32ba139c2a900c508ce22486a883b705c4376416780ca10220a2c0470d8e3b02096c29d060500865d881db15f604b40108baf0ab65c2c5d9402183b62bec0a2812d02ce05ac10b83bd004104b611981db025a2bea119cbad1762076c57d85610aaa2ecc5d7871307825b4a10ac6b50d6e15da103c42d0f96080c29584db04ae55aa0edc171059e2ecc0ed8baf0f9e19e423381f780ca1b6a0edc55d1761032e37080e90195075e5838062836b1f0c3df8cb082a3004c60441298d0a0ae2083c03d1a4e54ca06fcf5118de3782062c61d09a2215a060d3d30a9e20f473d40b582c2594a051c29b0811026601a81d680d30d3420f406580ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc9a0934702ae187436f86550e621cac967890927be0d2c97b41338092118c27b815700ae04cc3f78809030b04540c980bc826702c4305406981d600cc0ab85370e9a045a026d06727264ef48cd94f508f213dc7c890e1209e434487780eb0a6e11a440193cc80771a8409990db096a12cc0e1934f007647ac9cc94f5204606148bb403b809a04cc86d86a10386188417790db007608e441887f125aa436c01d9023051a3d5c23c933c809b04cc86d84b5269e1a840e181d104ba149c02694f5277a0d349aa86130bee47ac811930105de1daca05882f11c621c413f934b1a265254195819300d20d0c202929f085e0fac333427f89fa59d212ec13321b612d49a786a1038645dc12e81852045097609990db23d618848bb91eb2046055c78a41d182a604cc86d84b5269e1a840e1902303a2149ca7a93bd0c263c548f541d18266436c35081c3096a4d3c8119177030a47ac3109177030a47ac0a98f14830b466c23c934b013a4cf2099c0bd02664c94257934f15de45dc30f8193030e408a099c13322ee06148f582830a4a4d2c293934f26aa13dc8118769006a1dfc96a834d26025024af59708830b04cc022917682670a0c02484530d42043405e819304fe4d3c14591eb04464e6423c902302ae4d543b496ed03a20abc5cb855b04ba2e640c28132855f13dc1578569111e22f20e8c16b06960742157c25d0bf22e32145c283017a064c009935509ee241c418880b022a055c811427f8a42072c9aa934b04fe4c02141d3bd23d611e4811933d26aa015c141934f0a1e0a2c05e803503260a1c3cd428ba6aa4d3c3b4850f0d4245dc05e81c50f1e4c041768ca085070a0c57791768507145c0ab80bd0326072c08a9301101220bca05427f81d64f7c484880b279a408a0bec74b02f9099e01b827e84b701b4356421180320842103c67f040d09661db881e8493111c44b4241824a0c7211dc615076508de328864a8463009c1b142298c2e21a2103c3c90e7d080600d870283a7145430f969f03a507c67c8828720cd077e3178bbe83bb004c2fe41bf89ee4f3c081cd770af2181404884f31c6e040a058c26f28a1023e0ae8b3880133eac004918d011e414c058918b0c5645cc0ee817789660652058cfab011e414c004918d08fe45a40589107050e1f12058c009231a004c04790531f56037423f91690966187c058943900161972058c47f01463eac8b4827b0522444c8a6864906964574047905300124634259861f1f56037401880130636134c32e887f1112220c2f4801102de1ff442888f501621abc1fc83ff065e0c8c00682f506e2099a047c08f08fe00248c6817722f61a0c0098fab22d200dc0c5c61f094a134a047c17722f600248c68fab2316023c8b484a50329023e004918d231618547d5829502ee45ec047910700261eac23c912922e63b2c47288e90fae23d4b8c9613230212a48cd918682ef023c8838165808e47b2047c08f22d23eac009847f2316059423c9172811f00248c68fab00261e4c1438035046a20b447a85d522f63574229882927362d947b584af230e023c8c58177222601540c5847d22e5062e321955d037d05de71c801300121e4c8c68fab050e00d411a882d11ea17548bd808d16ca12bc8c3857f1aba114c7b5808f23161b6410188310fe2017423e812d22e63d5c8a6408f89ee002432b86db0f9608c42e0400980123eac14a818a8013023c82980090daa1b5c19440098daa002488382071f55002600486d52316023c82981450532453405e86cb1da605dc39981b080131b54004418b8daa462a047cfab0daa023c883801301ba29ec0f882990dae08dc8a68171002618c47d5823b068a077c0c5825304ae0e442f782010e1e1d0c00e41dfabb20574528418ba29a062c1c8802b0bdd062e013825904b608a40ef817703160e7434683012a1d08de8a6801322ba10e42188a9a83e3004c53d80099c720024153408f9f561b548c5808f0456004c06e8e6902ca29ec41691730552213c0f84207a316004c115816522e611e411b41e982ba0a2c04c402f861212cc01741bf8fc644a2047d1130026023c0df81dd88f245a20dfc03505063ca441588e70c3618fc7b58d4b0aca09d2047c2830c7e015401a8f2910521f5c8b9808f1e6654d20dbc6910af239ac99180250dae178a02ec243013e338c02e8061036d053e06980150daa009c24084090f521b3c3298e7d08bd034e06986b70d6a1f2c36a802708c206fc17c9647086601940ee83510692347c0ec878b1bb206a4b0e87510ea6081c375869b06c20b14009814e83bb01943e041bf80ca1adc35a87cb0daa009c36782a70486027c0df852d0f0a1dec2498758837f090c04f859909820cb43be8753073e0d5a069c0d300da02f42df81ef03ce17aa069c0bd0b7e1adc35a87cb01a61b1420c82ae81a702f40698131017a16fc29940d3817a16fc3e587c71d9e01240439571037e17440ee81e901a6049c29641dd8b7e1adc35a802708be20ec1c081a50a4a4a8a069c049037e174405e85bf01a63ddc95141bf817a3b3cab886b50d6e16fc9e087cb03c606ec0df82af0bfe52a412440d3817a009c0ee80d2829f00840a782bd04810dce0f681e5039d0abe01382ae86031e9c6a68e5b06021c82114d3e10452554a19ad4cd0705011605e834f024a018c02281310026) (ReplayFast.packedGroup 6 0x4de38094df124d04367ff82db1f9d04267d48fe92076180480b40f588561c7c23240cd8ce6080204cd6250cb5020e0188111100a1fac0588000809b00ec23c8025096a02640268083268653d42938633094247849a084fd27c61b7c25a9343105220bc45388e327564bdc0e4834700f63794a038666809b013423c901a809b013425a80250a2e055c23c93432682466c2bc852123c233bc63180e900f5026623c9346809b142c075815718c636f40128483009a01ec23c91e1068a4bda041c47922dd013607a82210dbe18742248031096a055c034817b279a07ec09a93d5283e200c39487250d461d8c21193af114e209caf481a302fa21d473886bf11bd00ee229803b20ce4e4c04190e1009a53d482790ef0c3a3e44019806903f642e4398834b2151013601d9067277a033484b804d0106438427b90e708f2434451688a7120243bc2968099106d033601d9067019a43bc3b58108819b03349d24109868a42e2066c08321c200ec83393bd09ee114c9c980cd29ea413c87780eb0c3a1b7c29b813b09b10336041803b20ce4ef41a4852c81331cc41a790a8810700ec83393bd09ee1a84292919b209e439c87787690c3a3e440198157010614941a0904f1f22055c87790a90e7e05ac3988b99068a1e3a041d0ef209e04d484b401989421484231801700321f9201dc0250132413c01d847921a204248778621019a020c02b8f90819b188427b85270a4a439c87087690dbe09fc480890b114e20cc26c80050471020e23c90d10212111410d8ded09065c3c7c885f5006a07a411c90a9105220c49d787d70fe211ac23783430bca190484b87e3093e421c03c80830faa0adc07680cd050e056c6a941098a6a14dc870852523de17dcb874099804a11e48688f9102ae015c310822b0d421f8c09b82870131013637090ee807708acacf40258d4201341158025131e00ec25284ad004a431c026862104560434827847921de3e44868803500ae07a48548155105e238c1a190970dc20d3485c876b2756211c2b2810882ab188411c410d845611e47c890d102ae015c084c1f10131009601d84a5004a4ce401d84a5004a0434026815522ca405428b80bd0326072c977940b1062202c084415595de0432099c08b27fd0096086804d0c42009481c8013026611e49a380570d6602620a4c4791d8a4d1a099c15302ae002429381c714c90096012804d0c42043401d86830026241c41688f50d561dac28b89071062202c05e949903264024084c1570229009623c810d15de3e9c026810d15de45bc024803b006a015c012813309ee14848be86df0a6e0424414940929324562012c0350c421a0c0128013050e08d405f882d039623d4b799158826704349ed804d0c422bbc11580bd0326072c8ac82ed28161dac41788e310e209fc201917d079a522472f84bc821b00ec254804d002604349af9031006a04cc0ae92dd069a1a1ca05876b105e238c1a192ab0dc2199c2b28846826700ec25484a5266204349af804d095a439c009862104ea48a423c934300ae572c04c92dd04de05249ac84fd02650526024852508c617ccaa0825a826700ec254935f0dbe013401a80570a6e04243f4828700e5043601d84a9230640c40ab935f0a2e00ec254804d095a439c81882870c4200fc9fd883110160612026c03b094a12a4026933123ea4ef427b9031021a4d7ca288351068a0d2c30e828f160e460c95592dd0066055c09a873117290436026803b0952129499891f520624ef427b86a10d0e04348c1803302ae4d7c3c7861d0ed604cc09a8341255504d607486e1295904ce9af90312306055c96e873f02d61cc45cc410d89521294998903108f24d0c02b93bd09ee14949af93590c3a1dac36f8537026a04263eb88a708d6121426a404d807612b4252804d23ae431c080804522c9040601d84a5095a431ca4c92ef02024b243d5925105b6043480a815526724b2439f816b0e622ce2080d2ef0f56494416d933901120d04945408981d21b84386406981d617b49ef404d807612b4252804d00d2022427b85270a4211e47d3902b2072406c075853708d224049ef9499201102269de8fbc80d300ec25284ad009a2bbc01d84a5095a013402480691c62002488182230c66466c23c917d22de14dc0849137068204cc2a5878d0a9a1e7c3d387af0112022c04381e3068a0402099c8990e7e45240ae8bdc821311e48b78057233645f429b93bd09ee18cc11180090c3a38c4024803b01ea1dc45168469221e22a4480888d08d6121408481330e465792084ce1b021104ce01d86830c3a08848cd917d0dbe111c23c916f277a13dc51688ad0be218dc29b8049026638c40c641338c66088c0f5836f1ac61cc48a482992a8104262a593d30f1a15340a4879f0f4e022404581e3046207f2034c1330c6601a423c91e080d31294256804d026618cc8fd85170bee184c03491f10a42070c37081092365070ea7391fb0a2e070c1c5805700661a0c22381d10e5204248d9822101d24f549e6880310161f5c41387d51212190c32084890e0211ac3b182b08213539c0e1810909e233bc433868b05d5074628b81d109e214d4b82856a83a3145c8d986ff01d217b20e1c16b0e7e0b945c24069a3f6145c0344133894a12b4026804908c60b3423c84f7026647c403491e0826711e402482cd0066)) (q (ReplayFast.packedGroup 6 0x67c0ce90b8830b2124985417b8dc2243a09bc53b079500be30f802e81f73e041788fe881e31dac30e85a281df4bdc39692fa807b00f42f4820881ab066c01c80e90dc20f3c9fc8118815f1cb419c4099a01a3ffc3008fda80f706e4737400580ca02641df9451069e0024002834122721b8404c8fa90e4601ec8b340978c2e025a04cc34f001200141a0806522721b847d480852312026423c93bd052a45c427b872d01dd02661a7800500ca3ea48b380852312026414c91111e3a1c2204cc065069e00140428fa92312004c14a8c090e5a002204bc76d0a3204da042c375069e0014042847d22e10216002834f068244e4004808522fe13f429b87711dda44441af94c2810b11fc002834f22ce3c74028834b032e19a4004834122721b8471a915b0c5a088c7d48f0b0db21b4443f88850b32238c00984c106421a043b6818b230a449c2e085cb0d3a1eac0c7966f09360fca03dcf1d2d5900161a78009015e1dac06a807b000a144c01ec61d0e02537c5a94005869e0d04002904100f60024057803d207e144c276403d869e0d04002904100f6114c06a803d001202bc3b580131c4202143b985190af24132042c56f001218743808901120a229c47a8de5209615e482684af097501ee01e8005069e0024057834100f6411c82080fb0fc640fa03dc0d5069e0024057876b0c3a01ec7cf8479277a3e8423f84f71f4e1c04396863d013101ee03d8085007a02bc009834f00120d2c1a080971c42063ca3d40978ed603c488d84b5064a13b48b1819309ee45842bc85c2810b03541a78009015e1dac30e80fb08f24ef423f84f70e02240c4738085223a4494396863d0cb502161a780090c3a0354057876b277a13dc3808901114e18cc027803d06960d0411180971c421d942be856f1bca05ec27184e5010a523a0bdd16d0c5645f203dc0d5007a0d3c00480af068201ec896876b0c3a11e4897847f088a44dc31e948b0fc6445206ac005069e0024057876b002618741a085e90bce1b84820807b0d6223c447c88f70fae1fc444388e301aa1bf45a9912d0e5a44dc23d8f99225e00c402b846f0abe03b606e806e81ab0d3c00483410dc213dc07693bd225900f6002834f001202bc3b580130c3a1a841a080d5093605ec2f486e10d624104898912d11f200f4443964c82f70d3c350800501aa126c00480af0ed6004c30e817b0e022424482888711ea1ac4341904916a6457a0bdc34f01aa00240bd851322bd05ee1a786a1000a035424d8009015e1dac009861d0d061ac447c87fb01da411c03f80c51f3d03b61a780ec81e344b40df911a81ab0d3c00480af0ed6004c06a86e101e21a0c00493bd09ee0552078c34f001202bc06a86e10ed611fc23c80f081f71e0c27640f18c3a45dc8b5863d04521cb404c40d5800a0d3c00480af0ed6004c30e8341208201ec89886830d6223dc47988e311ce11fc89b82290bce38a2062c031123d00161a78009015e1dac009834101aa05ec002863323364dac3d584f7030a44c4899868301e1001619f80d5069e002405780130682001418187ab01f6446c92780c481f7129488f8685018b062c47896f2800b05ec2c780d5069e0024057876b002618741a087ab0346001456c81bf11f244b44438e791f3100167029115223e446c22186e104421dac30e86831b5a03149f888f111ee18e431d888b11c61c0437d85070e4e196411d8003000a03ec24a8ed108460f44b4c8574837f1dac30e868515b223c40c5d3af02de062a0d1d13722ee44941e7878683171b84659417b869603541a78009015e004c30e834102f64ef427b87ab030a44c489a82dd08fe1cb489b41858ed61b8427681550d06447a0bdc6a10f1e00243b582c11921056e02394f88277581c42b40d5869e00240ad86e106820d2c09d80d5015e1dac30e817b030a13b43808e031202229c08191211bca15bca184185869e0024289834f069602bc06a83410276056c0bd93bd00ee06fa0bdd3bd00121a843c782cb0ed613b46979123095e446a0adc0d5277a0d3c00480af0ed61a841a58341225a03b40ad878f226a12bc697415b869e0d0406a93bd225a0d2c076813b222a1a14705815b020644ca0adc34f001202bc3b5801301e31b7c0aa40ed8a26002206ac0af00260d3c00480d5069e0d040769137069e11fc34a943081db0d041a5813b09ee0d3c00480af0ed6004c06a91150d0a5bcc47b88e310b5035627b876b0dc2212c0aa40af869e002430e834b068244ac0578f9d01aa454c076915901e2453c31994f309ee0a5439687552bc9055630e85a70e0104ee34e87b51b6903c67ce82950e9d03b619f80ae81ab1a0c223834f00120d2c1a0912b0dc20884009861d01aa09bc14c829f221656648ac40d58d0651448a78715031501662228058815f0d3c1a580d5229e02bc88c8f9d208a51441eb80dd053245641e3910a81ab0d2c1a79045015e446403e8f9d0012004c30e84b301ba1972057c0af06960d3c8228f9d0062004c00480dd01aa51ec8a940d58c3a12b42c240af86960d3c8228f9d00620f34057914f01ba0354a2840db88fe456206ac34f001218741a58299053e442c1799158815f0d2c1a790451f3a00c4004834122561b8470a8e190026114c2598393015e3cf45a940af90fe22240b787fd065e004407680af01e254cc06a80db2a15) (q (ReplayFast.packedGroup 6 0x194002834b069e004400186e10c3a1dac03d802f00d23e1c0cd82f101920c9428e8fcf20260db412281c3201d01a63b5861d277a466c27b878f2966075427680c917b63dfc7c784a90fc63e2a017c00500060034370876b00f600441a5802f0326067c9e18069277a466c27b84ed1fa501ee020851f00f501a69e18fcf021a02240ad900e805f000c3b5800d000a0d2c300802f0f563f3c08683cf03a100be001876b0c3a00343708011277a466c3d584f709da1c040098fd3120a23d49df82d11fa1000e0088005001a03a4032834b069e00bc0348091277a466c3d584f7206a3f64009819f0ede100c4378873275e202c09480030231024602390190082187c0488193033e40d405b93c31fb21a1405f8ee31e7221fc4418761275e23d46aa8f0d204d02fe2529027011a360a05bc2db017e022c7ec4091a032187c0748515020900be7ca819b05e202dc8cd9019005e02447ec40b79f2a1e3c81a81d50ede051a048c61f09660cf4083903500fe0db48134069801a0f3c3d58fd880230d041b5800d000a004403493bd09ee024405b861d09da1c044808903120a229c47388f50192038c3d58fd500261cb4b7985e50cb5038e006801100d24ef427b8f8d145a11e47c440c98072066c06540b7802201a49de84f706820dac002800d01d240e481780c91f2a00e40cd80b681931854002800d01d21eac7ec8013079e1a1409d832e8123004403493bd09ee0d041b58005001a03a43b5902f01920cbc42c88af012103263b593bd09ee001400680e9079e0fe47ec87ab1f2a00e405bc1191006229c048ca2d08f2407a034c34106d6001400680e900ca0d3c10c8fa300d21dac80c804108b6041443f83f926d101a61a78fa306820dac002800d01d201a480c902f0082116c082887f110605bc45388f5065e37941e783f50ade3f646d68e21204d01a61a78fa306820dac006800509da1c04484888704e240447e78dbd0f563e1a008c34106d600141a7829f07ae3e8c034876b002101a6002800d01d2406430f810503360cfc7ca40118c3a1c04484888704e240446de94351f0d0036032800506960d04008829f00d202447ed847f001a3f74a1a80fa812300441eb809106820034034834b24ea0044002833f00261dac019861d212202dc0cd8dbd01ba0bfc0e19287029648bc942836d251102c602b864304f65572048c00506820034034861d002201941a584530a3e02440c38193032e01442ac85cb24f502460028341001a147c01980690c3a116c43f8091110623d444288e30fae004414f876b00f6179c05895fb019250d484940c9896603c2058c47d002102461a0800d000a147c01980690c3a116c444880d00220d2c0ab8187279a3a1c071809101620cfc84740b1800a01a40ab80dd03a5024629a8341001a001428f806908a61dac0cd807b0dba024484a80512911024619f801080d301941a0801100d20f5c946406986820034311800500ca0d047f48011053e0d2c0c39435031500461a0800d00ca00141a580b1031e01a49588fe90c2e07ac946851f124e21fc4448885275e203447188b90e5a055c0c393cd1ef253842b6818b0662100400885e90f560ae491a4069831e02c41a0800d000a02440278633277a0b3423c84f700d23f8c1b58fdf01d64f7c29b80c880d30244319804f08f202c41668341001a063c30e8005006603e4034817f252501a61a0800d00d2001207cc069254902461a0800d031e1dac0588005069e03e47f3928b0066147c048909709660bc401e4091a5163b54006876b0c3a088c02387ab24660b6c11f8101011a02e40c980910dc64a9207cc341001a063c0588065000a0d3c0f88fdd01f6011c7ee80411b1e00343b5861d04461eac7e482db047e12947f0808d0172064c04886e31fc502460e0808d0af235dc08180910c0a03e207dc51f0ed603ec7c08277007907c61a0800d0e5a0d04006818f0ed6187400982950c1a23ac47488e311ea1bec2f496f2831f02c41a0800d00ca00141a5927f24fa3f6c30e818f24ea147c019861d08b62214471872d1ef2179c382418f8066013c31982cd031e49e2058c341001a0194002834b0f1e02c493f927d1fb60b7c93d81f124ea12bc0fd41f1800a0d041a58fdb00660034032927f0c3a11e493b817f8e5a055c10040b18682003403280b10eda1dac95640b186820014032800d016205fc0fe93bd08f213dc0f88fe904ee1cb43d586fd1f922414009868511ea5bca0f8c341001a185c00280330e5a055c0f8929504030a54a4241fd83fa5b0c0f8928883fb0c347ee417f869601943c78341001a00140bf92ad1fca1dac0fdc72d02ae35041e08b7482ff0d040068617069601943c78005069e14743b6819f1a5e2f6c0ea92a31c562dd43d5872d02ae1bf47f48fc9120a004cb8e40b1a5564ac47f380330c3a067c0c38157251605fc23c8805252e1fac0588ec483e31db428e872d02ae1bf4a6b817e83d7013c31982cd0c2e00cc0c792a683d3145c0ab8033026907466079350839705bc9a841c385e21a0c03f944d2a8a0a820dfc299271102be30b8517112202ba0dccfe920163f5c37080cb0e024ec49d341a383364384876806921dd06760ce819f033643a20ced0bb033a4c320aad0071fb61da4370801302a9063e39681fa831749fc0cd909881e30bc40784185830a) (ReplayFast.packedGroup 6 0xc017861d00221dac0f44039800a000c017800d10420044017807f0ed60034370800500f60164008802f00fe00e4006800501064d4442b88f50ed6187400981d103264f0c92886850d55020e02c8039002200341e787ab24a10166008802f00fe1dac30e800d000a000c01993bd09ee016203fc039005e00440028003001a01943d5807f079e208492f407f80fe4ef427b800d005e00140018033058d01fe017800d000a01fc041935110b2221c1384083801a00bc3708011000a01ec1fc860080ff0194006802f000601fc002406f8022003403283cf0f56494a01cc06500de00140068003002200bc01c8219010601fe410933680ab0014008819b005e000c019800d01d2088403280d502f60464929835f10121f8c0df9327244a111c03f80550fb9020e041819b01d2147c08240838dc200cc07490ed2192147c04b810508b601ec0cc887f0ece24740e5406f80ca00e410c800d005e1b840088003000a1dac037807b1042431a037c76b0a2e0322029c0dd015900e6002800d005e00e430e93bd09ee000c01980110ed6016201cc02f000a000c00688210072466c0088003000a0034074806521da068c0294039a77a13dc0178011000a000c019800d01d201941a5819d00721db4065861721da014e0ab8068807320849ae402f800a000c0178011001a00e414f83d702ae03a4a1a80130066432c412819b0222201c40287f70fd601bc0564039805e014c01c9339000a000c0ab80110066003407482950106432c0cd83590e69020e0298039000600140ab8047005e4ce400182950026019410c801106960d040b8808306765b24b89937f07ca5002041c01300060edc1de82991656489c52883170c0501be005806e8073001400680e90006055c01993bd09ee045c40287eb10064ebc008847900721eac0419261268e052416d83cf0d0a015c15a831500dd020e40288e7100605bc0419255079e039c2f3832e810720144738cc2807311e4002800d01d2000c0ab8033277a13dc08b88050fd6004401c819b00d303740414039a1de00e486a4053805e00140018033001a03a4032933b277a055c27b8117100a1fac23f936308f24d2401cc2951d8900be0088005000600cc00680e900ca0d3c229802f1e3a055ca4b8775022e178410c880302de0cbc1e79263067e1f8c0d3402f8c3e000c002800d01d2055c28a9496802300140018157069601940089315005e4bcc30f8005001a03a41a78f3d292d00be23c93bd09ee0d2c0088005000600cc00680e925f6055c08b88050fd63b1423f8295262500461a5802f000a003400180110d1200cc074834f011201a4977829f015e05bc7ae93cd006620143f580dd06be0004037824700a65b7490a402f800a000c0068065069611fc0178821262100be23f802e8023000c0068065000a0d2c0088039104211fc98840398696019400892f10006003434480048023000c0028157007211fc14f8011032600340028003006603a41a5834f015e11f40b78f5d06be11fc01980e90442024404c40af90063cf408b40999de642ba048c0470172338c03c808d2dba092417087d48113000c0ab800480d3000c0068821000900e601c802fa77a13dc30e800d000a000c019834b005e1da402cc157026900be23c93bd09ee2084985802f01d24bdc9e68ef9145900e6006800500061a241a58005001a000c41092ee805f466c982401180220aac342802f0c3a00343708005000600cc074822106960d3c01c829f08fe11f479e92e7121e04641af880300b24854368811280731874002800300660034074834b00724ef423c84f7019604643b4880310162424af288a71ad2058c077919b145a4c1201cc02f001a00141a5834f015e4bba017c61d000a061c0014011800a000c008861d000a000c019800d01d20d2c01780cb02321da4401880b114e242401c8d6900d21eac9239249233611ec9228a2d248101a685b90b9233611ec85a8a2d216100e61a590af0f5648fa017c5170009004630e81868007003403280050696000c81d900b0dc200440178fd7079e4d4442c816f115e221c4808271202e4ef48cd84f7205a28b47bc901d08f640da017c34b00ca000c805800506820d3c0348109277a00e427b802f206d01a60c9819b27863e4a01cc011001a0194001903b0dc20d2c805800523361eac8168f931d3e535c7bc402f80220d2c03280032016001400680e906820d3c19f8f930072066c08c81091006466c23d88a7205a28b480e401186960194001900b207600340028341069e40cc28e819f0eda042400887ab1f26032430b847f206d00461a58065207600141a081b90c2e0f5c81b4003801a00141a58341069e000c806861d00224ef427b802f200e1da403487ab1f9a1a140aa40699f0a52cc01c80ca805f00449de84f70696000c806800d000a163c8cd9005005e0aac3d58f8500d211fc8044069802618743708f79120224140b788a711ea4d446f2817d095a4fba017c003069600448cd9005277a13dc006900d0dc200147e6802f20122c2c7bc835f1202229c1198a2d0c7e40040df8fc2805f000c1a58011233640149de84f70c664034006834104460a7c23d90010ee214dc7e18eed0c920d7ca408553058500461a58003201a0034370800506823ffc04c8041072601ec0c990070ec201442e54003801a)))) (q (q (ReplayFast.packedGroup 6 0x186030813b004e1064b7680d5047a059c12b84db0199035609a813b00c210640ec81a92aca0d741aa8121299603363e5878a80c31b1c20c8135027601840a282610616095c12994c301aa1f2c19d80cd0cc5035609d841900c208f401386c7028a0984185825709b6094c12a8791037a060c06c82bf0f9602da030c6c7083204d409d80270f960d741aa85c9025e0354047830b0f22018412980fc80d301a419d4147954e0c7c603413b80c604d620c80650253065c19d411982e21f2c0fb41178daa019439f4111894601b2086c81d1919014e009803100a502a60548020821312d40364107895e01b2081c72f0c4639bca2388810bce4ea2080c4a500d903ee1bf8379081103e61c5806281e31adc35a843281df4dac24040ed80260082073c4b300d9032604487510191038e126960c8023004408140238022008a06fc01102c1036e008818c81b3004412040d5802206ca066c0110925032e0088224819300441ca40c58022117a05fc011034902de008840e815f00442c340a580220e8a051c0110bbd001e0088006813f004432240998022160a04bc0110b890246008859a811f004427f40898022080a042c0d909ba1622041c011035e060c0dd800681032feca0e8c0680df093c037407f863e2aaa037c02107f609f2036c06d00de0efc009806f00da0ef45b1406d80fe01bc33d94450e26004c03683ac80ff004c647806d2b4101ee17386b880db0044037867d2bb201b4363802700260a9c1298257040e0c4c647807b19220c3c0a7845f076901ee009806f2bb231dc646856100ee321ca8f802080df1cdc8d8806f0026568203bc5af010101be03786790026323c03b806d00261cdc64882fb0d4201ecb37802080f7004c6468331066e31aa03bc027002605c43e586db0d6a1adc39b8c8f0b9e5992037c013191d01b6037806d0cca004cb248c9080db004c646806d00df004c2eb406d80da19940c8801304b226e44dd8a9d004254b4635406d8cca46c43ad40698cd61b543e580cc80b7004429f832d054d01662578dc680ab59c47d3403d89661dac01e4043a70a0154149804280ab01549c28fc704f2010a02ad3850522010e0019600806b39ec9e994cc805f0d6c0018356801700bc8ac800b08fe453a017c02f21f201548ad8657050a00d482280431e1100d601790f91f3a00d432b828500b2010c7944059805e43e4005914f00aa01648ad40439056239c41887f110521f5c01790f91f3a00d432b828500aa456c310800b229e11e4021915080b30b5c3459118805f002c8a780db0026002c8a7805522b63e7414a802f208a18ac02d402f80aa456c30a800b229e18cc23c87ab22a244642228ecb043e1a14474805911ea455c35587690011002e7ce805500d243e4005915b22b205dc8228195094a05948a9400b80d243e402a915b00161294259915302ca4112005c06921f2004c02a915b0c3e246444487fd005e411406e800b018900be02a915b0c3e246444487f300d243e419f802f227a099c885406980260a1c008805522b62d942e68f6b0f8a12bc252915509ee41148ab810322a5002e0058b430522021489e405b88f2454202ac05500262a747ce80dd208a02f436a953b0e6e19943f08145002a0aa202ac05500b6005489e914f0026002479e8731159243e4a4e8b0702d62ce40ae8f9c80b7004c23f847922b245447ce80090e5a54d487c8003227a05ac0eb808e80b318f402482cd0012455430b86df1eda5c6202ad0451f3a00c406e801300aa454c34b84ab08f211fc8ab915122b2398414a90f914aa466c1694055a08a3e7401880dd0026006c34886d522b20a5402a862f08f2077c8a8843314aa2a9c2ad8aa880ab3e7436a9159052a411406e80130036453c00a84b1227a455c00480550e5e43e4318805b15510156008914f16ca3dac34b84f70a0e06dc8aa4039814a0ba4010402f853650d2008c3670022027c121842d084e0a9460640118022027c121945100060a02008c02f0022195c3db87a503ed00be04f824308110046017801100ee015478780391baa1b541824039813601b401c824a80ab015436a84290f6e027c121805515c200440f381ef085a109c75980131bd20bdc77a8c51189e0f3c1f88ed509d6008202ac09f085210b402a809b00da57fc164824b002600e47598c4d1da901560178077085a109c2368dee80230044017c42d084e1992008c02f002201dc04f8429085a109c02a824b013612cc606826f0daa037c7338da108823adc41482f727363cbc23e8f4280ab004401cc42d084e028c606402f813e090c1a684088023004401783511cc500be0088013013e090c215842704560d341518ef50d32097a008c01300ee38c40088e632d163dd2008c01303ea079c215842700723bd434c816904190036019879a800b1cd45c380c48007001400680e900060044017807f00aa0fe4676935080ab01ec02c802f000a000c019800d00ca020c034931d02ae145ca0f806f00aa4322034c08300b200e40018005001a03a4032847b02ae0cfc03490d28107000c02b807b00b200e4017800500660034074806508fe055c28b93cd283e201403787eb01da432203fc03907ae01ec02c8039005e000c032800506960cfc86480dd00a2065c28b8aea80f700440178005001a000c019851f0c460aca02cc005001a) (q (ReplayFast.packedGroup 6 0x4dc419383a70006319c09c806d087e16ac12183690bb5021601683ed002632b4014867d071605c41db81f719061e7c3ce87cb283a32c4b068b1b0b1e16540428ca8805b00a433e838b004e05c400983b7074e07dc3cf87cb2c1a2c6c108805108c20bf4432824304aa00b415d83fd2892159c632822d190100ce85e90b90c2e4274019905b1f0a02d4051882a8067023c7c2800b0a2e42740ac90b90c2e1f3401982970206521485784792161023e84e8349211e3e1437080a70a26023c85740a7a172185c79b89030147239c323408f8c66143ca7a90b6810712fc5a64081814e02a203fc007090101ce01f8e8f00e501ae04895c704390176012935c806b53342a1803480ab18a45c0404380861cfa00fc289003d010e36387cf03ed004600989ca801301ac008913f0b1e3e6c02190f708fe4ef48a4879508f20a54004841d2281010e7cd80130022015489f40118022452c36a91490086410c008914b1f361b3c204802700da037414a84a70186450c8a08691299a194c062807a8087010c87b8f9b002602dc3e88f6a808701ac008914b008e18c40a281710dae028c20487a700ba036c07d8834802300a4008826f1f3645243a780088023203c7cd80e7208601b4008848f21ee010c43f939b08fa4504a1a829b221202c43d5911680d7020403f904308fe3e6c23c9149006203748a0829500ae01c43f988ef00d5020603f9043228e44fc258806c80ab11fc02a861b229101fe8a3807f227e020403f913f228e3b3c08891428103041c8a5407f88fe452423c8f9b2282002439f807f2bfa14d40b586ba80ff11e48a08f9b08fe45243eb88e5052a224a035c8930011019e254806c80c3034c0ef40438c3e116422d801189ee002428780430022451c9de90f705da0bbc16b913d2086445c024813280ab11e423f9141027e4522021c4f700224ef487b847f08f245247cd91410e5a54d2008c4f7227e257c2ab84b3094a410c0089142805300a404180430026301c01491b12c55010e01487d3002646c4047960d00c605c4028847f03ed00a60b88013008600a4010805500ce1b54035825f08fe01fcb6e94c30226018c671806100da01443f182e304ca020203fc171181a01540358137081101ae0b880430f963034035802700ce04ac2dc8063025a0222035c171181a04ac02a8043004e004c35281e503e6033c03580f5076a047c58d406b981a019c02187cb004e05c4ab587530ce206b2033c0430232018a02ac043004e19e4066404380861f3c606802702e219e436d8d4d1e220b9c11384c10fb20b0a021c01300aa320400980551906158402140558026015402181470026050202ac013028e0c7c02180130239010e0ee80432d2a01fc035804303ba004c02a8c090026302c06c81430026558c9e980df18090156021807f028601ac0ee801300aa019c18f80c71546558c9e98aa501bf132c0bc8e2b0041031e00980c680ff004c035807f01be015418f80c71545037e03f806b0026302406ccc03018f156c0a3407f8026097c035804303ba01fc01080c701b2302a063c013028e004c0338077004201fe093971080d7010c0ee8013190601ac0938c810ab65c4463e406b802632040098021190a320c02181dd181a05c4a9588cd117e156c63e8e7700da31e4031844d18fe558ca8e84dd046e04da021c0130086008403f8c83190a2fec54d8b2b0f7a01ac640806d018e31e203fc01300420e6403f8aab01b301dc0a3407f80260c7cb174067802601fc642405580262b4c18f8c828087004cb1780df0dae1e740ee813101b201b40c98c0d02e2010c031806700060dc4b51805501d256d401287e32dce50bc25f81f9093216ec0f280f303fe1f1c02840e980260a541448fbf1f62185407481050632219c58d40df81b205c40fb806281b3004c23e83db00c503360788496816f0a1c14890f6811f09bc041c3bb00c501561c38054802f004c1c58ed3010603e400b808f031206c41ce86090ace115204bd3e108ee193c19a408f81060e2c769867481070e2c39f80178cfa03e200ac679022e133a003c0bd08f20054047800700a21e62003c08f08fa001c00a83a9077a5c449c4804302d90056003847908fa009c20487a3299e533400a8017010e022c0469493006a39ec2a293e101b609cc2998cef04d2122a00ac47d0176568c031400788fa009c0038409002a020ca864015a99a0114043808b29260aa40a6400788f211f40478097002a011431a8051037606bc00381c7004e037c04183430116023404880b7019a1af431a84710db61e7416a837a819b15141c240b7804e337c2a28552812f037c0288a64811f045c23e84ce80d3053c6a6401d85f60b9c00e406788360f2c3e981f680c30fb4094405b804e14e2017c125021d00a603081350276009c20b80670b7a16fc01781c9002605c41a987cb160e01a435b86b50ef62fb409280b7035a0e841068028805f019c09a813b0f96106401780690ef6025c047805b0cc5025e09d8135160e1322033d6ed0832019c066806101b207640ea802f0f964f0404b40d990221044a8481d4819b5bb4033813b004e1064951821480cf018409a813b004e1f2c06680d901fa1b6c35b952305520d44025804503521e2c9bb92d30192136c033859c81fb1b3c6c440d98daa046a06ac2132936073a066c7531a69) (ReplayFast.packedGroup 6 0x192023c00b1fde11fc1158b9d008e3fe41158ffd0e7e1cb406d4047801611fc7f7400b8016009e00e8ffa801701a403a8ff7004e01147d9804700160bb402c80750a1a3fda03ac069004e3a040808ff280d3114c034402788a63ff4013800b00d23fbc023c06d095e52647fb402780ea00247f780271f06011c03684a523da3fca03ac01300123ecc7f7968b1ff901a6350854900d901967c181091fed0176012803b00ba12ac9a94063808602ba030c01d109900f600e9712806755b400e8d00805b0014016402785e200f2002c029077a00a403081710126095412b8091010a054c00e816b28b60aa40928351008a009cae6826300f20014426806e800b00a413780130066002c09e80a9000901860428171005201840f08217042600740ed81b101ae5b24042802902d60aa41a8813d030201ba030c0850052042ca2d816b05520a9c3a083491cf612041a887812779017e44d87330e624d7a02dc01d05f5015600a805500520ef4016808e80ab104c05e403f83e6153a013c02707bd007e00e86ec8017016c04280230c2a007c7ff800b1f0a00fc7da82891cd220ac47384791d96400201fc06d003e3ffc0058f85010a008c25a805e803f002c7c2801d00a9002e0319007010a008c0308fb50512004c05e81c7201a002c28b872d007e007c2f380d880c700748058085004601847da82890026018c7ff806d095200a480182a908f20354059900080c70074083900a80c3016c03681652006021401184a509523ffc02fd007233611e480290010c9a403202dc01d20150156073900a809f1bbc26b404b8f461022020c67d00730074ae7402380464aec03293110072012c80480390136008c95d806526220104989861d00da12d4026930b00ae149c9de91c901ba0942020c0232576019498880c10082002c804803908f24bdc00c9305013a01b2020c00b0072026c02a4039a17200e41688041217100e601192bb00ca0304988402380da00e402792ef0966008c85c4055830a0754076404f8072402423c92f700ae013c0058c1723924ef4036802505a242e404e84b5260a1484985404f809e0074988804521720154084930a80ab011485c80e72afe4bba027cc110051012e07392ee80834bbc011c06d007212bc9858025011a5c0c005801301364c4c011968b2391008e85c806d004600e600e9310804701140238025095e4c2c04680b90326002c02094310ade15e40119304806b004c07140238a1203ac5ac8104803b019403180350c5e019433e82a9277a053c72d80612c3a02c402780b70046009c009801d059a1b2458d401d8026009c31780650cfa0aa49de814f1e2201d40348e5b00c2587405880b700da00e400e877726fa0b3c010813100220dcca49401d802619f415480b71da63af412c802103c20794167858b003a4df406840398026009c31780650cfa0aa49de814f1e2201d403480612c3a02c405b82a700da09bc011802f00420b3c01c8dd91d7a09641a881e103ca162c00e80d1010221ac21080a3219e3e3c07080a08073004c1068253011d00d636a8023090100be06780168047008c36a8065299a1b32011c02708e2008c0328055006a00bc05e85cb0116012c1ae8d4d00ca2fb46ec80390f6201bc02d82050fc613ea01cc83f007242da02dc7b100de0394102404b8116172c05e8d4d00aa009c31893bd0d721a4402d82cb040a012c06f405b80ca00e485b8dd90f6100be01a8d4d08e2009c02f8631277a396c03a805b0112017c3188055016e00bc72d806528f2353436a845100960484118808e80bf019436a8272806b017c6a686d500ca1b5c173807b00c61b3404f8e5b055200d402581230461017e6a68471004e0b9c063807500b6017c23c808980ca018c02a840901a61b5c0e68089292600d202fc479075d015636a806500aa03c4153847916f9015603280630dae1b3c02f80bf013e019402a86b880bf019436a84510dae009c3d3871b0e3e1c5c2a18661004601ec348869305520a9c1a880b7015611e40f681e50b1a508c02f831106e5035604680d4814b189405240b38166002a078c06500c503be16c808a81d30094b1e40df81fe0e3ca4440db8552054206cc6172bda33a206ac01b2a1900f628f803c81a719f403f40cf824a0352066d23920f612cc91e40c9871a06ac34886d5005205c415380550d721b5c10580c90ca20d92063c0651cb6053c03140b5816a0022062c1250c1d030e09297108057049401540c1804a01b2052c6211f5900ee01d90ec8147000c87790a90e621cfc051904f0a2e0564a2880130cd9028e1a8945121721cfc8548731002610c464188e1086e57343cf81e3163609acb064091840e00a2045c4cd0b2e028a00dc0c1037606bc05281c50036060c01480c1053a06ec0d780a5008a021c04580912b8e524c73d826d0be604c407740c1808a10fc01440b7808e02f40b8937f278221940148015008a000c1ea8010816b015c00640b180061cfa055c0c10a9902a60408aa9015629da053d0ed00760682051c5b50ab100460d8816b0021023e0d880118022004c38540858cfa00a203bc6df09fa14dc26c40438cfa010a016c065010a004c0168b39195a00a433e838b02e25c4c06b8c83196201dc37c806c80ef004c1c580290cfa05c406b8cb12e26320c03b8021036a5394554820f087a))) (q (ReplayFast.packedGroup 5 0x643e44009802600141064001803e006423c803308a6010c33e806100b6000400e806d0f82008c0048013041a1ddc010800b01020b3c85090ab001e0c1a004c0190f824ef427b847904de064c00b8131001600240ab800d022a015c40290a10fd61cd2011c019051e1f0200cc01f008600b200bd51f002d003e66193b32e310006000800f000e009a000c06d002619f400e800121da029c01d8025218e3e4433e801d21da1f8c84386850c3e00ac0c9800f04de08bc01b904f03920494011953b078a0064001906680333dac156876107d50006015800f0cfa007400087e3004a00c2000c02b001e19f413780010966006423c901524a200bc784803f23ad00be03e84790cfa40540c988310ff6014a00cc67d000212cc25a802b001e09bc01e801900060314818802f23e900fe14c84df244500f6026931a803319f400080250902003c00c83bd077e2c6c020854a800319f400e800124bd00c6b2780e900ba000c23c93450062462429381252c1a4824360403180ae007433e91f904de055c039402f81ba2a9c528855d0bb9000633e802b00fa064c007826f003a00bc5539037006202b43fa87eb00e2000402b8563268a2a8423c8050805f19f400e80dd206d00ae036802b001e19f4137801d004a593c07490ed000611e404091f9268a263c02b80a5197d00ae007867d0fc6007c02d86c7292612fcb73806103da05d4a98806f0045007e33e8171000a007c01e808e801f003c036867d003a00bc01d802b000a004c01f402b801e01b433e802f000a09bc0c9802b009a1f249de801709ee04c405a8ff8805719f400e801725c5003e023802f001e547c061802b01ed011e00280bd001f01b400e867d01d206846e684090cfa1204a678063001e39ec02d8674807f02040868a510ace15745548467154500be05b87c8804f026c33e8481004e1a2c3e380bd002a0154043953b29260ef404740278cfa007401d806c8023114c00e867d0072511403684c925ae102c3f182a70902012c5be801102be020c3c88579007d004600794cd27a611f4a6783330e3e01fc03180110196132404c4011a99a4f4c12987d30f96004401780ef00be06c2008c0c900d9003ea6693d308fa533c04b8253012a013c39f80cb0fa60042005c02700163fbc0238fb3001e3fd48cd8ff700b2019c7f9405980163fbc03282d11f05003e0328f83008e3ecc0058fef0f563f2c34284791fe2111423f8ff90c2a016400480eb001e3ff2032c09b00c9003e36f863d0a6e01dc45488ad111a003c2f8406580163fbc0238fb308f211fc7f88ff900ca466c7fa864d1ff901660058fef008e3ecc319804529ea) (q (ReplayFast.packedGroup 2 0x1143e4801b0179000e0008003009219f401c8007001202f400585210382152c002806b0175002e00080090f92015405e867d000e00540098039254615440b94009816e0002001c0d300030034001801f008619f402d80330012002c000801f05ea09bc00e806d25ae1f8c06680112596427c06e8610801b) (ReplayFast.packedGroup 0 0x1480010006005433e8039000e00d2001c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38801 : (runProg 6 (evenMask 217) (s38801,get4 s38801 0) p38801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h44 h68 h86 h88 h90 h100 h102 h104 h108 h120 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u100 Z2062 100) 104) 120)
  have u112 := (R u120 (R u104 (R u100 Z2073 100) 104) 120)
  have u72 := (R u120 (R u104 (R u100 Z2075 100) 104) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38801 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3403,(R Z6830 u68 68),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4520 u102 102),Z7304,(R u15 Z760 15)⟩,⟨Z1520,(R Z5201 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2532 113),Z6108,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,Z6937,(R u1 Z206 1)⟩,⟨Z979,(R Z4772 u72 72),(R Z7587 u122 122),Z979⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R Z5369 u86 86) u112 112),(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨Z2700,Z6258,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7049,(R u65 Z446 65)⟩,⟨Z1168,Z4910,Z7709,Z1168⟩,⟨Z2141,Z5701,Z2141,Z2141⟩,⟨(R Z2990 u26 26),Z6497,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4156 u102 102),(R Z7162 u122 122),(R u79 Z646 79)⟩,⟨Z1388,Z5037,Z1388,Z1388⟩,⟨Z2330,(R Z5960 u68 68),Z2330,Z2330⟩,⟨Z3217,(R Z6718 u68 68),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3463,(R Z6859 u68 68),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4620 u102 102),Z7358,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5249 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6134,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z256,Z3682,Z6973,Z256⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z4792 u72 72) u86 86),(R Z7611 u122 122),(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z1922 u102 102),(R Z5402 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,Z6308,Z2753,Z2753⟩⟩,⟨⟨(R u90 Z491 90),Z3881,Z7076,(R u90 Z491 90)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z4933 u112 112),Z7742,(R (R u24 Z1205 24) u56 56)⟩,⟨Z2167,Z5752,Z2167,Z2167⟩,⟨Z3068,Z6545,Z3068,Z3068⟩⟩,⟨⟨Z691,Z4232,Z7199,Z691⟩,⟨(R Z1415 u26 26),Z5062,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2357,(R Z5994 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3250 127),(R Z6739 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3519,Z6888,(R u1 Z44 1)⟩,⟨(R Z913 u86 86),(R Z4696 u112 112),Z7435,(R Z913 u86 86)⟩,⟨Z1659,Z5296,Z1659,Z1659⟩,⟨(R u49 Z2606 49),Z6174,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3735,Z6993,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1070 u86 86),(R Z4836 u72 72),Z7643,(R Z1070 u86 86)⟩,⟨Z1990,Z5459,Z1990,Z1990⟩,⟨(R u63 Z2826 63),Z6410,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4028 u72 72),Z7109,(R u79 Z543 79)⟩,⟨(R u90 Z1316 90),Z4955,Z7784,(R u90 Z1316 90)⟩,⟨Z2215,(R Z5816 u102 102),Z2215,Z2215⟩,⟨(R Z3122 u108 108),Z6592,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z712,(R Z4288 u86 86),Z7239,Z712⟩,⟨(R u90 Z1436 90),(R Z5134 u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6034,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3268 63),(R Z6767 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,Z6909,(R u65 Z128 65)⟩,⟨Z961,(R (R Z4747 u72 72) u112 112),(R Z7487 u122 122),Z961⟩,⟨(R u100 Z1753 100),(R (R Z5343 u86 86) u102 102),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2671 u36 36),Z6220,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z375 u40 40),Z3773,Z7024,(R Z375 u40 40)⟩,⟨(R u24 Z1088 24),(R (R Z4877 u72 72) u103 103),(R Z7684 u122 122),(R u24 Z1088 24)⟩,⟨Z2113,Z5591,Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z6452,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z594,(R Z4092 u103 103),Z7131,Z594⟩,⟨Z1343,(R Z5003 u102 102),(R Z7851 u122 122),Z1343⟩,⟨(R u44 Z2254 44),(R Z5853 u112 112),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3177,(R Z6669 u122 122),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z742 79),Z4348,Z7262,(R u79 Z742 79)⟩,⟨Z1491,(R Z5174 u112 112),Z1491,Z1491⟩,⟨(R u49 Z2511 49),Z6070,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z6810 u68 68),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R Z6836 u68 68),(R u1 Z7 1)⟩,⟨(R u15 Z764 15),Z4536,Z7322,(R u15 Z764 15)⟩,⟨Z1529,(R Z5206 u86 86),Z1529,Z1529⟩,⟨(R u113 Z2536 113),Z6117,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,Z6944,(R u65 Z225 65)⟩,⟨(R u24 Z983 24),(R Z4777 u72 72),Z7593,(R u24 Z983 24)⟩,⟨Z1875,(R (R Z5384 u86 86) u102 102),Z1875,Z1875⟩,⟨(R u49 Z2717 49),Z6272,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,Z7056,(R u65 Z452 65)⟩,⟨(R Z1179 u88 88),Z4915,(R Z7722 u122 122),(R Z1179 u88 88)⟩,⟨Z2145,(R Z5720 u102 102),Z2145,Z2145⟩,⟨(R u63 Z3025 63),Z6510,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4176 u112 112),Z7170,(R u79 Z657 79)⟩,⟨Z1393,(R Z5043 u112 112),Z1393,Z1393⟩,⟨Z2344,(R Z5968 u68 68),Z2344,Z2344⟩,⟨(R Z3225 u122 122),(R Z6722 u68 68),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z6870 u68 68),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4652,Z7392,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5260 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z6146,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z263,Z3699,Z6979,Z263⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z4797 u72 72) u86 86),(R Z7622 u122 122),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1932,(R Z5410 u86 86),Z1932,Z1932⟩,⟨(R Z2774 u56 56),Z6318,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u90 Z499 90),Z3915,(R Z7081 u122 122),(R u90 Z499 90)⟩,⟨Z1247,(R Z4940 u86 86),(R Z7747 u122 122),Z1247⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5797 u102 102),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u44 Z3083 44),Z6560,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z695,(R Z4254 u86 86),Z7217,Z695⟩,⟨(R u90 Z1423 90),(R Z5073 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2361,(R Z6006 u68 68),Z2361,Z2361⟩,⟨(R u127 Z3254 127),(R Z6746 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z6893,(R u65 Z68 65)⟩,⟨Z926,(R Z4720 u112 112),Z7441,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6188,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3741,Z6999,(R u15 Z315 15)⟩,⟨Z1075,(R Z4847 u72 72),Z7649,Z1075⟩,⟨(R Z2002 u40 40),(R (R Z5477 u102 102) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6418,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4046 u72 72),Z7115,(R u79 Z551 79)⟩,⟨(R u90 Z1322 90),Z4961,(R Z7796 u122 122),(R u90 Z1322 90)⟩,⟨Z2235,(R (R Z5824 u103 103) u112 112),Z2235,Z2235⟩,⟨(R u63 Z3128 63),Z6606,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R (R Z4300 u86 86) u112 112),Z7245,Z716⟩,⟨Z1440,Z5141,Z1440,Z1440⟩,⟨(R Z2399 u102 102),Z6042,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3291 127),(R Z6780 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z146,Z3591,Z6915,Z146⟩,⟨Z966,(R (R Z4752 u72 72) u86 86),Z7569,Z966⟩,⟨(R Z1786 u36 36),(R Z5352 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u120 (R u100 Z2679 100) 120),Z6228,(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3795,Z7032,(R u1 Z414 1)⟩,⟨(R u24 Z1092 24),(R Z4887 u72 72),Z7689,(R u24 Z1092 24)⟩,⟨Z2122,Z5607,Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6460,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z614 u108 108),Z4104,(R Z7136 u122 122),(R Z614 u108 108)⟩,⟨Z1362,Z5011,Z1362,Z1362⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5859 u112 112),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3194,Z6692,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z746 79),Z4364,Z7268,(R u79 Z746 79)⟩,⟨Z1497,(R Z5183 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6086,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3351,(R Z6816 u68 68),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3434,(R Z6842 u68 68),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4552,Z7340,(R u15 Z768 15)⟩,⟨Z1536,(R Z5213 u102 102),Z1536,Z1536⟩,⟨(R u113 Z2540 113),Z6122,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z6961,(R u65 Z233 65)⟩,⟨(R u24 Z987 24),(R Z4782 u72 72),Z7597,(R u24 Z987 24)⟩,⟨Z1893,(R (R Z5389 u86 86) u102 102),Z1893,Z1893⟩,⟨(R u113 Z2732 113),Z6284,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3866,Z7066,(R Z480 u26 26)⟩,⟨(R u24 Z1185 24),Z4920,Z7730,(R u24 Z1185 24)⟩,⟨(R u44 Z2149 44),(R Z5730 u103 103),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3049 127),Z6524,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,(R Z4192 u86 86),Z7177,Z669⟩,⟨Z1401,Z5049,Z1401,Z1401⟩,⟨Z2349,(R Z5980 u68 68),Z2349,Z2349⟩,⟨(R Z3229 u122 122),(R Z6728 u68 68),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3495,(R Z6878 u68 68),(R u1 Z36 1)⟩,⟨(R Z885 u26 26),Z4672,Z7419,(R Z885 u26 26)⟩,⟨(R u24 Z1617 24),(R Z5264 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2574 113),Z6158,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z271,Z3706,Z6983,Z271⟩,⟨Z1032,(R (R Z4804 u72 72) u102 102),Z7630,Z1032⟩,⟨Z1942,(R Z5417 u86 86),Z1942,Z1942⟩,⟨Z2778,Z6336,Z2778,Z2778⟩⟩,⟨⟨(R u90 Z504 90),(R Z3982 u72 72),Z7099,(R u90 Z504 90)⟩,⟨(R u90 Z1262 90),(R Z4945 u86 86),Z7763,(R u90 Z1262 90)⟩,⟨(R Z2187 u122 122),(R Z5802 u102 102),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u44 Z3087 44),(R Z6568 u122 122),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z703,(R Z4268 u86 86),Z7223,Z703⟩,⟨Z1427,(R (R Z5084 u86 86) u112 112),Z1427,Z1427⟩,⟨Z2365,(R Z6018 u68 68),Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R Z6751 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3551,Z6899,(R Z87 u68 68)⟩,⟨Z940,(R (R Z4735 u72 72) u86 86),Z7450,Z940⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5316 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6196,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,Z7006,(R u79 Z343 79)⟩,⟨(R u24 Z1080 24),(R (R Z4855 u72 72) u112 112),Z7658,(R u24 Z1080 24)⟩,⟨Z2096,(R Z5490 u112 112),Z2096,Z2096⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6436,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨Z562,(R Z4060 u86 86),Z7119,Z562⟩,⟨(R u90 Z1331 90),Z4979,Z7813,(R u90 Z1331 90)⟩,⟨(R Z2240 u108 108),Z5838,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3153 127),Z6622,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z720,(R Z4312 u86 86),Z7249,Z720⟩,⟨Z1454,(R Z5158 u102 102),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6054,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3297 127),(R Z6785 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3602,Z6921,(R Z164 u36 36)⟩,⟨(R u24 Z971 24),(R (R Z4759 u72 72) u102 102),Z7575,(R u24 Z971 24)⟩,⟨(R u100 Z1799 100),(R (R Z5359 u86 86) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u120 (R u100 Z2685 100) 120),Z6236,(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3810,(R Z7036 u122 122),(R u1 Z423 1)⟩,⟨Z1096,(R Z4892 u72 72),Z7695,Z1096⟩,⟨Z2133,Z5661,Z2133,Z2133⟩,⟨(R Z2961 u122 122),Z6478,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z618,Z4116,Z7143,Z618⟩,⟨Z1369,(R (R Z5025 u102 102) u112 112),Z1369,Z1369⟩,⟨Z2300,(R Z5871 u112 112),Z2300,Z2300⟩,⟨Z3198,Z6702,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z750 79),(R Z4456 u112 112),Z7280,(R u79 Z750 79)⟩,⟨Z1503,(R Z5189 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2524 49),Z6092,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,(R Z6820 u68 68),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R (R Z6847 u68 68) u122 122),(R u65 Z21 65)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4600 u102 102),Z7349,(R (R Z810 u72 72) u112 112)⟩,⟨(R u90 Z1545 90),Z5236,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2544 49),Z6127,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z244,Z3671,Z6969,Z244⟩,⟨Z998,(R (R Z4787 u72 72) u86 86),(R Z7604 u122 122),Z998⟩,⟨Z1917,(R Z5397 u86 86),Z1917,Z1917⟩,⟨(R u113 Z2743 113),(R Z6292 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3875,Z7071,(R Z484 u26 26)⟩,⟨(R u24 Z1193 24),Z4926,Z7735,(R u24 Z1193 24)⟩,⟨Z2153,Z5741,Z2153,Z2153⟩,⟨(R u127 Z3057 127),Z6534,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z683,Z4210,Z7189,Z683⟩,⟨Z1411,Z5056,Z1411,Z1411⟩,⟨Z2353,(R Z5987 u68 68),Z2353,Z2353⟩,⟨(R u63 Z3238 63),(R Z6735 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R (R Z6882 u68 68) u122 122),(R u1 Z40 1)⟩,⟨(R Z889 u26 26),Z4685,Z7424,(R Z889 u26 26)⟩,⟨(R Z1654 u88 88),(R Z5283 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2595 49),(R Z6166 u122 122),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3729,Z6989,(R (R Z295 u72 72) u102 102)⟩,⟨Z1048,(R Z4812 u72 72),Z7635,Z1048⟩,⟨(R Z1946 u40 40),Z5447,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6346 u122 122),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4002 u72 72),Z7105,(R u15 Z518 15)⟩,⟨(R u90 Z1268 90),(R Z4950 u86 86),(R Z7767 u122 122),(R u90 Z1268 90)⟩,⟨(R u44 Z2192 44),(R Z5809 u102 102),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z6580,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z707,(R (R Z4277 u86 86) u102 102),Z7235,Z707⟩,⟨(R u90 Z1432 90),(R Z5093 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2380,(R (R Z6026 u68 68) u122 122),Z2380,Z2380⟩,⟨(R u127 Z3263 127),(R Z6756 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,Z6905,(R u1 Z100 1)⟩,⟨Z951,(R Z4740 u72 72),Z7483,Z951⟩,⟨(R Z1735 u36 36),(R (R Z5323 u86 86) u112 112),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2656,Z6204,Z2656,Z2656⟩⟩,⟨⟨(R u24 Z359 24),Z3764,Z7012,(R u24 Z359 24)⟩,⟨Z1084,(R (R Z4870 u72 72) u102 102),Z7674,Z1084⟩,⟨Z2107,Z5502,Z2107,Z2107⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6442,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4076,Z7125,(R u44 Z581 44)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4995,Z7837,(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 Z2246 44),Z5845,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3164 127),Z6660,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4328,Z7255,(R u15 Z726 15)⟩,⟨Z1471,(R Z5163 u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6062,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R (R Z6792 u68 68) u122 122),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z194,Z3615,Z6933,Z194⟩,⟨(R u24 Z975 24),(R Z4767 u72 72),Z7582,(R u24 Z975 24)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5365 u86 86) u103 103),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u120 (R u100 Z2690 100) 120),Z6248,(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,Z7042,(R u65 Z434 65)⟩,⟨(R u24 Z1135 24),(R Z4903 u72 72),Z7703,(R u24 Z1135 24)⟩,⟨(R u44 Z2137 44),(R Z5679 u102 102),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2986,(R Z6490 u122 122),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z622 15),Z4140,Z7150,(R u15 Z622 15)⟩,⟨Z1377,(R Z5030 u103 103),Z1377,Z1377⟩,⟨Z2326,Z5942,Z2326,Z2326⟩,⟨Z3203,(R Z6710 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z755 79),Z4488,Z7290,(R u79 Z755 79)⟩,⟨Z1510,(R Z5196 u86 86),Z1510,Z1510⟩,⟨(R u113 Z2528 113),(R Z6100 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,(R Z6826 u68 68),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z6831 u68 68),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4524 u103 103),Z7305,(R u15 Z761 15)⟩,⟨(R Z1525 u26 26),(R Z5202 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2533 113),Z6110,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3635,Z6940,(R u1 Z211 1)⟩,⟨Z980,(R Z4773 u72 72),Z7588,Z980⟩,⟨Z1871,(R Z5371 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6262,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3843,Z7050,(R u65 Z447 65)⟩,⟨Z1174,(R Z4912 u102 102),Z7710,Z1174⟩,⟨Z2142,(R Z5704 u112 112),Z2142,Z2142⟩,⟨(R Z2991 u26 26),Z6498,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z647 79),Z4164,Z7167,(R u79 Z647 79)⟩,⟨Z1389,(R Z5038 u112 112),Z1389,Z1389⟩,⟨Z2338,(R Z5962 u68 68),Z2338,Z2338⟩,⟨Z3218,(R Z6719 u68 68),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3464,(R Z6860 u68 68),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4628 u103 103),Z7359,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5254 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6136,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z258,Z3684,Z6974,Z258⟩,⟨(R Z1018 u88 88),(R (R Z4793 u72 72) u86 86),Z7619,(R Z1018 u88 88)⟩,⟨Z1929,(R (R Z5404 u86 86) u112 112),Z1929,Z1929⟩,⟨Z2761,Z6310,Z2761,Z2761⟩⟩,⟨⟨(R u90 Z495 90),Z3882,Z7078,(R u90 Z495 90)⟩,⟨(R (R u24 Z1206 24) u56 56),Z4935,Z7744,(R (R u24 Z1206 24) u56 56)⟩,⟨Z2169,(R (R Z5789 u102 102) u103 103),Z2169,Z2169⟩,⟨Z3071,Z6546,Z3071,Z3071⟩⟩,⟨⟨Z692,Z4236,Z7200,Z692⟩,⟨(R Z1420 u26 26),(R Z5064 u102 102),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2358,(R Z5996 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R Z6742 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z6889,(R u1 Z45 1)⟩,⟨Z917,Z4704,Z7436,Z917⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5299 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6182,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z300,Z3737,Z6995,Z300⟩,⟨(R Z1071 u86 86),(R Z4838 u72 72),Z7644,(R Z1071 u86 86)⟩,⟨(R Z1998 u40 40),(R Z5460 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6412,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4034 u72 72) u112 112),Z7110,(R u79 Z544 79)⟩,⟨(R u90 Z1317 90),(R Z4957 u102 102),Z7791,(R u90 Z1317 90)⟩,⟨Z2229,(R Z5817 u103 103),Z2229,Z2229⟩,⟨(R (R Z3123 u108 108) u122 122),Z6594,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z713,(R Z4292 u86 86),Z7240,Z713⟩,⟨Z1437,Z5136,Z1437,Z1437⟩,⟨(R (R Z2396 u102 102) u112 112),Z6036,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),(R Z6768 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z6911,(R u65 Z129 65)⟩,⟨Z962,(R Z4749 u72 72),(R Z7488 u122 122),Z962⟩,⟨(R Z1763 u102 102),(R Z5345 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2672 u36 36) u56 56),Z6222,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z406,Z3774,Z7025,Z406⟩,⟨(R u24 Z1089 24),(R (R (R Z4879 u72 72) u103 103) u112 112),Z7685,(R u24 Z1089 24)⟩,⟨Z2115,Z5596,Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6454,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z603,Z4096,Z7133,Z603⟩,⟨Z1344,Z5005,(R Z7852 u122 122),Z1344⟩,⟨(R u44 Z2255 44),Z5855,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3182,(R Z6670 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z4354 u112 112),Z7263,(R u79 Z743 79)⟩,⟨Z1494,Z5177,Z1494,Z1494⟩,⟨(R u49 Z2512 49),Z6072,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3326,(R Z6812 u68 68),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R Z6837 u68 68),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R Z4540 u112 112),Z7328,(R u15 Z765 15)⟩,⟨Z1530,(R Z5207 u86 86),Z1530,Z1530⟩,⟨(R u113 Z2537 113),Z6118,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R Z6945 u122 122),(R u65 Z226 65)⟩,⟨Z984,(R Z4778 u72 72),Z7594,Z984⟩,⟨Z1879,(R (R Z5385 u86 86) u102 102),Z1879,Z1879⟩,⟨(R u49 Z2719 49),Z6278,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z455,Z3849,Z7057,Z455⟩,⟨(R Z1180 u88 88),Z4916,Z7727,(R Z1180 u88 88)⟩,⟨Z2146,(R (R Z5721 u102 102) u112 112),Z2146,Z2146⟩,⟨(R u63 Z3036 63),Z6512,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4182,(R Z7171 u122 122),(R u79 Z658 79)⟩,⟨Z1394,Z5045,Z1394,Z1394⟩,⟨Z2345,(R Z5970 u68 68),Z2345,Z2345⟩,⟨(R Z3226 u122 122),(R Z6723 u68 68),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z6871 u68 68),(R u65 Z32 65)⟩,⟨Z864,(R Z4660 u112 112),(R Z7394 u122 122),Z864⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5261,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6148,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z267,Z3701,Z6980,Z267⟩,⟨Z1023,(R (R Z4798 u72 72) u86 86),Z7627,Z1023⟩,⟨Z1933,(R Z5411 u86 86),Z1933,Z1933⟩,⟨(R Z2775 u56 56),Z6320,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z500,Z3930,Z7096,Z500⟩,⟨Z1248,(R Z4941 u86 86),Z7755,Z1248⟩,⟨(R Z2184 u108 108),(R (R Z5798 u102 102) u112 112),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3084,Z6562,Z3084,Z3084⟩⟩,⟨⟨Z696,(R Z4262 u86 86),Z7218,Z696⟩,⟨(R u90 Z1424 90),(R Z5077 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2362,(R Z6008 u68 68),Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R (R Z6747 u68 68) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3542,Z6895,(R u65 Z69 65)⟩,⟨Z934,Z4732,Z7442,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6190,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3756,(R Z7000 u122 122),(R u15 Z318 15)⟩,⟨(R u24 Z1077 24),(R (R Z4850 u72 72) u102 102),Z7650,(R u24 Z1077 24)⟩,⟨Z2083,(R Z5479 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6426,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4050,Z7116,(R u79 Z555 79)⟩,⟨(R u90 Z1325 90),(R Z4962 u112 112),Z7805,(R u90 Z1325 90)⟩,⟨(R Z2236 u108 108),(R Z5826 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3140 63),Z6608,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z717,(R Z4305 u86 86),Z7246,Z717⟩,⟨Z1445,(R Z5144 u112 112),Z1445,Z1445⟩,⟨(R (R Z2400 u102 102) u112 112),Z6044,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 (R u120 Z3292 120) 127),(R Z6781 u68 68),(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩⟩,⟨⟨⟨Z158,Z3595,(R Z6916 u122 122),Z158⟩,⟨Z967,(R Z4753 u72 72),Z7570,Z967⟩,⟨(R Z1787 u36 36),(R (R Z5354 u86 86) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 Z2680 120),(R Z6230 u122 122),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3797,(R Z7033 u122 122),(R u1 Z415 1)⟩,⟨Z1093,(R Z4888 u72 72),Z7691,Z1093⟩,⟨Z2128,(R Z5654 u102 102),Z2128,Z2128⟩,⟨(R u113 Z2955 113),Z6464,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4106 u112 112),Z7137,(R (R Z615 u68 68) u108 108)⟩,⟨Z1364,(R Z5022 u102 102),Z1364,Z1364⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5864 u112 112),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3195,Z6696,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4366,Z7269,(R u79 Z747 79)⟩,⟨Z1499,Z5185,Z1499,Z1499⟩,⟨(R u49 Z2520 49),Z6088,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3352,(R (R Z6817 u68 68) u122 122),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,(R Z6844 u68 68),(R u1 Z18 1)⟩,⟨(R u79 Z785 79),(R Z4596 u102 102),(R Z7342 u122 122),(R u79 Z785 79)⟩,⟨(R u90 Z1538 90),(R Z5218 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2541,Z6124,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z237 65),Z3651,Z6962,(R u65 Z237 65)⟩,⟨(R u24 Z988 24),(R Z4783 u72 72),Z7599,(R u24 Z988 24)⟩,⟨Z1894,(R (R Z5392 u86 86) u103 103),Z1894,Z1894⟩,⟨(R u113 Z2733 113),Z6286,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z481,Z3868,(R Z7067 u122 122),Z481⟩,⟨(R u24 Z1187 24),(R Z4921 u86 86),(R Z7731 u122 122),(R u24 Z1187 24)⟩,⟨(R u44 Z2150 44),(R Z5734 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3050 127),Z6526,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,Z4194,Z7178,Z671⟩,⟨Z1402,Z5050,Z1402,Z1402⟩,⟨Z2350,(R Z5982 u68 68),Z2350,Z2350⟩,⟨(R u63 Z3232 63),(R Z6729 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3496,(R Z6879 u68 68),(R u1 Z37 1)⟩,⟨(R Z886 u26 26),Z4676,Z7420,(R Z886 u26 26)⟩,⟨Z1629,Z5266,Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6160,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z272,Z3724,Z6984,Z272⟩,⟨Z1037,(R Z4806 u72 72),(R Z7631 u122 122),Z1037⟩,⟨Z1943,Z5432,Z1943,Z1943⟩,⟨(R Z2779 u56 56),Z6338,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z3986 u72 72) u86 86),Z7101,(R u90 Z505 90)⟩,⟨(R u90 Z1264 90),(R Z4946 u86 86),Z7764,(R u90 Z1264 90)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5803 u102 102) u112 112),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u44 Z3091 44),Z6570,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z704,(R Z4270 u86 86),Z7224,Z704⟩,⟨Z1428,(R Z5086 u86 86),Z1428,Z1428⟩,⟨Z2366,(R Z6020 u68 68),Z2366,Z2366⟩,⟨(R u127 Z3259 127),(R Z6752 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3553,(R Z6900 u122 122),Z88⟩,⟨Z948,(R Z4736 u72 72),Z7451,Z948⟩,⟨Z1712,(R (R Z5318 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6198,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3761,Z7007,(R (R Z349 u72 72) u103 103)⟩,⟨Z1081,(R Z4857 u72 72),Z7663,Z1081⟩,⟨Z2099,Z5494,Z2099,Z2099⟩,⟨(R u120 Z2896 120),Z6437,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z565,Z4062,Z7120,Z565⟩,⟨(R u90 Z1335 90),Z4980,Z7815,(R u90 Z1335 90)⟩,⟨Z2241,(R Z5839 u112 112),Z2241,Z2241⟩,⟨(R u127 Z3154 127),Z6624,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z721,Z4318,Z7251,Z721⟩,⟨Z1464,(R Z5159 u102 102),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6789 u68 68),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3603,Z6928,(R Z165 u36 36)⟩,⟨Z972,(R Z4761 u72 72),(R Z7577 u122 122),Z972⟩,⟨(R u100 Z1800 100),(R Z5361 u86 86),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u120 Z2686 120),Z6242,(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3811,Z7038,(R u1 Z424 1)⟩,⟨Z1101,(R Z4897 u72 72),(R Z7696 u122 122),Z1101⟩,⟨Z2134,Z5662,Z2134,Z2134⟩,⟨Z2966,Z6480,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z619 15),Z4120,(R Z7144 u122 122),(R u15 Z619 15)⟩,⟨Z1371,(R Z5027 u102 102),Z1371,Z1371⟩,⟨Z2317,(R Z5874 u68 68),Z2317,Z2317⟩,⟨Z3200,Z6704,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R Z7282 u122 122),(R u79 Z751 79)⟩,⟨Z1504,Z5192,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6094,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3359,(R Z6821 u68 68),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z6853 u68 68),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4604 u102 102),Z7350,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1550 u86 86),Z5240,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2545 49),Z6128,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z247,Z3672,(R Z6970 u122 122),Z247⟩,⟨Z1000,(R (R Z4788 u72 72) u86 86),Z7606,Z1000⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z5398 u86 86),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u113 Z2744 113),Z6298,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3878,Z7072,(R Z485 u26 26)⟩,⟨(R u24 Z1194 24),(R Z4928 u102 102),Z7738,(R u24 Z1194 24)⟩,⟨Z2154,Z5745,Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6536,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,Z4211,Z7190,Z688⟩,⟨Z1412,(R Z5057 u86 86),Z1412,Z1412⟩,⟨Z2354,(R Z5988 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z6736 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R (R Z6883 u68 68) u122 122),(R u1 Z41 1)⟩,⟨(R u90 Z904 90),Z4686,Z7430,(R u90 Z904 90)⟩,⟨Z1655,(R Z5284 u102 102),Z1655,Z1655⟩,⟨(R u49 Z2596 49),(R Z6168 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3730,Z6990,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1063,(R Z4827 u72 72),Z7640,Z1063⟩,⟨(R Z1948 u40 40),(R Z5450 u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2806,(R Z6348 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z525 15),(R Z4006 u72 72),(R Z7106 u122 122),(R u15 Z525 15)⟩,⟨Z1274,(R Z4951 u86 86),(R Z7768 u122 122),Z1274⟩,⟨(R u44 Z2193 44),(R Z5810 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3119 u122 122),Z6586,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z708,(R (R Z4279 u86 86) u102 102),Z7236,Z708⟩,⟨(R u90 Z1433 90),(R Z5098 u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2381,(R (R Z6028 u68 68) u122 122),Z2381,Z2381⟩,⟨Z3264,(R Z6760 u68 68),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3572,Z6906,(R u1 Z104 1)⟩,⟨Z952,(R (R Z4742 u72 72) u102 102),Z7484,Z952⟩,⟨(R Z1736 u36 36),(R Z5325 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6210,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩⟩,⟨⟨Z364,Z3765,Z7013,Z364⟩,⟨Z1085,(R (R (R Z4872 u72 72) u102 102) u112 112),(R Z7677 u122 122),Z1085⟩,⟨Z2108,(R Z5504 u112 112),Z2108,Z2108⟩,⟨(R u120 (R Z2907 u88 88) 120),(R Z6446 u122 122),(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨(R u44 Z583 44),Z4080,Z7126,(R u44 Z583 44)⟩,⟨(R (R u90 Z1339 90) u122 122),Z4996,(R Z7839 u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u44 Z2248 44),Z5846,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3165 127),Z6662,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4334 u102 102),(R Z7256 u122 122),(R u15 Z731 15)⟩,⟨Z1478,(R Z5164 u102 102),Z1478,Z1478⟩,⟨(R Z2478 u40 40),Z6064,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R Z6807 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3618,Z6934,(R u1 Z199 1)⟩,⟨(R u24 Z976 24),(R (R Z4768 u72 72) u86 86),Z7584,(R u24 Z976 24)⟩,⟨(R u100 Z1847 100),(R Z5366 u86 86),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u120 Z2691 120),Z6250,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7043,(R u65 Z437 65)⟩,⟨(R u24 Z1136 24),(R Z4905 u86 86),(R Z7704 u122 122),(R u24 Z1136 24)⟩,⟨(R u44 Z2138 44),Z5692,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z2987 u26 26),(R Z6492 u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R Z7151 u122 122),(R u15 Z630 15)⟩,⟨Z1382,(R (R Z5032 u103 103) u112 112),Z1382,Z1382⟩,⟨Z2327,(R Z5954 u68 68),Z2327,Z2327⟩,⟨Z3211,(R Z6713 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R Z7291 u122 122),(R u79 Z757 79)⟩,⟨Z1514,(R Z5197 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2529 113),Z6102,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z6827 u68 68),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R Z6833 u68 68),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4528,(R Z7306 u122 122),(R u15 Z762 15)⟩,⟨(R Z1526 u26 26),(R Z5203 u86 86),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2534 113),Z6111,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3637,Z6942,(R u1 Z213 1)⟩,⟨(R u24 Z981 24),(R (R Z4775 u72 72) u102 102),Z7589,(R u24 Z981 24)⟩,⟨Z1873,(R Z5372 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2707 49),Z6264,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,Z7051,(R u65 Z449 65)⟩,⟨(R Z1176 u88 88),(R Z4913 u103 103),Z7720,(R Z1176 u88 88)⟩,⟨Z2143,Z5707,Z2143,Z2143⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),Z4168,Z7168,(R u79 Z648 79)⟩,⟨Z1390,Z5040,Z1390,Z1390⟩,⟨Z2342,(R Z5964 u68 68),Z2342,Z2342⟩,⟨Z3223,(R Z6720 u68 68),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,(R Z6861 u68 68),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4636 u103 103) u112 112),Z7360,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5257,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6138,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z261,Z3688,Z6976,Z261⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z4794 u72 72) u86 86),Z7620,(R (R Z1019 u68 68) u88 88)⟩,⟨Z1930,(R Z5406 u86 86),Z1930,Z1930⟩,⟨Z2772,Z6312,Z2772,Z2772⟩⟩,⟨⟨(R u90 Z497 90),Z3885,Z7079,(R u90 Z497 90)⟩,⟨(R (R u24 Z1207 24) u56 56),(R Z4937 u86 86),Z7745,(R (R u24 Z1207 24) u56 56)⟩,⟨Z2171,(R (R Z5790 u102 102) u103 103),Z2171,Z2171⟩,⟨(R u44 Z3074 44),Z6548,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨Z693,(R Z4240 u112 112),(R Z7201 u122 122),Z693⟩,⟨(R u90 Z1421 90),(R Z5069 u112 112),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2359,(R Z5998 u68 68),Z2359,Z2359⟩,⟨(R u127 Z3252 127),(R Z6744 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3522,Z6890,(R u65 Z66 65)⟩,⟨Z922,(R Z4714 u112 112),Z7438,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5301,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2621 113),Z6184,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3738,Z6997,(R u15 Z308 15)⟩,⟨(R Z1072 u86 86),(R (R Z4840 u72 72) u102 102),Z7646,(R Z1072 u86 86)⟩,⟨(R Z1999 u40 40),Z5462,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6414,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4036 u72 72) u112 112),Z7112,(R u79 Z545 79)⟩,⟨(R u90 Z1319 90),Z4959,Z7794,(R u90 Z1319 90)⟩,⟨Z2230,(R Z5821 u103 103),Z2230,Z2230⟩,⟨Z3124,(R Z6598 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z714,(R Z4296 u86 86),Z7242,Z714⟩,⟨Z1438,Z5137,Z1438,Z1438⟩,⟨(R Z2397 u112 112),Z6038,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3271 63),(R Z6775 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3587,Z6913,(R u65 Z130 65)⟩,⟨Z964,(R Z4750 u72 72),Z7567,Z964⟩,⟨Z1765,(R (R Z5348 u86 86) u112 112),Z1765,Z1765⟩,⟨(R (R Z2673 u36 36) u56 56),Z6224,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,(R Z7026 u122 122),(R u1 Z408 1)⟩,⟨(R u24 Z1090 24),(R Z4884 u72 72),(R Z7687 u122 122),(R u24 Z1090 24)⟩,⟨Z2116,Z5601,Z2116,Z2116⟩,⟨(R u49 Z2932 49),Z6456,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z612 u68 68),Z4098,Z7134,(R Z612 u68 68)⟩,⟨Z1345,(R Z5008 u112 112),Z1345,Z1345⟩,⟨(R u44 Z2258 44),Z5856,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3184,(R Z6672 u122 122),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z744 79),(R Z4356 u112 112),(R Z7264 u122 122),(R u79 Z744 79)⟩,⟨Z1495,Z5178,Z1495,Z1495⟩,⟨(R u49 Z2514 49),Z6078,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R Z6814 u68 68),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3420,(R (R Z6838 u68 68) u122 122),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4548,(R Z7331 u122 122),(R u15 Z766 15)⟩,⟨(R u90 Z1532 90),Z5210,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2538 113),Z6119,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z6959,(R u65 Z227 65)⟩,⟨Z985,(R Z4779 u72 72),Z7595,Z985⟩,⟨Z1880,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1880,Z1880⟩,⟨(R u113 Z2727 113),Z6280,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z459,Z3854,Z7064,Z459⟩,⟨(R u24 Z1183 24),(R Z4917 u112 112),Z7728,(R u24 Z1183 24)⟩,⟨(R u44 Z2147 44),(R Z5723 u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3037 63),Z6520,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4184,(R Z7172 u122 122),(R u79 Z659 79)⟩,⟨Z1399,Z5046,Z1399,Z1399⟩,⟨Z2347,(R Z5972 u68 68),Z2347,Z2347⟩,⟨Z3227,(R Z6725 u68 68),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,(R Z6872 u68 68),(R u65 Z34 65)⟩,⟨Z876,Z4665,Z7412,Z876⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5262,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),Z6154,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z268,Z3703,(R Z6981 u122 122),Z268⟩,⟨Z1025,(R Z4801 u72 72),Z7628,Z1025⟩,⟨Z1934,(R (R Z5413 u86 86) u112 112),Z1934,Z1934⟩,⟨(R Z2776 u56 56),Z6326,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u90 Z501 90),(R Z3976 u72 72),Z7097,(R u90 Z501 90)⟩,⟨(R Z1259 u26 26),(R (R Z4943 u86 86) u102 102),Z7757,(R Z1259 u26 26)⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z5800 u102 102),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u44 Z3085 44),Z6564,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z697,(R Z4264 u86 86),Z7219,Z697⟩,⟨Z1425,(R Z5081 u86 86),Z1425,Z1425⟩,⟨Z2363,(R Z6014 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3256 127),(R Z6748 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3546,Z6897,(R u65 Z70 65)⟩,⟨Z938,(R Z4733 u72 72),(R Z7443 u122 122),Z938⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6192,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3758,Z7001,(R u15 Z320 15)⟩,⟨(R u24 Z1078 24),(R Z4852 u72 72),(R Z7651 u122 122),(R u24 Z1078 24)⟩,⟨Z2084,(R (R Z5484 u103 103) u112 112),Z2084,Z2084⟩,⟨(R u120 Z2886 120),Z6428,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z556 79),Z4052,(R Z7117 u122 122),(R u79 Z556 79)⟩,⟨(R u90 Z1326 90),Z4964,Z7806,(R u90 Z1326 90)⟩,⟨(R Z2237 u108 108),(R (R Z5833 u103 103) u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3151 127),Z6616,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z718,(R Z4306 u86 86),(R Z7247 u122 122),Z718⟩,⟨Z1447,Z5146,Z1447,Z1447⟩,⟨Z2401,Z6050,Z2401,Z2401⟩,⟨(R u127 Z3294 127),(R Z6782 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z162,Z3596,Z6917,Z162⟩,⟨Z969,(R Z4756 u72 72),Z7572,Z969⟩,⟨(R Z1788 u36 36),(R (R Z5355 u86 86) u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6232 u122 122),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u1 Z420 1),Z3799,Z7034,(R u1 Z420 1)⟩,⟨Z1094,(R Z4889 u72 72),Z7693,Z1094⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨(R u113 Z2956 113),Z6470,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4108 u112 112),Z7139,(R (R Z616 u68 68) u108 108)⟩,⟨Z1366,(R Z5023 u102 102),Z1366,Z1366⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5865 u112 112),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3196,(R Z6698 u122 122),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z748 79),Z4428,Z7270,(R u79 Z748 79)⟩,⟨Z1500,Z5186,Z1500,Z1500⟩,⟨(R u49 Z2521 49),Z6089,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3353,(R Z6818 u68 68),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,(R Z6845 u68 68),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R Z4597 u102 102),Z7343,(R u79 Z787 79)⟩,⟨(R u90 Z1539 90),Z5220,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2542 49),Z6125,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,Z6965,(R u65 Z238 65)⟩,⟨(R u24 Z989 24),(R (R Z4784 u72 72) u86 86),Z7601,(R u24 Z989 24)⟩,⟨Z1896,(R (R (R Z5393 u86 86) u103 103) u112 112),Z1896,Z1896⟩,⟨(R u113 Z2738 113),Z6288,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3873,Z7069,(R Z482 u26 26)⟩,⟨(R u24 Z1188 24),Z4922,(R Z7732 u122 122),(R u24 Z1188 24)⟩,⟨(R u44 Z2151 44),Z5736,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3051 127),(R Z6530 u122 122),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z679,Z4208,Z7184,Z679⟩,⟨Z1403,(R Z5052 u112 112),Z1403,Z1403⟩,⟨Z2351,(R Z5984 u68 68),Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R Z6730 u68 68) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3498,(R (R Z6880 u68 68) u122 122),(R u1 Z38 1)⟩,⟨Z887,(R Z4678 u112 112),Z7421,Z887⟩,⟨Z1645,Z5267,Z1645,Z1645⟩,⟨(R Z2593 u122 122),Z6162,(R Z2593 u122 122),(R Z2593 u122 122)⟩⟩,⟨⟨Z273,Z3725,Z6986,Z273⟩,⟨Z1045,(R (R Z4809 u72 72) u112 112),(R Z7632 u122 122),Z1045⟩,⟨Z1944,Z5436,Z1944,Z1944⟩,⟨(R u120 Z2781 120),Z6340,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z507,(R (R Z3988 u72 72) u86 86),Z7103,Z507⟩,⟨(R u90 Z1265 90),(R Z4947 u86 86),(R Z7765 u122 122),(R u90 Z1265 90)⟩,⟨Z2189,(R Z5805 u102 102),Z2189,Z2189⟩,⟨Z3106,Z6572,Z3106,Z3106⟩⟩,⟨⟨Z705,(R Z4271 u86 86),(R Z7226 u122 122),Z705⟩,⟨Z1429,(R Z5087 u86 86),Z1429,Z1429⟩,⟨Z2367,(R Z6022 u68 68),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z6753 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,Z6901,(R u1 Z91 1)⟩,⟨Z949,(R Z4738 u72 72),(R Z7460 u122 122),Z949⟩,⟨Z1729,(R Z5320 u86 86),Z1729,Z1729⟩,⟨Z2645,Z6200,Z2645,Z2645⟩⟩,⟨⟨Z354,Z3762,(R Z7008 u122 122),Z354⟩,⟨Z1082,(R Z4858 u72 72),Z7664,Z1082⟩,⟨Z2104,(R Z5495 u112 112),Z2104,Z2104⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6438,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨Z579,Z4064,Z7122,Z579⟩,⟨(R (R u90 Z1336 90) u122 122),Z4989,(R Z7816 u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u44 Z2243 44),Z5841,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3162 127),(R Z6628 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z722,Z4322,Z7253,Z722⟩,⟨Z1465,(R Z5160 u102 102),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6058,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z6790 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3613,Z6929,(R Z166 u36 36)⟩,⟨Z973,(R (R Z4764 u72 72) u112 112),Z7578,Z973⟩,⟨(R u100 Z1801 100),(R Z5362 u86 86),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2687 100),Z6244,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,Z7040,(R u1 Z426 1)⟩,⟨Z1129,(R (R Z4899 u72 72) u112 112),Z7697,Z1129⟩,⟨Z2135,(R Z5673 u102 102),Z2135,Z2135⟩,⟨Z2971,Z6482,Z2971,Z2971⟩⟩,⟨⟨(R u15 Z620 15),(R Z4126 u86 86),Z7148,(R u15 Z620 15)⟩,⟨Z1375,(R Z5028 u102 102),Z1375,Z1375⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨Z3201,(R Z6706 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z752 79),Z4470,Z7287,(R u79 Z752 79)⟩,⟨Z1508,(R Z5193 u86 86),Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6096,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,(R Z6823 u68 68),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z6854 u68 68),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4608 u102 102) u112 112),Z7351,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6130,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z249,Z3675,Z6971,Z249⟩,⟨Z1005,(R (R (R Z4790 u72 72) u86 86) u102 102),Z7608,Z1005⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z5399 u86 86) u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u113 Z2745 113),Z6302,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3879,Z7073,(R u90 Z488 90)⟩,⟨(R u24 Z1196 24),Z4930,Z7739,(R u24 Z1196 24)⟩,⟨Z2155,(R Z5748 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3062 127),Z6538,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4220 u102 102),Z7191,Z689⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨Z2355,(R Z5990 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z6737 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z6884,(R u1 Z42 1)⟩,⟨(R u90 Z905 90),Z4688,Z7432,(R u90 Z905 90)⟩,⟨(R Z1656 u88 88),Z5292,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2597 49),Z6170,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3732,(R Z6991 u122 122),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1064,(R (R Z4829 u72 72) u102 102),Z7641,Z1064⟩,⟨(R Z1950 u40 40),(R Z5455 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2820 63),Z6402,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4008 u72 72),Z7107,(R u15 Z531 15)⟩,⟨Z1287,Z4953,Z7773,Z1287⟩,⟨(R u44 Z2197 44),(R (R Z5812 u102 102) u112 112),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6588,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z710,(R (R Z4280 u86 86) u102 102),(R Z7237 u122 122),Z710⟩,⟨(R u90 Z1434 90),Z5127,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2384,Z6030,Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R Z6761 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,Z6907,(R u65 Z126 65)⟩,⟨Z953,(R Z4744 u72 72),(R Z7485 u122 122),Z953⟩,⟨Z1737,(R Z5326 u86 86),Z1737,Z1737⟩,⟨(R Z2669 u56 56),Z6212,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u24 Z365 24),Z3767,Z7014,(R u24 Z365 24)⟩,⟨Z1086,(R (R Z4874 u72 72) u102 102),Z7682,Z1086⟩,⟨Z2110,(R Z5505 u112 112),Z2110,Z2110⟩,⟨Z2912,(R Z6448 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u44 Z585 44),(R Z4086 u102 102),(R Z7127 u122 122),(R u44 Z585 44)⟩,⟨(R (R u90 Z1340 90) u122 122),Z5000,Z7849,(R (R u90 Z1340 90) u122 122)⟩,⟨(R u44 Z2249 44),(R Z5848 u112 112),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3166 127),Z6664,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4342,Z7257,(R u15 Z732 15)⟩,⟨Z1481,(R Z5166 u103 103),Z1481,Z1481⟩,⟨(R u49 Z2509 49),Z6066,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z6808 u68 68),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3620,Z6935,(R u1 Z200 1)⟩,⟨(R u24 Z977 24),(R Z4769 u72 72),Z7585,(R u24 Z977 24)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5367 u86 86),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u120 (R u100 Z2692 100) 120),Z6254,(R u120 (R u100 Z2692 100) 120),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,Z7045,(R u65 Z440 65)⟩,⟨Z1155,Z4906,Z7706,Z1155⟩,⟨(R u44 Z2139 44),(R Z5694 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z2988 u26 26),Z6494,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u15 Z634 15),Z4146,Z7160,(R u15 Z634 15)⟩,⟨Z1383,(R Z5034 u103 103),Z1383,Z1383⟩,⟨Z2328,(R Z5956 u68 68),Z2328,Z2328⟩,⟨Z3212,(R Z6714 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z758,(R Z4500 u112 112),(R Z7292 u122 122),Z758⟩,⟨Z1515,(R (R Z5199 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2530 113),Z6104,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R (R Z6828 u68 68) u122 122),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R Z6835 u68 68),(R u1 Z6 1)⟩,⟨(R u15 Z763 15),Z4532,Z7321,(R u15 Z763 15)⟩,⟨(R u90 Z1527 90),(R (R Z5204 u86 86) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2535 113),Z6112,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,Z6943,(R u65 Z221 65)⟩,⟨(R u24 Z982 24),(R (R Z4776 u72 72) u103 103),Z7591,(R u24 Z982 24)⟩,⟨Z1874,(R (R Z5383 u86 86) u102 102),Z1874,Z1874⟩,⟨(R u49 Z2712 49),Z6270,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7052 u122 122),(R u65 Z450 65)⟩,⟨(R Z1177 u88 88),Z4914,Z7721,(R Z1177 u88 88)⟩,⟨Z2144,(R Z5718 u102 102),Z2144,Z2144⟩,⟨(R u63 Z3024 63),Z6504,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4174 u112 112),(R Z7169 u122 122),(R u79 Z656 79)⟩,⟨Z1392,Z5042,Z1392,Z1392⟩,⟨Z2343,(R Z5966 u68 68),Z2343,Z2343⟩,⟨(R Z3224 u122 122),(R Z6721 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,(R (R Z6862 u68 68) u122 122),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4644 u103 103),(R Z7361 u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5259 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),Z6140,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z262,Z3697,Z6978,Z262⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R (R Z4795 u72 72) u86 86) u112 112),Z7621,(R (R Z1021 u68 68) u88 88)⟩,⟨Z1931,(R (R Z5408 u86 86) u112 112),Z1931,Z1931⟩,⟨Z2773,Z6314,Z2773,Z2773⟩⟩,⟨⟨Z498,Z3886,Z7080,Z498⟩,⟨Z1235,(R Z4939 u86 86),Z7746,Z1235⟩,⟨Z2180,(R Z5796 u102 102),Z2180,Z2180⟩,⟨Z3082,Z6556,Z3082,Z3082⟩⟩,⟨⟨Z694,Z4252,Z7215,Z694⟩,⟨(R u90 Z1422 90),Z5072,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2360,(R Z6000 u68 68),Z2360,Z2360⟩,⟨(R u127 Z3253 127),(R Z6745 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3524,Z6891,(R u65 Z67 65)⟩,⟨Z925,(R Z4716 u112 112),Z7440,Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5308 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2622 113),Z6186,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3739,Z6998,(R u15 Z309 15)⟩,⟨(R Z1074 u86 86),(R (R Z4845 u72 72) u112 112),Z7648,(R Z1074 u86 86)⟩,⟨(R Z2001 u40 40),Z5463,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6416,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4044 u72 72),Z7114,(R u79 Z550 79)⟩,⟨(R u90 Z1320 90),Z4960,(R Z7795 u122 122),(R u90 Z1320 90)⟩,⟨Z2231,(R Z5823 u103 103),Z2231,Z2231⟩,⟨(R u63 Z3127 63),(R Z6600 u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,(R (R Z4298 u86 86) u112 112),Z7244,Z715⟩,⟨Z1439,(R Z5139 u102 102),Z1439,Z1439⟩,⟨(R (R Z2398 u102 102) u112 112),Z6040,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R Z6776 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3589,Z6914,(R Z139 u68 68)⟩,⟨Z965,(R Z4751 u72 72),Z7568,Z965⟩,⟨Z1783,(R Z5350 u86 86),Z1783,Z1783⟩,⟨(R u120 Z2678 120),Z6226,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,Z7031,(R u1 Z411 1)⟩,⟨(R u24 Z1091 24),(R (R Z4885 u72 72) u112 112),Z7688,(R u24 Z1091 24)⟩,⟨Z2121,Z5606,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6458,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4100,Z7135,(R (R Z613 u68 68) u108 108)⟩,⟨Z1355,Z5010,Z1355,Z1355⟩,⟨(R u44 Z2261 44),(R Z5858 u112 112),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3190,Z6690,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z745 79),Z4362,Z7266,(R u79 Z745 79)⟩,⟨Z1496,(R Z5179 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2515 49),Z6080,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R Z6815 u68 68),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R Z6840 u68 68),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),Z4550,Z7332,(R u15 Z767 15)⟩,⟨(R u90 Z1533 90),Z5211,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2539 113),Z6120,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3647,Z6960,(R u65 Z232 65)⟩,⟨Z986,(R (R Z4780 u72 72) u112 112),(R Z7596 u122 122),Z986⟩,⟨Z1885,(R (R Z5388 u86 86) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2731 113),Z6282,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z472,Z3861,Z7065,Z472⟩,⟨(R u24 Z1184 24),Z4919,(R Z7729 u122 122),(R u24 Z1184 24)⟩,⟨(R u44 Z2148 44),(R Z5724 u102 102),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3045 127),Z6522,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4190 u86 86),Z7176,(R u79 Z660 79)⟩,⟨Z1400,(R Z5047 u112 112),Z1400,Z1400⟩,⟨Z2348,(R Z5978 u68 68),Z2348,Z2348⟩,⟨(R Z3228 u122 122),(R Z6727 u68 68),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z3493,(R (R Z6873 u68 68) u122 122),Z35⟩,⟨Z877,Z4668,Z7413,Z877⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨(R u113 Z2573 113),Z6156,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z270,Z3704,Z6982,Z270⟩,⟨Z1031,(R Z4802 u72 72),(R Z7629 u122 122),Z1031⟩,⟨Z1941,(R (R Z5414 u86 86) u112 112),Z1941,Z1941⟩,⟨(R Z2777 u56 56),Z6328,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3978 u72 72),Z7098,(R u90 Z502 90)⟩,⟨(R Z1260 u26 26),(R (R Z4944 u86 86) u103 103),(R Z7758 u122 122),(R Z1260 u26 26)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5801 u102 102),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3086,(R Z6566 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z702,(R Z4266 u86 86),Z7221,Z702⟩,⟨Z1426,(R Z5082 u86 86),Z1426,Z1426⟩,⟨Z2364,(R Z6016 u68 68),Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z6749 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3547,Z6898,(R u65 Z71 65)⟩,⟨Z939,(R Z4734 u72 72),Z7445,Z939⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5315 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6194,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3759,Z7005,(R u79 Z340 79)⟩,⟨(R u24 Z1079 24),(R Z4853 u72 72),Z7657,(R u24 Z1079 24)⟩,⟨Z2089,(R Z5486 u103 103),Z2089,Z2089⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6434,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4058 u86 86),Z7118,(R u79 Z557 79)⟩,⟨(R u90 Z1328 90),Z4965,Z7812,(R u90 Z1328 90)⟩,⟨(R Z2238 u108 108),(R Z5837 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3152 127),Z6620,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z719,(R Z4307 u86 86),Z7248,Z719⟩,⟨Z1452,Z5147,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6052,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z6783 u68 68),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3598,Z6920,(R Z163 u36 36)⟩,⟨Z970,(R Z4757 u72 72),Z7574,Z970⟩,⟨(R Z1789 u36 36),(R Z5356 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2683 100),Z6234,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u1 Z421 1),Z3800,(R Z7035 u122 122),(R u1 Z421 1)⟩,⟨Z1095,(R (R Z4890 u72 72) u112 112),Z7694,Z1095⟩,⟨Z2131,(R Z5659 u112 112),Z2131,Z2131⟩,⟨(R u113 Z2958 113),Z6472,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4114,Z7142,(R (R Z617 u68 68) u108 108)⟩,⟨Z1367,(R Z5024 u102 102),Z1367,Z1367⟩,⟨Z2295,Z5868,Z2295,Z2295⟩,⟨Z3197,(R Z6700 u122 122),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z749 79),Z4448,Z7279,(R u79 Z749 79)⟩,⟨Z1502,(R Z5188 u112 112),Z1502,Z1502⟩,⟨(R u49 Z2522 49),Z6090,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3355,(R Z6819 u68 68),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,(R Z6846 u68 68),(R u65 Z20 65)⟩,⟨(R u79 Z790 79),(R Z4599 u102 102),Z7344,(R u79 Z790 79)⟩,⟨Z1542,Z5221,Z1542,Z1542⟩,⟨(R u49 Z2543 49),Z6126,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,Z6968,(R u65 Z239 65)⟩,⟨Z990,(R (R Z4786 u72 72) u86 86),Z7602,Z990⟩,⟨Z1897,(R (R Z5396 u86 86) u103 103),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6290 u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3874,Z7070,(R Z483 u26 26)⟩,⟨(R u24 Z1190 24),Z4924,Z7733,(R u24 Z1190 24)⟩,⟨(R u44 Z2152 44),Z5737,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3056 127),(R Z6532 u122 122),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,Z4209,Z7185,Z682⟩,⟨Z1404,(R Z5053 u112 112),Z1404,Z1404⟩,⟨Z2352,(R Z5986 u68 68),Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R Z6731 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R Z6881 u68 68),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R Z4680 u112 112),Z7423,(R Z888 u26 26)⟩,⟨(R Z1653 u88 88),(R (R Z5281 u102 102) u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z6164,Z2594,Z2594⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3726,Z6988,(R (R Z294 u72 72) u86 86)⟩,⟨Z1046,(R Z4811 u72 72),Z7633,Z1046⟩,⟨(R Z1945 u40 40),(R Z5439 u112 112),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2790 120),Z6342,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z512,(R Z3990 u72 72),Z7104,Z512⟩,⟨(R u90 Z1267 90),(R (R Z4948 u86 86) u112 112),Z7766,(R u90 Z1267 90)⟩,⟨(R u44 Z2191 44),(R (R Z5807 u102 102) u112 112),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3115,Z6578,Z3115,Z3115⟩⟩,⟨⟨Z706,(R Z4272 u86 86),Z7227,Z706⟩,⟨(R u90 Z1431 90),Z5091,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2368,(R Z6024 u68 68),Z2368,Z2368⟩,⟨(R u127 Z3261 127),(R Z6754 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,Z6902,(R u1 Z92 1)⟩,⟨Z950,(R Z4739 u72 72),Z7466,Z950⟩,⟨(R Z1734 u36 36),(R Z5322 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2647,Z6202,Z2647,Z2647⟩⟩,⟨⟨(R u24 Z356 24),Z3763,Z7010,(R u24 Z356 24)⟩,⟨Z1083,(R (R Z4869 u72 72) u102 102),Z7665,Z1083⟩,⟨Z2105,Z5501,Z2105,Z2105⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6440,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4072,Z7124,(R u44 Z580 44)⟩,⟨(R (R u90 Z1337 90) u122 122),Z4991,(R Z7817 u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u44 Z2245 44),(R Z5843 u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3163 127),Z6658,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z723,Z4326,Z7254,Z723⟩,⟨Z1470,(R (R Z5161 u102 102) u112 112),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6060,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z6791 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3614,Z6930,(R Z167 u36 36)⟩,⟨Z974,(R Z4766 u72 72),Z7579,Z974⟩,⟨(R Z1817 u103 103),(R (R Z5364 u86 86) u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2688,Z6246,Z2688,Z2688⟩⟩,⟨⟨Z429,Z3814,Z7041,Z429⟩,⟨(R u24 Z1130 24),(R (R Z4900 u72 72) u112 112),Z7702,(R u24 Z1130 24)⟩,⟨Z2136,(R Z5678 u102 102),Z2136,Z2136⟩,⟨Z2977,Z6486,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z621 15),Z4130,Z7149,(R u15 Z621 15)⟩,⟨Z1376,(R Z5029 u103 103),Z1376,Z1376⟩,⟨Z2319,Z5891,Z2319,Z2319⟩,⟨Z3202,(R Z6708 u122 122),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z753 79),Z4472,Z7288,(R u79 Z753 79)⟩,⟨Z1509,(R Z5195 u86 86),Z1509,Z1509⟩,⟨(R u113 Z2527 113),(R Z6098 u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z6825 u68 68),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,(R (R Z6855 u68 68) u122 122),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4616 u102 102),(R Z7352 u122 122),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5247,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6132,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z251,Z3680,Z6972,Z251⟩,⟨Z1011,(R (R (R Z4791 u72 72) u86 86) u103 103),Z7609,Z1011⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z5401 u86 86),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2750,Z6306,Z2750,Z2750⟩⟩,⟨⟨Z489,Z3880,Z7074,Z489⟩,⟨(R u24 Z1199 24),Z4931,(R Z7740 u122 122),(R u24 Z1199 24)⟩,⟨Z2156,(R Z5749 u112 112),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z6540,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,Z4228,Z7192,Z690⟩,⟨Z1414,Z5061,Z1414,Z1414⟩,⟨Z2356,(R Z5992 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z6738 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3517,Z6886,(R u1 Z43 1)⟩,⟨(R u90 Z910 90),Z4692,Z7434,(R u90 Z910 90)⟩,⟨(R Z1657 u88 88),(R Z5294 u112 112),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2598 49),Z6172,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3733,Z6992,(R (R Z298 u86 86) u102 102)⟩,⟨Z1065,(R (R Z4834 u72 72) u112 112),(R Z7642 u122 122),Z1065⟩,⟨Z1989,Z5457,Z1989,Z1989⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4024 u72 72),Z7108,(R u79 Z539 79)⟩,⟨(R u90 Z1315 90),Z4954,Z7774,(R u90 Z1315 90)⟩,⟨(R u44 Z2198 44),(R (R Z5813 u102 102) u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3121 u108 108) u122 122),Z6590,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z711,(R (R Z4284 u86 86) u103 103),Z7238,Z711⟩,⟨(R u90 Z1435 90),Z5131,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2393,Z6032,Z2393,Z2393⟩,⟨(R u63 Z3267 63),(R Z6762 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,Z6908,(R u65 Z127 65)⟩,⟨Z960,(R Z4745 u72 72),Z7486,Z960⟩,⟨(R u100 Z1752 100),(R Z5341 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2670 u36 36) u56 56),Z6218,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩⟩,⟨⟨(R u24 Z370 24),Z3771,(R Z7015 u122 122),(R u24 Z370 24)⟩,⟨(R u24 Z1087 24),(R (R Z4875 u72 72) u102 102),Z7683,(R u24 Z1087 24)⟩,⟨Z2112,Z5508,Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z6450,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z586,(R Z4088 u102 102),Z7129,Z586⟩,⟨Z1341,Z5001,(R Z7850 u122 122),Z1341⟩,⟨(R u44 Z2252 44),(R Z5849 u112 112),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3175,Z6668,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z741 15),Z4343,Z7259,(R u15 Z741 15)⟩,⟨Z1482,(R Z5170 u103 103),Z1482,Z1482⟩,⟨(R u49 Z2510 49),Z6068,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z6809 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3632,Z6936,(R u1 Z201 1)⟩,⟨Z978,(R Z4771 u72 72),Z7586,Z978⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5368 u86 86),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2693 100),Z6256,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3830,Z7047,(R u65 Z441 65)⟩,⟨Z1167,Z4909,Z7708,Z1167⟩,⟨(R u44 Z2140 44),Z5700,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),Z6496,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z645 79),Z4148,Z7161,(R u79 Z645 79)⟩,⟨Z1387,Z5036,Z1387,Z1387⟩,⟨Z2329,(R Z5958 u68 68),Z2329,Z2329⟩,⟨Z3213,(R Z6716 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z759 15),Z4508,Z7296,(R u15 Z759 15)⟩,⟨Z1516,(R (R Z5200 u86 86) u103 103),Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6106,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,(R Z6829 u68 68),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38801 ok38801)
