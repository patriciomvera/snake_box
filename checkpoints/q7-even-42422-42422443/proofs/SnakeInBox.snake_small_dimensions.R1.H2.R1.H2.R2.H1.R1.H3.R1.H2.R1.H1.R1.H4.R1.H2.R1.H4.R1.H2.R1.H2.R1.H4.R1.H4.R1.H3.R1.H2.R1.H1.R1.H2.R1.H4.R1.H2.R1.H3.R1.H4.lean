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
private def s25191 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307490654584856) (lf 57349) (lf 57349)) (node (lf 8486322024707362447522) (lf 83569326800920) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1908933) (lf 860288693293219852) (lf 1908933) (lf 1908933)) (node (lf 16846315699) (lf 6936804511016068513804) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 1116988376039227438) (lf 11476885643) (lf 11476885643)) (node (lf 4094009357) (lf 954855485616783400) (lf 4094009357) (lf 4094009357)) (node (lf 121510330671253) (lf 1062972118612672548) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980484317) (lf 7748479269057321205780) (lf 16980484317) (lf 16980484317))) (node (node (lf 1237015) (lf 85764859985936) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 117653516156972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 1044957721713770556) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 7305757423382114566186) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615939724) (lf 7822122132363240767512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 1135023662652096588) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757368004648) (lf 1044926379994693640) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3277139) (lf 8707908146763358076998) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 2751766537) (lf 1134990677303361560) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 1062954524816015372) (lf 59928551710733) (lf 59928551710733)) (node (lf 1876181) (lf 7453367388276404027404) (lf 1876181) (lf 1876181))) (node (node (lf 9463480452) (lf 954870336271843392) (lf 9463480452) (lf 9463480452)) (node (lf 1071961176664227982) (lf 837761896110571560) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120967255) (lf 1044940128051331110) (lf 8120967255) (lf 8120967255)) (node (lf 2056415) (lf 8707908119275567382548) (lf 2056415) (lf 2056415))) (node (node (lf 1677893641) (lf 100059182366736) (lf 1677893641) (lf 1677893641)) (node (lf 35737953558569) (lf 1135026961187029036) (lf 35737953558569) (lf 35737953558569)) (node (lf 106994141370981130044981282) (lf 1004418178912763974) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 7305793456577180106802) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 9297915701458217795608) (lf 1826967) (lf 1826967)) (node (lf 12953559197) (lf 981901273442500692) (lf 12953559197) (lf 12953559197)) (node (lf 7315742795) (lf 882808885621522440) (lf 7315742795) (lf 7315742795)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 783718705078321192) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468516) (lf 6862972507520915324956) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 63227757748243) (lf 891817739512496148) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130745) (lf 8707908114877520871436) (lf 16712130745) (lf 16712130745))) (node (node (lf 1204243) (lf 13087014990) (lf 1204243) (lf 1204243)) (node (lf 11289920815357025861650) (lf 1116985074618466344) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 860288695843356722) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050873) (lf 8560118002699601379364) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550627475) (lf 1116988373152940048) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719529) (lf 963865984212058158) (lf 106115288719529) (lf 106115288719529)) (node (lf 8929278100447367282850) (lf 1044957723190165586) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 7305793462074738245692) (lf 3391803) (lf 3391803))) (node (node (lf 105563922071704) (lf 8043564126041450856472) (lf 105563922071704) (lf 105563922071704)) (node (lf 96718788228421268288241696) (lf 105014366601224) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13429788191944845590572) (lf 6789068428839538032652) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3187075))) (node (node (node (lf 22541666230281) (lf 13086851116) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 1134992876326453276) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5704933445) (lf 1004400584444756004) (lf 5704933445) (lf 5704933445)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981044251920580612) (lf 136352529055840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1466533) (lf 102259682132012) (lf 1466533) (lf 1466533)) (node (lf 53332555767837) (lf 1004410481391730744) (lf 53332555767837) (lf 53332555767837)) (node (lf 3211529) (lf 8707773020082839044132) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 136347495530512) (lf 121506572230805) (lf 121506572230805)) (node (lf 9150449853405433495704) (lf 963872581281824826) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 15369543845) (lf 738671705165299720) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 8707908141265799938108) (lf 3162439) (lf 3162439))) (node (node (lf 15369314469) (lf 9150422813661565763608) (lf 15369314469) (lf 15369314469)) (node (lf 11953940565911115702338) (lf 115461539381256) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040960233) (lf 6789149493632830849036) (lf 16040960233) (lf 16040960233)) (lf 102265520603152)))) (node (node (node (node (lf 155655) (lf 107212584894488) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8043735262827291246616) (lf 1384489) (lf 1384489)) (node (lf 50032947060747) (lf 882810539720867852) (lf 50032947060747) (lf 50032947060747)) (node (lf 2040051) (lf 7748461250260765179916) (lf 2040051) (lf 2040051))) (node (node (lf 15944059559947) (lf 107214598307894) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 1116985074618040360) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 860288695038050342) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 7305793440084505690132) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10268893319) (lf 1116978477548142608) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957927) (lf 138546787221548) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 1004413780731969604) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 8707709972986590625834) (lf 3359007) (lf 3359007))) (node (node (lf 86441664369572614215221262) (lf 9150287705672744402968) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723839311917) (lf 119853210615884) (lf 68723839311917) (lf 68723839311917)) (node (lf 1621361843598295080) (lf 1062942977795899400) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3359067) (lf 8707854105766852788298) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7158066364012550996100) (lf 878307490923020316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 59929625468941) (lf 860278798225293332) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130803) (lf 8707745985290935238668) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 4362461225) (lf 864783493874843688) (lf 4362461225) (lf 4362461225)) (node (lf 6510256153) (lf 860288695306485802) (lf 6510256153) (lf 6510256153)) (node (lf 2023615) (lf 6789167521225479897124) (lf 2023615) (lf 2023615))) (node (node (lf 87971199107220) (lf 5234851856) (lf 87971199107220) (lf 87971199107220)) (node (lf 66524279136297) (lf 7822239238048180518958) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 1044957722384859206) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 7231970454783723536440) (lf 3326251) (lf 3326251))) (node (node (lf 2214830097) (lf 864774695634173976) (lf 2214830097) (lf 2214830097)) (node (lf 1135012671898730652) (lf 9298140915524447191126) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16040960235) (lf 1044938474622779400) (lf 16040960235) (lf 16040960235)) (lf 3342691))) (node (node (node (lf 13221666949) (lf 963877533915988008) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 7822257242551085383708) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953392339) (lf 945860935041040404) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 6936714443421567451156) (lf 2056315) (lf 2056315))) (node (node (lf 10134659219) (lf 1117009268907638868) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 837765192095219756) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817045) (lf 891817741525762098) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018049) (lf 7453331372673524531236) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 1116992771199516688) (lf 14698373275) (lf 14698373275)) (node (lf 136901614297257) (lf 9298276001523035996206) (lf 136901614297257) (lf 136901614297257)) (node (lf 7047258149) (lf 1062977068226936936) (lf 7047258149) (lf 7047258149)) (node (lf 3277117) (lf 8560172059089269456956) (lf 3277117) (lf 3277117))) (node (node (lf 417827) (lf 7084369463003828371480) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 105014769303560) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13429788191944442740780) (lf 6125057699778824273932) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3416479))) (node (node (node (lf 9740061028098951421958) (lf 119859854393388) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 4094009387) (lf 963856088607408156) (lf 4094009387) (lf 4094009387)) (node (lf 46734814781461) (lf 882810541331480612) (lf 46734814781461) (lf 46734814781461)) (node (lf 14020102025499227553884) (lf 7748434233061047418900) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 117108257235091) (lf 756688302966505488) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548473) (lf 102261024309292) (lf 1548473) (lf 1548473)) (node (lf 51132995575837) (lf 945860937456959544) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178765) (lf 6936741474914936373286) (lf 3178765) (lf 3178765))) (node (node (lf 88521223348365) (lf 117654187327504) (lf 88521223348365) (lf 88521223348365)) (node (lf 103916399648939) (lf 9298276008120105762874) (lf 103916399648939) (lf 103916399648939)) (node (lf 6912794663) (lf 1062930883167813640) (lf 6912794663) (lf 6912794663)) (node (lf 3162443) (lf 7748542345840383574084) (lf 3162443) (lf 3162443))) (node (node (lf 30239724199943) (lf 8043645190834743672856) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681115943859833552900) (lf 127556167467016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941737) (lf 6789167508031340363788) (lf 1941737) (lf 1941737)) (lf 117660831105040)))) (node (node (node (node (lf 1138821) (lf 963877532842246168) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 8043744270026546003992) (lf 57727112241189) (lf 57727112241189)) (node (lf 119860392116362) (lf 909832137485139980) (lf 119860392116362) (lf 119860392116362)) (node (lf 16980582629) (lf 7231970430594467725324) (lf 16980582629) (lf 16980582629))) (node (node (lf 42334217805837) (lf 107214866579514) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 783718699239850024) (lf 3154468903) (lf 3154468903)) (node (lf 1108007568553951430) (lf 1004410480183771174) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 115457138689183988937637950) (lf 8560172037099036901396) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429642899) (lf 837761893560287248) (lf 14429642899) (lf 14429642899)) (node (lf 135801968418983) (lf 963886874261880876) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 1004423676336767044) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 8707854088174666743850) (lf 3178789) (lf 3178789))) (node (node (lf 1564833) (lf 6715371531134182948888) (lf 1564833) (lf 1564833)) (node (lf 11658900734477227884572) (lf 138546787385420) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1908965) (lf 846777889042399240) (lf 1908965) (lf 1908965)) (node (lf 3539291) (lf 8707908158857985982556) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483101701) (lf 981891931620196380) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 783712100156801052) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322848423038629232654) (lf 860285395295158292) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16577880279) (lf 7748542315054057996300) (lf 16577880279) (lf 16577880279))) (node (node (lf 5301723147) (lf 116553870311459) (lf 5301723147) (lf 5301723147)) (node (lf 3020234769) (lf 92365419806760) (lf 3020234769) (lf 3020234769)) (node (lf 1794139) (lf 1004411579963850794) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 8707628904894762926116) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 101165808427156) (lf 6442811408) (lf 101165808427156) (lf 101165808427156)) (node (lf 66524816023577) (lf 8043645202929371578414) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 1004418179181199434) (lf 1892547) (lf 1892547)) (node (lf 3227955) (lf 7453367412465659838520) (lf 3227955) (lf 3227955))) (node (node (lf 4362346521) (lf 83569326522392) (lf 4362346521) (lf 4362346521)) (node (lf 516151) (lf 1135043453861691488) (lf 516151) (lf 516151)) (node (lf 16040943819) (lf 1044942872669356040) (lf 16040943819) (lf 16040943819)) (lf 3342697))) (node (node (node (lf 2617319431) (lf 95668450738220) (lf 2617319431) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 864776896805077020) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410953375891) (lf 1044940126843371540) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 7748371182666264117268) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 117660831187030) (lf 14161240211) (lf 14161240211)) (node (lf 12685090995) (lf 95663954444332) (lf 12685090995) (lf 12685090995)) (node (lf 51133398294605) (lf 945860937054306354) (lf 51133398294605) (lf 51133398294605)) (node (lf 3195139) (lf 8707709969688055742500) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 105558217064464) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711688377) (lf 9298023804341949300790) (lf 16711688377) (lf 16711688377)) (node (lf 15906709733) (lf 765688905285599240) (lf 15906709733) (lf 15906709733)) (node (lf 3506497) (lf 8707755018878469062716) (lf 3506497) (lf 3506497))) (node (node (lf 1466531) (lf 819738701508034584) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 122607894986760) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 6936714439023520940044) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 136352529055788) (lf 5033271307) (lf 5033271307)) (node (lf 24741897609229) (lf 1134992876326617116) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 909832139095752740) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599021) (lf 7453313349478921994260) (lf 16980599021) (lf 16980599021))) (node (node (lf 117108525703317) (lf 837753097467133968) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548453) (lf 105558351282220) (lf 1548453) (lf 1548453)) (node (lf 139103053766813) (lf 1044957721445335096) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326221) (lf 8560136018197622521894) (lf 3326221) (lf 3326221))) (node (node (lf 121508719763613) (lf 138546787385360) (lf 121508719763613) (lf 121508719763613)) (node (lf 9224227824150620029098) (lf 9150539929242110165056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257831) (lf 828752495148040200) (lf 15638257831) (lf 15638257831)) (node (lf 3391821) (lf 8560235113882099269700) (lf 3391821) (lf 3391821))) (node (node (lf 88859811084653856798556166) (lf 954846689524023320) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990151) (lf 1004384090159480844) (lf 47834057990151) (lf 47834057990151)) (node (lf 7718199347) (lf 7748398199865981878284) (lf 7718199347) (lf 7718199347)) (lf 138549404860432)))) (node (node (node (node (lf 1138823) (lf 1116982327987077144) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 981868288093667352) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551710789) (lf 990896930777956364) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040037) (lf 8117414146134136815628) (lf 2040037) (lf 2040037))) (node (node (lf 81000834017453136196747268) (lf 1116999922454822970) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 7084369471799921393704) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 945860936248999974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 8560199058696801173524) (lf 2105567) (lf 2105567))) (node (node (lf 7896026202252887867526) (lf 92365419511824) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 117654187327532) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 1062972120760156228) (lf 876647) (lf 876647)) (node (lf 3309861) (lf 7748461271151486107698) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 7822176175558769311768) (lf 1564827) (lf 1564827)) (node (lf 139101174472891) (lf 8043744303011894837332) (lf 139101174472891) (lf 139101174472891)) (node (lf 16712016041) (lf 945857082320945160) (lf 16712016041) (lf 16712016041)) (lf 3440993))) (node (node (node (lf 4630618117) (lf 1116999920441557020) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 963856087935975452) (lf 128105521160357) (lf 128105521160357)) (node (lf 50033618231379) (lf 860290892853379092) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577650871) (lf 8560235083095773691916) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745222795) (lf 13087014988) (lf 11745222795) (lf 11745222795)) (node (lf 1466419) (lf 9150539916047970631720) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 1004423674591936554) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067521) (lf 7453286336677250744356) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 864786790262095888) (lf 10537361555) (lf 10537361555)) (node (lf 12953526455) (lf 1116988373153185838) (lf 12953526455) (lf 12953526455)) (node (lf 1925283) (lf 1062972121162809418) (lf 1925283) (lf 1925283)) (node (lf 3506487) (lf 8707746009480191049784) (lf 3506487) (lf 3506487))) (node (node (lf 6510092321) (lf 6862972505321892069400) (lf 6510092321) (lf 6510092321)) (node (lf 1564855) (lf 105012755791880) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 1062960569982205960) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 13355835527) (lf 102265520603180) (lf 13355835527) (lf 13355835527)) (node (lf 129205167055019) (lf 963856087936237596) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 860278799299035172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315739) (lf 6936723450620822208532) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 119859854442586) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685041829) (lf 954863182198259756) (lf 12685041829) (lf 12685041829)) (node (lf 51133398229021) (lf 1044957721042681906) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293443) (lf 8707745998485074772004) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736280084) (lf 1116998268757737488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288604825) (lf 864793389479493690) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906676933) (lf 909804095508938760) (lf 15906676933) (lf 15906676933)) (node (lf 3227973) (lf 8560235109484052758588) (lf 3227973) (lf 3227973))) (node (node (lf 88255274378863047984037892) (lf 837753098675372056) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 108864469516296) (lf 1630403) (lf 1630403)) (node (lf 1958119) (lf 7748371178268217606156) (lf 1958119) (lf 1958119)) (lf 10939105296))) (node (node (node (lf 11476770955) (lf 864786796906020910) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 837761893560320040) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916741) (lf 1004423674189283364) (lf 14295916741) (lf 14295916741)) (node (lf 139105067049149) (lf 8707691946493453205524) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537312389) (lf 83569326358544) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 105559559241772) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 1004413780195098684) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3178773) (lf 6936804527508742930474) (lf 3178773) (lf 3178773))) (node (node (lf 121508719730829) (lf 6862891440528599253016) (lf 121508719730829) (lf 121508719730829)) (node (lf 1548349) (lf 116553870327884) (lf 1548349) (lf 1548349)) (node (lf 16577781927) (lf 1044925280483049480) (lf 16577781927) (lf 16577781927)) (node (lf 3457359) (lf 8707908145663846449220) (lf 3457359) (lf 3457359))) (node (node (lf 127005338443943) (lf 1116976278525280280) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 1004393985764278284) (lf 15503909063) (lf 15503909063)) (node (lf 1990835) (lf 6789203536828359393292) (lf 1990835) (lf 1990835)) (lf 107212584615960))))) (node (node (node (node (node (lf 90117) (lf 83567984271384) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1116976278525296664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15570878660) (lf 1004403881369075724) (lf 15570878660) (lf 15570878660)) (node (lf 16309182643) (lf 7231952416195958210572) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1116999921649516590) (lf 13624500363) (lf 13624500363)) (node (lf 7315365933) (lf 963862685005742120) (lf 7315365933) (lf 7315365933)) (node (lf 14832803989) (lf 860280998456541222) (lf 14832803989) (lf 14832803989)) (node (lf 16980484285) (lf 8117414150532183326740) (lf 16980484285) (lf 16980484285))) (node (node (lf 3691192343) (lf 783712100156669968) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 119852807847980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 1062954528037240892) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 7453331375972059414570) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 7895909108658213191704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860077) (lf 981902372551442508) (lf 68723570860077) (lf 68723570860077)) (node (lf 1621353597059760168) (lf 828755793682972680) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3293523) (lf 8560235117180634153034) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 7046766629) (lf 9298275989428408090648) (lf 7046766629) (lf 7046766629)) (node (lf 59929625468997) (lf 1062972117002059788) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135043461781422292) (lf 7748515293456293724172) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 10470137994) (lf 963877535526600768) (lf 10470137994) (lf 10470137994)) (node (lf 3154485289) (lf 9150422822457658785832) (lf 3154485289) (lf 3154485289)) (node (lf 6510272537) (lf 1062954526560845862) (lf 6510272537) (lf 6510272537)) (node (lf 2056383) (lf 6789149506826970382372) (lf 2056383) (lf 2056383))) (node (node (lf 3825410069) (lf 102258474057744) (lf 3825410069) (lf 3825410069)) (node (lf 35737953558553) (lf 136347495694380) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892581) (lf 990900782491205702) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 7748515314347014651954) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 783709901133545496) (lf 1826959) (lf 1826959)) (node (lf 16980123837) (lf 1117009263874277460) (lf 16980123837) (lf 16980123837)) (node (lf 7315742763) (lf 891816085010481160) (lf 7315742763) (lf 7315742763)) (lf 3162467))) (node (node (node (lf 11074117765) (lf 878304193193394216) (lf 11074117765) (lf 11074117765)) (node (lf 127555698237606) (lf 7084333436405832597532) (lf 127555698237606) (lf 127555698237606)) (node (lf 102157552558725185994768402) (lf 1004411578487455764) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17249018041) (lf 6272631656766815633428) (lf 17249018041) (lf 17249018041))) (node (node (lf 3422724115) (lf 136352529055822) (lf 3422724115) (lf 3422724115)) (node (lf 12550856883) (lf 1134999473396383784) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 1004406082942500914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105597) (lf 8707691955289546227748) (lf 2105597) (lf 2105597))) (node (node (lf 14698111123) (lf 1135002771930857488) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719513) (lf 981880382721572910) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876069) (lf 1062972121699680338) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7453367414664683094076) (lf 3506491) (lf 3506491))) (node (node (lf 303139) (lf 783709904489005080) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 122606552645640) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429720636300764741676) (lf 6936642381429482881036) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847))) (node (node (node (lf 9739988966106397196292) (lf 13086867500) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1053944578863022218) (lf 8043735265026314502172) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5704933397) (lf 860288694903832612) (lf 5704933397) (lf 5704933397)) (node (lf 9298289549712696230074) (lf 6789203541226405904404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981046450943836164) (lf 138551552344160) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1466517) (lf 102259816349740) (lf 1466517) (lf 1466517)) (node (lf 68725987057741) (lf 891817741928415288) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260681) (lf 8560280132286187012132) (lf 3260681) (lf 3260681))) (node (node (lf 103914386186381) (lf 117653516173328) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064487979) (lf 9150548933142830039098) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892455) (lf 828743699054886920) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7453376426261984362564) (lf 3260743) (lf 3260743))) (node (node (lf 1026913085091496068) (lf 9297996766251510611992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953868503918561476612) (lf 122609640030216) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1958125) (lf 6936723446222775697420) (lf 1958125) (lf 1958125)) (lf 105564055535632)))) (node (node (node (node (lf 155659) (lf 954846689523687448) (lf 155659) (lf 155659)) (node (lf 2751782949) (lf 954846690329395224) (lf 2751782949) (lf 2751782949)) (node (lf 58829979639883) (lf 1004410478438940684) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980533461) (lf 8117396131735627300876) (lf 16980533461) (lf 16980533461))) (node (node (lf 24740957921293) (lf 1116999922186387510) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 1134999473395957800) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839151175) (lf 1004403883113906214) (lf 5839151175) (lf 5839151175)) (node (lf 1056891) (lf 7453367392674450538516) (lf 1056891) (lf 1056891))) (node (node (lf 12282175639) (lf 1134992876326060048) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 6443089964) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 945863686705791044) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 8560172049193664806954) (lf 3440927) (lf 3440927))) (node (node (lf 1319067) (lf 9297861658262689251352) (lf 1319067) (lf 1319067)) (node (lf 68723839311901) (lf 1117012562409111628) (lf 68723839311901) (lf 68723839311901)) (node (lf 16712016103) (lf 882803388063301640) (lf 16712016103) (lf 16712016103)) (node (lf 3391835) (lf 8707908148962381332554) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1089541) (lf 107212853313564) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 756690504405811228) (lf 3825541129) (lf 3825541129)) (node (lf 12249124504285601153036) (lf 1004393986301149204) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16712130791) (lf 7453376395475658784780) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154255887) (lf 1135012670153392192) (lf 3154255887) (lf 3154255887)) (node (lf 3154452497) (lf 9150449844055423057960) (lf 3154452497) (lf 3154452497)) (node (lf 8120868889) (lf 882810541734133802) (lf 8120868889) (lf 8120868889)) (node (lf 1958111) (lf 6936741473815424745508) (lf 1958111) (lf 1958111))) (node (node (lf 828750302635278484) (lf 116553870049296) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279136281) (lf 7084387489496965791790) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 1062958376529264710) (lf 1876131) (lf 1876131)) (node (lf 3211569) (lf 8117414170323392626744) (lf 3211569) (lf 3211569))) (node (node (lf 4362346525) (lf 83567984345112) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 1117010363385905238) (lf 1564735) (lf 1564735)) (node (lf 16846266603) (lf 1062952873400696840) (lf 16846266603) (lf 16846266603)) (lf 3178857))) (node (node (node (lf 13221798021) (lf 981891932425502760) (lf 13221798021) (lf 13221798021)) (node (lf 32438747488267) (lf 837755299040804892) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092925651) (lf 1004418175557320724) (lf 133605092925651) (lf 133605092925651)) (node (lf 8389615707) (lf 7231862348601457147924) (lf 8389615707) (lf 8389615707))) (node (node (lf 10403094675) (lf 1135023667417153620) (lf 10403094675) (lf 10403094675)) (node (lf 16308986035) (lf 864786790262095916) (lf 16308986035) (lf 16308986035)) (node (lf 53332555817037) (lf 1004411580500721714) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105537) (lf 7748479277853414228004) (lf 2105537) (lf 2105537))) (node (node (lf 8043618171440365453450) (lf 864793387331960848) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136901614297241) (lf 7822257256844736544822) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315693637) (lf 1062977070374420584) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 8707746011679214305340) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 819738700165857304) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 105015306240008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16980484331) (lf 6272631652368769122316) (lf 16980484331) (lf 16980484331)) (lf 3539325))) (node (node (node (lf 9740061028098951421956) (lf 10939531308) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 3020251149) (lf 981870487116922908) (lf 3020251149) (lf 3020251149)) (node (lf 6241820741) (lf 1004410480049553444) (lf 6241820741) (lf 6241820741)) (node (lf 14020102025499227422780) (lf 6936804515414115024916) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10537312403) (lf 83565836697616) (lf 10537312403) (lf 10537312403)) (node (lf 1515685) (lf 1116994970222805036) (lf 1515685) (lf 1515685)) (node (lf 68725718491165) (lf 1004418177973239864) (lf 68725718491165) (lf 68725718491165)) (node (lf 3195149) (lf 6936804525309719674918) (lf 3195149) (lf 3195149))) (node (node (lf 121506840682645) (lf 1117010363385823248) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399583387) (lf 105559559340096) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040927463) (lf 747687700647411720) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 8117477227315245695044) (lf 3244363) (lf 3244363))) (node (node (lf 56628540203047) (lf 864774697781821464) (lf 56628540203047) (lf 56628540203047)) (node (lf 14295801989) (lf 127558314950664) (lf 14295801989) (lf 14295801989)) (node (lf 2105581) (lf 6936741460621285212172) (lf 2105581) (lf 2105581)) (lf 10939531280)))) (node (node (node (node (lf 1204357) (lf 981891931351760920) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 963853889584152600) (lf 3825541159) (lf 3825541159)) (node (lf 128656485138570) (lf 1004413776973873164) (lf 128656485138570) (lf 128656485138570)) (node (lf 16980582613) (lf 7305757406889440149516) (lf 16980582613) (lf 16980582613))) (node (node (lf 80999653353768227677749252) (lf 954870335869190202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154436111) (lf 783718700582027304) (lf 3154436111) (lf 3154436111)) (node (lf 999917328870719638) (lf 891817740720455718) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105595) (lf 8707745989688981749780) (lf 2105595) (lf 2105595))) (node (node (lf 12282159239) (lf 864783491727163408) (lf 12282159239) (lf 12282159239)) (node (lf 135801968320663) (lf 116554675683372) (lf 135801968320663) (lf 135801968320663)) (node (lf 942181) (lf 1044942878508122180) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 8707908131370195288106) (lf 3195173) (lf 3195173))) (node (node (lf 1826977) (lf 6862945483724127797272) (lf 1826977) (lf 1826977)) (node (lf 11658900736126696652828) (lf 1135043453861691468) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15638241449) (lf 882806686598234120) (lf 15638241449) (lf 15638241449)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 89620667432988) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335525) (lf 837755296490553372) (lf 101716168335525) (lf 101716168335525)) (node (lf 12322920488879339945998) (lf 1004400583371014164) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 116561319460940) (lf 3154239495) (lf 3154239495)) (node (lf 4362444817) (lf 1116985074618302504) (lf 4362444817) (lf 4362444817)) (node (lf 51133398278219) (lf 909832139498405930) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 6789203550022498926628) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 136347495268368) (lf 3959660571) (lf 3959660571)) (node (lf 66524279021593) (lf 864786792409727022) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 1004423676739420234) (lf 1892515) (lf 1892515)) (node (lf 3277107) (lf 7748515317645549535288) (lf 3277107) (lf 3277107))) (node (node (lf 6509830169) (lf 1116976278525018136) (lf 6509830169) (lf 6509830169)) (node (lf 516143) (lf 122606687084582) (lf 516143) (lf 516143)) (node (lf 16040943787) (lf 1062957271447273480) (lf 16040943787) (lf 16040943787)) (lf 3178861))) (node (node (node (lf 4764803079) (lf 107214061027372) (lf 4764803079) (lf 4764803079)) (node (lf 90068884478223274941366282) (lf 9150449837458353291292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206034056162730178) (lf 1044957719029415956) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980599019) (lf 8560027921910960783380) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 1117010366271782998) (lf 14161436819) (lf 14161436819)) (node (lf 12416606373) (lf 1116988373152940076) (lf 12416606373) (lf 12416606373)) (node (lf 68725718605909) (lf 1004418177570586674) (lf 68725718605909) (lf 68725718605909)) (node (lf 3219847) (lf 7453367401470543560740) (lf 3219847) (lf 3219847))) (node (node (lf 51131384569877) (lf 954868679756480528) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416524441) (lf 1116992771199696950) (lf 12416524441) (lf 12416524441)) (node (lf 1908965) (lf 828739301008310280) (lf 1908965) (lf 1908965)) (node (lf 3547567) (lf 7748542341442337062972) (lf 3547567) (lf 3547567))) (node (node (lf 1351717) (lf 9150404799263056248856) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 122608163454984) (lf 614467) (lf 614467)) (node (lf 7449960527) (lf 7231862344203410636812) (lf 7449960527) (lf 7449960527)) (lf 107212584452112))) (node (node (node (lf 5033517067) (lf 138551552344108) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 9298275991627431346204) (lf 59926403964965) (lf 59926403964965)) (node (lf 121510330785989) (lf 1004413778584485924) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599005) (lf 7748461254658811691028) (lf 16980599005) (lf 16980599005))) (node (node (lf 10268876933) (lf 864774695634010128) (lf 10268876933) (lf 10268876933)) (node (lf 1548437) (lf 954868679756480556) (lf 1548437) (lf 1548437)) (node (lf 139103053717661) (lf 1062972119954849848) (lf 139103053717661) (lf 139103053717661)) (node (lf 3375377) (lf 8707709970787567370278) (lf 3375377) (lf 3375377))) (node (node (lf 103914386137229) (lf 1135043453861691408) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227824150620029082) (lf 9298113881832055013440) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040911047) (lf 846766893925957640) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 8707809066472044118084) (lf 3457357) (lf 3457357))) (node (node (lf 88859811120682653817520134) (lf 963853888912982040) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504854511682) (lf 860277698176778252) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 2023667) (lf 8117333081340843999244) (lf 2023667) (lf 2023667)) (lf 734172511369134104)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 9150566928849641881624) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 1004423672578670604) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040021) (lf 8560136003903971360780) (lf 2040021) (lf 2040021))) (node (node (lf 81000834017453136398098436) (lf 107215269232704) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 855780147877691534) (lf 7822239234749645635624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510272597) (lf 1004418176765280294) (lf 6510272597) (lf 6510272597)) (node (lf 2105535) (lf 8707773011286746021908) (lf 2105535) (lf 2105535))) (node (node (lf 1253401) (lf 1116985074618007568) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 1117010363385823276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 909835989198389318) (lf 942183) (lf 942183)) (node (lf 3326245) (lf 7231970451485188653106) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 7895963151853741735960) (lf 1826971) (lf 1826971)) (node (lf 12685107357) (lf 963886874932985940) (lf 12685107357) (lf 12685107357)) (node (lf 1908905) (lf 990893079265738760) (lf 1908905) (lf 1908905)) (lf 3473761))) (node (node (node (lf 2483200005) (lf 1135014318951071772) (lf 2483200005) (lf 2483200005)) (node (lf 101166412513444) (lf 85768349777948) (lf 101166412513444) (lf 101166412513444)) (node (lf 63228026200147) (lf 1004406080929234964) (lf 63228026200147) (lf 63228026200147)) (node (lf 9150697582724241866934) (lf 8707809035685718540300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11745222791) (lf 136352529055820) (lf 11745222791) (lf 11745222791)) (node (lf 32439284424723) (lf 9298113868637915480104) (lf 32439284424723) (lf 32439284424723)) (node (lf 121510733439179) (lf 1044940128319766570) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658034785) (lf 7748434241857140441124) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 95662612267024) (lf 10537361547) (lf 10537361547)) (node (lf 12416639145) (lf 1116988373153202222) (lf 12416639145) (lf 12416639145)) (node (lf 1990851) (lf 990907379560972370) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 8707773031077955321912) (lf 3277113) (lf 3277113))) (node (node (lf 10805813401) (lf 7084333434206809341976) (lf 10805813401) (lf 10805813401)) (node (lf 1564847) (lf 122604941836296) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 1044956066809085960) (lf 1941613) (lf 1941613)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 107214866432044) (lf 11208417415) (lf 11208417415)) (node (lf 129204361715851) (lf 981870486714155036) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 1004393987374891044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315707) (lf 8117315071340380995604) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182728842672787832836) (lf 1117012567442522202) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12685041813) (lf 100062001020972) (lf 12685041813) (lf 12685041813)) (node (lf 68725718605853) (lf 1062972119552196658) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326211) (lf 8560181053094384680996) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 1135012667535654928) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136902151184553) (lf 9150449853951027707962) (lf 136902151184553) (lf 136902151184553)) (node (lf 15906676901) (lf 990868890009567240) (lf 15906676901) (lf 15906676901)) (node (lf 3260741) (lf 8707809062073997606972) (lf 3260741) (lf 3260741))) (node (node (lf 10773348921001831055364) (lf 7896044216647034552344) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663171) (lf 122608834625544) (lf 1663171) (lf 1663171)) (node (lf 1958063) (lf 8560027917512914272268) (lf 1958063) (lf 1958063)) (lf 13086588944))) (node (node (node (lf 13624254603) (lf 878307492130979886) (lf 13624254603) (lf 13624254603)) (node (lf 4094009381) (lf 864783491727196200) (lf 4094009381) (lf 4094009381)) (node (lf 117112149942421) (lf 1044940127917113380) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249050861) (lf 7231970434992514236436) (lf 17249050861) (lf 17249050861))) (node (node (lf 14295474325) (lf 1116976278524854288) (lf 14295474325) (lf 14295474325)) (node (lf 31339772796967) (lf 1116998268757737516) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 1004418178241675324) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 7231952432688632627242) (lf 3195157) (lf 3195157))) (node (node (lf 6936696433977169445004) (lf 7084252369413516525592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738222026797) (lf 963886874261880908) (lf 35738222026797) (lf 35738222026797)) (node (lf 15503777959) (lf 1062939679260966920) (lf 15503777959) (lf 15503777959)) (node (lf 3539279) (lf 8560199086184591867974) (lf 3539279) (lf 3539279))) (node (node (lf 100617059360903) (lf 1134990677303197720) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 860280996711710732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577880275) (lf 6936777489418304241676) (lf 16577880275) (lf 16577880275)) (lf 783715955561054232))))) (node (node (node (node (node (lf 155653) (lf 89620398833688) (lf 155653) (lf 155653)) (node (lf 8486322021408760414342) (lf 1134990677303214104) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 860290892316508172) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980582643) (lf 7305739392490930634764) (lf 16980582643) (lf 16980582643))) (node (node (lf 7453250302387237781643) (lf 1135002774548742190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7315234829) (lf 981877083783659560) (lf 7315234829) (lf 7315234829)) (node (lf 14295802005) (lf 860285396503117862) (lf 14295802005) (lf 14295802005)) (node (lf 16980353213) (lf 8560136008302017871892) (lf 16980353213) (lf 16980353213))) (node (node (lf 5838921751) (lf 864776894657298448) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 6443073580) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 1004411581708681284) (lf 778327) (lf 778327)) (node (lf 3490077) (lf 8117414162626811232298) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615890572) (lf 8043483061248158040088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570860061) (lf 117654187327564) (lf 68723570860061) (lf 68723570860061)) (node (lf 13282196222757368004648) (lf 846770192460890120) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3342675) (lf 8707809069770579001418) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1335443) (lf 837759151358033948) (lf 1335443) (lf 1335443)) (node (lf 31338833158153) (lf 756690502258327580) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132458639373) (lf 860277698713649172) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023543) (lf 8117450174931155845132) (lf 2023543) (lf 2023543))) (node (node (lf 85771370446980) (lf 981891934036115520) (lf 85771370446980) (lf 85771370446980)) (node (lf 4362461229) (lf 864783492532666408) (lf 4362461229) (lf 4362461229)) (node (lf 8120885273) (lf 860285396771553322) (lf 8120885273) (lf 8120885273)) (node (lf 2023663) (lf 6936723459416915230756) (lf 2023663) (lf 2023663))) (node (node (lf 3825410057) (lf 105557411594256) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023607) (lf 138546787385388) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925349) (lf 1004423676470984774) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 8560172053591711318066) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 819738698689380376) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 139101174472861) (lf 981902372954128470) (lf 139101174472861) (lf 139101174472861)) (node (lf 8255266891) (lf 909830483788398600) (lf 8255266891) (lf 8255266891)) (lf 3195235))) (node (node (node (lf 13221601413) (lf 864783498371137576) (lf 13221601413) (lf 13221601413)) (node (lf 127555698237604) (lf 7084369465202851627036) (lf 127555698237604) (lf 127555698237604)) (node (lf 102158438002440724053245970) (lf 909832138022010900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712016057) (lf 6567779561946705330196) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570207763) (lf 963886881576763476) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 9298275998224501112872) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 882810542271004722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050817) (lf 7231970443788607258660) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 864791188308672528) (lf 12550627467) (lf 12550627467)) (node (lf 136902151184567) (lf 9298140893534214635566) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 1044957723861254236) (lf 7315726437) (lf 7315726437)) (node (lf 3522875) (lf 7748515319844572790844) (lf 3522875) (lf 3522875))) (node (node (lf 319523) (lf 9297942723055982067736) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 105014500835336) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788191944845393964) (lf 8559955859918876213260) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 116561319460908) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 954848889352650780) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 1004403882979688484) (lf 51132995625029) (lf 51132995625029)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 1135043458626453624) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685090981) (lf 954865381221548076) (lf 12685090981) (lf 12685090981)) (node (lf 53332555702301) (lf 1004411580903374904) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293449) (lf 8707854084876131860516) (lf 3293449) (lf 3293449))) (node (node (lf 121506572230797) (lf 6443089936) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 1116994970223116346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 846758097832804360) (lf 7047274567) (lf 7047274567)) (node (lf 3293511) (lf 8560181070686570725444) (lf 3293511) (lf 3293511))) (node (node (lf 1368103) (lf 864774696439644184) (lf 1368103) (lf 1368103)) (node (lf 11953940561512599404548) (lf 120959097602056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1958121) (lf 8117315066942334484492) (lf 1958121) (lf 1958121)) (lf 107215269134352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954870333587488792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 9150539907251877609496) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 891817738975625228) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2072819) (lf 8560117989505461846028) (lf 2072819) (lf 2072819))) (node (node (lf 42333143965709) (lf 864793393975787578) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 6862972514117985091624) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839151127) (lf 860290894061338662) (lf 5839151127) (lf 5839151127)) (node (lf 1056879) (lf 7748515297854340235284) (lf 1056879) (lf 1056879))) (node (node (lf 14429659287) (lf 92361929850896) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669479) (lf 136347495546924) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 1004418178778546244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490079) (lf 8707746001783609655338) (lf 3490079) (lf 3490079))) (node (node (lf 1319063) (lf 756688303235072024) (lf 1319063) (lf 1319063)) (node (lf 68723570745373) (lf 1135026961187029068) (lf 68723570745373) (lf 68723570745373)) (node (lf 1908967) (lf 990889780730806280) (lf 1908967) (lf 1908967)) (node (lf 3473755) (lf 8560280157574954451026) (lf 3473755) (lf 3473755)))) (node (node (node (lf 872488965) (lf 954870333855924252) (lf 872488965) (lf 872488965)) (node (lf 7046897705) (lf 7822176177757792567324) (lf 7046897705) (lf 7046897705)) (node (lf 12249124504285601103884) (lf 860280997248581652) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16712130775) (lf 8560181039900245147660) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301739535) (lf 1135012667535679552) (lf 5301739535) (lf 5301739535)) (node (lf 4362461201) (lf 9298023796645367906344) (lf 4362461201) (lf 4362461201)) (node (lf 8120967193) (lf 1004410480452206634) (lf 8120967193) (lf 8120967193)) (node (lf 1958079) (lf 7231889378995314442276) (lf 1958079) (lf 1958079))) (node (node (lf 101165338640532) (lf 117653515894800) (lf 101165338640532) (lf 101165338640532)) (node (lf 35737953443865) (lf 864786791067549742) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 1062972120894373958) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 8560136028093227171896) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 954846689523761176) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 1135024762163822678) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 909834881834975240) (lf 15906726091) (lf 15906726091)) (lf 3211625))) (node (node (node (lf 882795696851353733) (lf 107213658783784) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 58827831894059) (lf 9150422815860589019164) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 990896931314827284) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389615675) (lf 7305649324896429572116) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161191059) (lf 981902379597906006) (lf 14161191059) (lf 14161191059)) (node (lf 133603213631667) (lf 95662612267052) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057755) (lf 909832140035276850) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 8117414159328276348964) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 102261024309264) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 7822284278442500816950) (lf 12953526441) (lf 12953526441)) (node (lf 7315693605) (lf 666609712007053320) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 7453376421863937851452) (lf 3375425) (lf 3375425))) (node (node (lf 1368227) (lf 7822239225953552613400) (lf 1368227) (lf 1368227)) (node (lf 1597507) (lf 122607492284424) (lf 1597507) (lf 1597507)) (node (lf 16980484325) (lf 6567779557548658819084) (lf 16980484325) (lf 16980484325)) (lf 3383707))) (node (node (node (lf 1138699) (lf 13087014956) (lf 1138699) (lf 1138699)) (node (lf 7315234859) (lf 9150566931048665137180) (lf 7315234859) (lf 7315234859)) (node (lf 6241820693) (lf 891817740586237988) (lf 6241820693) (lf 6241820693)) (node (lf 114852675792889672121417788) (lf 7231952420594004721684) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14295408787) (lf 783709901133381648) (lf 14295408787) (lf 14295408787)) (node (lf 1515669) (lf 1135009369000722476) (lf 1515669) (lf 1515669)) (node (lf 139103053766869) (lf 1004423675531460664) (lf 139103053766869) (lf 139103053766869)) (node (lf 3244301) (lf 8560118003799113007142) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638221) (lf 1135026961187029008) (lf 103914654638221) (lf 103914654638221)) (node (lf 138001394393259) (lf 1116998268757835840) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577798375) (lf 765702099425329160) (lf 16577798375) (lf 16577798375)) (node (lf 3260747) (lf 8560199085085080240196) (lf 3260747) (lf 3260747))) (node (node (lf 88858040197222780681601030) (lf 9150449835259330035736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 129757338238984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140753462198504) (lf 7231889365801174908940) (lf 140753462198504) (lf 140753462198504)) (lf 13087014928)))) (node (node (node (node (lf 1335429) (lf 89620398997528) (lf 1335429) (lf 1335429)) (node (lf 2751782921) (lf 9150548914451132366872) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173196812426) (lf 945860934504169484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2072825) (lf 7453331359479384997900) (lf 2072825) (lf 2072825))) (node (node (lf 81000834017446539126980612) (lf 963877535123947578) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 9150368779262130241576) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108007568553951382) (lf 909832139229970470) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105591) (lf 8560181044298291658772) (lf 2105591) (lf 2105591))) (node (node (lf 14429642887) (lf 92364077334544) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 1117009263874179116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 827459) (lf 1044957722250641476) (lf 827459) (lf 827459)) (node (lf 3227941) (lf 7231952437086679138354) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 7084306412609045069848) (lf 1269911) (lf 1269911)) (node (lf 12953559227) (lf 117654187327566) (lf 12953559227) (lf 12953559227)) (node (lf 16712016101) (lf 891813885987192840) (lf 16712016101) (lf 16712016101)) (lf 3375457))) (node (node (node (lf 1409392645) (lf 107212853477404) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 864776894657429532) (lf 128104447402149) (lf 128104447402149)) (node (lf 12322920488879339913230) (lf 860288693830090772) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577781975) (lf 8560199054298754662412) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301723143) (lf 117660831105100) (lf 5301723143) (lf 5301723143)) (node (lf 4362412049) (lf 7896161319033439420456) (lf 4362412049) (lf 4362412049)) (node (lf 104575551798932480008470554) (lf 1004413778987139114) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8658067577) (lf 7231925407792333471780) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107144219) (lf 138546786959376) (lf 6107144219) (lf 6107144219)) (node (lf 11511056563710617518104) (lf 9150449847353957941294) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1990891) (lf 1044957722653294666) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 8117450199120411656248) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 1134990677302935576) (lf 4362346513) (lf 4362346513)) (node (lf 1581247) (lf 105014501302310) (lf 1581247) (lf 1581247)) (node (lf 16846250187) (lf 1044943972181000200) (lf 16846250187) (lf 16846250187)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 100066497314860) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 9298023790048298139676) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8043744303020015894674) (lf 1062954525352886292) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980599003) (lf 8707601874500905631764) (lf 16980599003) (lf 16980599003))) (node (node (lf 7748434236364146507923) (lf 1117010368419266646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606357) (lf 864791188308672556) (lf 12416606357) (lf 12416606357)) (node (lf 51133398294557) (lf 1004423675128807474) (lf 51133398294557) (lf 51133398294557)) (node (lf 3260675) (lf 8117450188125295378468) (lf 3260675) (lf 3260675))) (node (node (lf 51131384569869) (lf 963875879145439248) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 864793388137316410) (lf 16711622825) (lf 16711622825)) (node (lf 15638241445) (lf 846753699786227720) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 8117477222917199183932) (lf 3178821) (lf 3178821))) (node (node (lf 10773096719422698307588) (lf 9297978751853001097240) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 680003) (lf 107764957872136) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 7305649320498383061004) (lf 7449731119) (lf 7449731119)) (lf 89620666875920))) (node (node (node (lf 9597722763) (lf 819750800632234030) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 783718697226567720) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804051) (lf 945860936114782244) (lf 14832804051) (lf 14832804051)) (node (lf 139105067180253) (lf 8117396136133673811988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 117108257235077) (lf 83567984181264) (lf 117108257235077) (lf 117108257235077)) (node (lf 1351829) (lf 963875879145439276) (lf 1351829) (lf 1351829)) (node (lf 138553297944788) (lf 882810542942093372) (lf 138553297944788) (lf 138553297944788)) (node (lf 3408145) (lf 8560172046994641551398) (lf 3408145) (lf 3408145))) (node (node (lf 121506572181645) (lf 702645107706527768) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150619963546) (lf 1135012667535917120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911015) (lf 882795691481792520) (lf 16040911015) (lf 16040911015)) (node (lf 3359055) (lf 8560280149878373056580) (lf 3359055) (lf 3359055))) (node (node (lf 100617059377319) (lf 981868287690899480) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736546106338197510) (lf 1004392886252634124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2056435) (lf 8560054939110678544396) (lf 2056435) (lf 2056435)) (lf 878287699444989976)))) (node (node (node (node (lf 1597575) (lf 1135014318682636312) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 9298140881439586730008) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 1044940126306500620) (lf 59929625469003) (lf 59929625469003)) (node (lf 2072805) (lf 8707709956493916209164) (lf 2072805) (lf 2072805))) (node (node (lf 85771370446980) (lf 107215269249088) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260774) (lf 9150404808059149271080) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120885333) (lf 990896932522786854) (lf 8120885333) (lf 8120885333)) (node (lf 2056439) (lf 8560280123490093989908) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1134999473395925008) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 119853210615852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 1004413780866187334) (lf 942187) (lf 942187)) (node (lf 3162407) (lf 7748479285549995622450) (lf 3162407) (lf 3162407))) (node (node (lf 1237135) (lf 756688306724732952) (lf 1237135) (lf 1237135)) (node (lf 16980091067) (lf 9150548947436481200212) (lf 16980091067) (lf 16980091067)) (node (lf 16712016041) (lf 1044936275599491080) (lf 16712016041) (lf 16712016041)) (lf 3490145))) (node (node (node (lf 4630683653) (lf 92369915838504) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468516) (lf 1116978477548273692) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 63228026216531) (lf 882810540257738772) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 8560280119092047478796) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 138551552344140) (lf 1140957193) (lf 1140957193)) (node (lf 63225878470707) (lf 963862685677174824) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029675210) (lf 1044957720505810986) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 6936804524210208047140) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 954858784151683088) (lf 12550643867) (lf 12550643867)) (node (lf 12416639129) (lf 954858784957300782) (lf 12416639129) (lf 12416639129)) (node (lf 1990819) (lf 1004423677276291154) (lf 1990819) (lf 1990819)) (node (lf 3326265) (lf 8707854095871248138296) (lf 3326265) (lf 3326265))) (node (node (lf 12953329821) (lf 783709903146827800) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 105013292728328) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 1062977062656868360) (lf 68726792233005) (lf 68726792233005)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 105564055535660) (lf 13355901063) (lf 13355901063)) (node (lf 837765199679471754) (lf 85768350040092) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1744981) (lf 860280998322323492) (lf 1744981) (lf 1744981)) (node (lf 16846250203) (lf 6789167512429386874900) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980732527781374738436) (lf 1135026965952036954) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1548467) (lf 1116992771199516716) (lf 1548467) (lf 1548467)) (node (lf 53332555767885) (lf 1004406083345154104) (lf 53332555767885) (lf 53332555767885)) (node (lf 3350935) (lf 8117477209723059650596) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 117653516156944) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184537) (lf 9298023806540972556346) (lf 136902151184537) (lf 136902151184537)) (node (lf 1876165) (lf 1044912086343319560) (lf 1876165) (lf 1876165)) (node (lf 3293509) (lf 8560280145480326545468) (lf 3293509) (lf 3293509))) (node (node (lf 10773348923200854310916) (lf 8043618169236979400728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1728707) (lf 111063492804616) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 8707601870102859120652) (lf 16040943791) (lf 16040943791)) (lf 95668450738192))) (node (node (node (lf 11476787339) (lf 95668451147822) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 92364077367336) (lf 3020201997) (lf 3020201997)) (node (lf 14295916693) (lf 1044957720103157796) (lf 14295916693) (lf 14295916693)) (node (lf 17249050845) (lf 7305757411287486660628) (lf 17249050845) (lf 17249050845))) (node (node (lf 14295408773) (lf 1134990677302771728) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 1135012667535654956) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297895580) (lf 1004423675799896124) (lf 138553297895580) (lf 138553297895580)) (node (lf 3277077) (lf 8707691958588081111082) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 702645109854011416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026781) (lf 981901273039798348) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 828753594659684360) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162451) (lf 8707773038774536716358) (lf 3162451) (lf 3162451))) (node (node (lf 127005875364007) (lf 954846689524039704) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630405) (lf 860285394758287372) (lf 1630405) (lf 1630405)) (node (lf 16577880243) (lf 7231925394598193938444) (lf 16577880243) (lf 16577880243)) (lf 878297595049787416))))) (node (node (node (node (node (lf 90119) (lf 107212584878104) (lf 90119) (lf 90119)) (node (lf 8486322024707295297670) (lf 7896161310237346398232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 1004406080392364044) (lf 58829174317131) (lf 58829174317131)) (node (lf 16712098005) (lf 7453313345080875483148) (lf 16712098005) (lf 16712098005))) (node (node (lf 1155085) (lf 878307492667850806) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 92365419544616) (lf 33538124849165) (lf 33538124849165)) (node (lf 990909030104334484) (lf 1004400584578973734) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104127525053) (lf 8707709960891962720276) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893331) (lf 85768349646864) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 136347495530540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778319) (lf 909834889686761540) (lf 778319) (lf 778319)) (node (lf 3522845) (lf 8560136020396645777450) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 702645111196188696) (lf 270363) (lf 270363)) (node (lf 35738221912093) (lf 1117010363385823308) (lf 35738221912093) (lf 35738221912093)) (node (lf 1621361843598311464) (lf 990885382684229640) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3178841) (lf 8560280153176907939914) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1597587) (lf 864780749122306076) (lf 1597587) (lf 1597587)) (node (lf 57728185999397) (lf 6420223628153316507676) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928551661581) (lf 1004392886789505044) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147447) (lf 8560172032700990390284) (lf 8121147447) (lf 8121147447))) (node (node (lf 10470137988) (lf 107215269396544) (lf 10470137988) (lf 10470137988)) (node (lf 3154485265) (lf 7896071247040891846696) (lf 3154485265) (lf 3154485265)) (node (lf 8120967253) (lf 1004400584847409194) (lf 8120967253) (lf 8120967253)) (node (lf 2023647) (lf 8560036937906308562980) (lf 2023647) (lf 2023647))) (node (node (lf 828750302635278484) (lf 5100634128) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 31339772715033) (lf 1135043453861691436) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990885) (lf 1044943978019749958) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 7453376416366379712562) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 837753097467297816) (lf 2214830105) (lf 2214830105)) (node (lf 16980091037) (lf 9150566962934502342742) (lf 16980091037) (lf 16980091037)) (node (lf 7181262891) (lf 990895278289027080) (lf 7181262891) (lf 7181262891)) (lf 3309923))) (node (node (node (lf 11074183301) (lf 107213658619944) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1004413777510744084) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153058410315186360) (lf 6789140490831622602772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570453523) (lf 116561319559252) (lf 5570453523) (lf 5570453523)) (node (lf 16308953267) (lf 819750793317302316) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1004410480989077554) (lf 1810525) (lf 1810525)) (node (lf 2105593) (lf 7305757420083579682852) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 100062001020944) (lf 14698111115) (lf 14698111115)) (node (lf 101717107875993) (lf 1116988373153349678) (lf 101717107875993) (lf 101717107875993)) (node (lf 7047258181) (lf 1062972122370768988) (lf 7047258181) (lf 7047258181)) (node (lf 3178813) (lf 8117450201319434911804) (lf 3178813) (lf 3178813))) (node (node (lf 352291) (lf 6863008534118911098904) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 122606686879752) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 110016824868412175078228012) (lf 8707529812508821061644) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3391869))) (node (node (node (lf 9740061028098481635332) (lf 117660831105068) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3020251173) (lf 8043744272225569259548) (lf 3020251173) (lf 3020251173)) (node (lf 51132995624981) (lf 860290893927120932) (lf 51132995624981) (lf 51132995624981)) (node (lf 68726792364093) (lf 7305712375291212873748) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10268876947) (lf 702645106632753168) (lf 10268876947) (lf 10268876947)) (node (lf 12685090965) (lf 981886979388424236) (lf 12685090965) (lf 12685090965)) (node (lf 68725987057693) (lf 1004413779926663224) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730843) (lf 981902372551442448) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 1135009369001033786) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 1044916484389896200) (lf 7047274535) (lf 7047274535)) (node (lf 3342663) (lf 8707755023276515573828) (lf 3342663) (lf 3342663))) (node (node (lf 30239724216359) (lf 7896071238244798824472) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953940565910645915652) (lf 122610311200776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17248919785) (lf 8707610877302113878028) (lf 17248919785) (lf 17248919785)) (lf 116561319460880)))) (node (node (node (node (lf 1106053) (lf 963859940656201752) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 9298113859841822457880) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491845314) (lf 1004411577950584844) (lf 128657491845314) (lf 128657491845314)) (node (lf 1990869) (lf 8707691942095406694412) (lf 1990869) (lf 1990869))) (node (node (lf 42334217707533) (lf 878307492936286266) (lf 42334217707533) (lf 42334217707533)) (node (lf 1433647) (lf 7084333443002902364200) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 882810541465698342) (lf 135804116164807) (lf 135804116164807)) (node (lf 1007727) (lf 8117450179329202356244) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 783718697226534928) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 138546787237932) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 990899682979577924) (lf 843877) (lf 843877)) (node (lf 3522847) (lf 8707773023381373927466) (lf 3522847) (lf 3522847))) (node (node (lf 1319055) (lf 6420223625954293252120) (lf 1319055) (lf 1319055)) (node (lf 11658900736126696767532) (lf 136347495694412) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15638257833) (lf 1062947375842476040) (lf 15638257833) (lf 15638257833)) (node (lf 3490139) (lf 8707908153360427843666) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 9297915703657241051164) (lf 7046766601) (lf 7046766601)) (node (lf 12322920488879339946054) (lf 1004396185324437524) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16712130743) (lf 8707754992490189996044) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154239499) (lf 1135014321366990912) (lf 3154239499) (lf 3154239499)) (node (lf 4362444841) (lf 954855485617045544) (lf 4362444841) (lf 4362444841)) (node (lf 1549291054145634328) (lf 891817740988891178) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1827007) (lf 8560054952304818077732) (lf 1827007) (lf 1827007))) (node (node (lf 101165808427158) (lf 119852807585808) (lf 101165808427158) (lf 101165808427158)) (node (lf 66524816023593) (lf 7822284274044454305838) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 945866985240674378) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 8707709980683172020280) (lf 3195187) (lf 3195187))) (node (node (lf 2214797329) (lf 963853888912719896) (lf 2214797329) (lf 2214797329)) (node (lf 516155) (lf 9298276023513268551766) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 990899676335603720) (lf 15906726059) (lf 15906726059)) (lf 3309929))) (node (node (node (lf 1105927) (lf 1135014319756378152) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 9297996768450533867548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410819158163) (lf 1004423673115541524) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255135803) (lf 7453223277486374420500) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 117658683703382) (lf 14161207443) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 954858784151683116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 1004413779524010034) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 8560136017098110894116) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 1116994970222805008) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 9150449851752004452406) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 738667307118723080) (lf 6778560549) (lf 6778560549)) (node (lf 3408193) (lf 8560181066288524214332) (lf 3408193) (lf 3408193))) (node (node (lf 1400995) (lf 8043600154838469885976) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 105015708942344) (lf 565315) (lf 565315)) (node (lf 138554371817700) (lf 6789140486433576091660) (lf 138554371817700) (lf 138554371817700)) (lf 3408255))) (node (node (node (lf 2885787659) (lf 136350381572140) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 9298140883638609985564) (lf 33538124898341) (lf 33538124898341)) (node (lf 5704818709) (lf 1004411579561197604) (lf 5704818709) (lf 5704818709)) (node (lf 14020102025498287898684) (lf 7305739396888977145876) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 10537345173) (lf 819738698689216528) (lf 10537345173) (lf 10537345173)) (node (lf 12684927125) (lf 105558217064492) (lf 12684927125) (lf 12684927125)) (node (lf 121510733455517) (lf 1044940129259290680) (lf 121510733455517) (lf 121510733455517)) (node (lf 3293453) (lf 8117414160427787976742) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682637) (lf 136347495694352) (lf 121506840682637) (lf 121506840682637)) (node (lf 7010609527555859234970) (lf 1135012667535753280) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15638257863) (lf 801730896981164040) (lf 15638257863) (lf 15638257863)) (node (lf 3375437) (lf 8707773037675025088580) (lf 3375437) (lf 3375437))) (node (node (lf 88859811120685952419553314) (lf 9298023787849274884120) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 860268902083624972) (lf 1630279) (lf 1630279)) (node (lf 1990771) (lf 7305676342096147333132) (lf 1990771) (lf 1990771)) (lf 136352529055760)))) (node (node (node (node (lf 1597573) (lf 107212585041944) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 9298122867041077215256) (lf 7046766631) (lf 7046766631)) (node (lf 51132458688581) (lf 1004418175020449804) (lf 51132458688581) (lf 51132458688581)) (node (lf 16711983317) (lf 7748479264659274694668) (lf 16711983317) (lf 16711983317))) (node (node (lf 81000834017453136398098442) (lf 107214866743354) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 1004413778718703654) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105583) (lf 8117477200926966628372) (lf 2105583) (lf 2105583))) (node (node (lf 14429905047) (lf 963862685005709328) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 981902372551442476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 827427) (lf 1062957277017636932) (lf 827427) (lf 827427)) (node (lf 3260709) (lf 7305739413381651562546) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 756688305382555672) (lf 1269903) (lf 1269903)) (node (lf 106115557187741) (lf 1117010363385823310) (lf 106115557187741) (lf 106115557187741)) (node (lf 2040041) (lf 909828284765110280) (lf 2040041) (lf 2040041)) (lf 3408225))) (node (node (node (lf 2483134469) (lf 1116982328255512604) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160359) (lf 954848888547016732) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728595) (lf 1004403881905946644) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8707773006888699510796) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 119859854393420) (lf 5301985295) (lf 5301985295)) (node (lf 1369119578441187344) (lf 954855486422417448) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 104576584825608357357961242) (lf 1004418177033715754) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067553) (lf 7305712384087305895972) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107389979) (lf 837765192095219728) (lf 6107389979) (lf 6107389979)) (node (lf 11511308769138242289688) (lf 9298023799943902789678) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1925315) (lf 1062960575552520266) (lf 1925315) (lf 1925315)) (node (lf 3424567) (lf 8560172056890246201400) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 6715398552731947221016) (lf 6509830161) (lf 6509830161)) (node (lf 1564859) (lf 122608834625599) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 1044946171204288520) (lf 16846250155) (lf 16846250155)) (lf 3342701))) (node (node (node (lf 11208351879) (lf 107214597963820) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 954848888547278876) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 1062972117538930708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980598971) (lf 6789149498030877360148) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 100060658843692) (lf 1515699) (lf 1515699)) (node (lf 68725718605901) (lf 1044940128856637490) (lf 68725718605901) (lf 68725718605901)) (node (lf 3285391) (lf 8560172045895129923620) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 105559559241744) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16711622809) (lf 7822284280641524072506) (lf 16711622809) (lf 16711622809)) (node (lf 1941733) (lf 882782497342062600) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 8707773033276978577468) (lf 3195205) (lf 3195205))) (node (node (lf 10773348923201055662114) (lf 7084387477402337886232) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1614019) (lf 122608700391432) (lf 1614019) (lf 1614019)) (node (lf 1958123) (lf 7453223273088327909388) (lf 1958123) (lf 1958123)) (lf 92369915805712))) (node (node (node (lf 10403029131) (lf 837765199141748782) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 819747494782402600) (lf 59927477723179) (lf 59927477723179)) (node (lf 121510330785941) (lf 1004418176631062564) (lf 121510330785941) (lf 121510330785941)) (node (lf 139105067180221) (lf 8560117993903508357140) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14295441557) (lf 963853888912556048) (lf 14295441557) (lf 14295441557)) (node (lf 846777896962130068) (lf 981890277923356716) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510666338460) (lf 1004410481660166204) (lf 121510666338460) (lf 121510666338460)) (node (lf 3457297) (lf 6936777505910978658346) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730837) (lf 6420169582758764707864) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 9298276011418640646208) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781959) (lf 909817289648668680) (lf 16577781959) (lf 16577781959)) (node (lf 3408207) (lf 8707854102468317904964) (lf 3408207) (lf 3408207))) (node (node (lf 96218610196615) (lf 83569326784536) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 860278797688422412) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990867) (lf 8707628891700623392780) (lf 1990867) (lf 1990867)) (lf 89620398571544)))) (node (node (node (node (lf 1204363) (lf 89620667007004) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1116976278525444120) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688525) (lf 1044957718492545036) (lf 51132458688525) (lf 51132458688525)) (node (lf 2072789) (lf 7305793435686459179020) (lf 2072789) (lf 2072789))) (node (node (lf 85771370446980) (lf 954868679756505152) (lf 85771370446980) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 7084387486198430908456) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167513) (lf 1004423674323501094) (lf 5839167513) (lf 5839167513)) (node (lf 2056431) (lf 8707854076080038838292) (lf 2056431) (lf 2056431))) (node (node (lf 31337759285257) (lf 95660598984720) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1117012562409111596) (lf 1515577) (lf 1515577)) (node (lf 942115) (lf 945864786217418822) (lf 942115) (lf 942115)) (node (lf 3211559) (lf 8707709977384637136946) (lf 3211559) (lf 3211559))) (node (node (lf 1564823) (lf 9150341748868272947224) (lf 1564823) (lf 1564823)) (node (lf 139100906021021) (lf 9298122900026426048596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925227) (lf 1062950674377408520) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 107213658357800) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580068) (lf 1134992876326191132) (lf 127554691580068) (lf 127554691580068)) (node (lf 50033618214931) (lf 1004410478975811604) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121032761) (lf 8707854071681992327180) (lf 8121032761) (lf 8121032761))) (node (node (lf 10035172900632860393480) (lf 117660831105102) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11289920813158002606098) (lf 9150548923247225389096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 1062954526829281322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657838145) (lf 8117396144929766834212) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 95663954444304) (lf 14698127515) (lf 14698127515)) (node (lf 16711622839) (lf 8043744282121173909550) (lf 16711622839) (lf 16711622839)) (node (lf 1597603) (lf 1044950575089516626) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 8707908139066776682552) (lf 3359035) (lf 3359035))) (node (node (lf 12953329817) (lf 7895990173451506008088) (lf 12953329817) (lf 12953329817)) (node (lf 4362575929) (lf 122605478772744) (lf 4362575929) (lf 4362575929)) (node (lf 13429788191944845590604) (lf 6051198665889813790732) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3449251))) (node (node (node (lf 13356032135) (lf 107215269134380) (lf 13356032135) (lf 13356032135)) (node (lf 1053944579064422562) (lf 1116978477548535836) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241820755) (lf 860285396368900132) (lf 6241820755) (lf 6241820755)) (node (lf 16846250171) (lf 6936741465019331723284) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187346) (lf 136350381572192) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12013838485) (lf 864793387331960876) (lf 12013838485) (lf 12013838485)) (node (lf 68725987057749) (lf 882810542673657912) (lf 68725987057749) (lf 68725987057749)) (node (lf 3178761) (lf 8560199067492894195748) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 6443073552) (lf 103914386186389) (lf 103914386186389)) (node (lf 136901614182553) (lf 1135009369000869946) (lf 136901614182553) (lf 136901614182553)) (node (lf 1876133) (lf 1062926485121237000) (lf 1876133) (lf 1876133)) (node (lf 3342661) (lf 8707854098070271393852) (lf 3342661) (lf 3342661))) (node (node (lf 11342749829) (lf 837753100017549336) (lf 11342749829) (lf 11342749829)) (node (lf 1613893) (lf 122609103093768) (lf 1613893) (lf 1613893)) (node (lf 16040911023) (lf 6272640659568023879692) (lf 16040911023) (lf 16040911023)) (lf 107214061027344))) (node (node (node (lf 13624270987) (lf 107214061436974) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 92364211585064) (lf 7315234853) (lf 7315234853)) (node (lf 14832804037) (lf 1062954526426628132) (lf 14832804037) (lf 14832804037)) (node (lf 141304224653533) (lf 7453331363877431509012) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7822122132367603810436) (lf 756690501989793808) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93694038668630720082395158) (lf 116553870311468) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 1044940129527726140) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 7231970447087142141994) (lf 3293461) (lf 3293461))) (node (node (lf 8117414157133615939732) (lf 702645109988229144) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311931) (lf 116554675683404) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 846767993437601800) (lf 1908841) (lf 1908841)) (node (lf 3227987) (lf 8560280150977884684358) (lf 3227987) (lf 3227987))) (node (node (lf 6715398561535624495238) (lf 963853888912998424) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1908935) (lf 1004400582834143244) (lf 1908935) (lf 1908935)) (node (lf 16846315731) (lf 7305712370893166362636) (lf 16846315731) (lf 16846315731)) (lf 878301993096364056))))))
set_option maxRecDepth 524288 in
private def p25191 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf4c206444787aa111a833c3d720e5418611a9066a0a70edc8304f9587ae3e52828c3d720a540ae285902a9ddf073c7775049876e412281fc3dd20a140961a7903ea02f169c812500b87b6402a7fec603202d3fde1ed8ffc9fb315347ec4ff3875e3fda7d5c3db1f553f361e88ff29f5f0eec7e644f189e23eba14ec3bb053909760e7825c84c3073c130425f839e097a25ec50909790fb61eb83ec88230f6c208440f87b6103a18bc3b9062d0c6e1dc831a863b0ee418e4377876e0dda1b8c3b706e10dbe1db836e840b07341024201839a0802103c1cd040d098e0e7826288b70f7422d445587ba11520ffc1cd03fd12662858498892f142c24b44958a16125218ac3b906290c661dc83189f530edc7d442cf83a20b3a132c1cf04c90fee1ec83fa88270f6c209441587b6105222cc3dd08b1124628584908927142c24943c5876a0f121e3c3b5078d0f0e1da83c2898b142426244c18a12130225fc509097d130e28484c2a0d30f64836434b869641a282ac55b2019114e1ee8452a07b073c81e453f8a7e41521d2c1bd07493f562858fd49faf0ee47eb45c9839a17223c0c0490f0141fe1e582050ae2100a83ec03d07cd41ee07187bfa03e0f9a39bc7bf0e6d41e62ed85eca0ef06f41e45075837e0f22839c55907d941c62e585cd0a8141be02f840285331ac414c81a4a0db017c2bd83faa0d702ec05c802887cf0f3c1f340a7802e14a40535069877218bc0858318a0cf072c2b89013001e0812832c1ab06fa04cc0ac5063835a1e840ac87078ea61c1a830c65706e1417e12c8370a0bb129c24e8abca0b712ac253849d142541662ec85d70a81415e1dc810b062927264e49057132a0c944c8505786620cac54c49c986660ca419789c8a03b158480e4a9d879e00f4070901f07cd274e54e89d29cb7396c5298a4d06f628f2825c6c3030a41342a04eef87b616e42a04e5ba0962bec1be8aea9bcb396c6f2814f1ddd4156298801d04090dce1db8372969f065409347298e961ca254ecb4f065a0c8c54e4b4f95560c9c5a7505380960fb24e9c9d3133e0c844f64fdf9fbe06ec0ca817ea0a3033422c504f859e00a412b814506e9114e284850b08a541362bc85750d610afe0e482bea0970e041c38b5aa093195c1b941858d86061222bc3dd08ad411e2ad80a6a08b1594029858500ce410e3d786e58f261b92820c1cd0ae2080281fc3b5037e0e8c1e34375876e0dd281ec5b90106098a150c3bb054140ee1da81bd078537de6fb8deb04da38726fbc28304d237da7d1c2811f4540e62a38584a06f177c2ee854087c70f3c1f15033838e01bc12a5031931223ec04589b29c7f04940908dc09c4b40c48198e25083238fa819d0312066105c71450358a8e0f9a819c41d206338dc71984231c4140be6c181211cb940b634e86930c8d40ae08684949eef107c20d8f76a05300e48115027831606540945025838e01cc12a50238a960fa23aec7930eb940867e880e08dff1e4c37f501f8ebe1c063a58700a03b012c05343cb8af60f2a1d2c3a50d8a0f2235cc6b90781406e2a685a3038e01bc7ec82530e461c4280cc3d90a160fea396c07304a504c63e0872c825b04b40c68130a02f034c22d430387620c0a80ac6e10ead404e2aa80a6a02300cc1f2500f8aaa403602180a6a01701ec20850098a0214340ab90078f2e1c0e3e48702a00b06fc801c10d025d078e32986510a81029e0e581e28147028c00880a6840707341014fab80f6104a1e5c1cd1f550d161da86c9068a0f2a800c3b507953ffe09a84b89ffb01ec20a4ffb8ea21e763cf879c9ff3010406480288687042c0df8343025d3fde327813706c93fd61db865f030b175c35841838306062c0c241db8a92076a7f9c56900aa0fda7f8c1d91fdf01947f6c7130dc31f0c3704feb83861c440ed4fe98cae1ac27f3c1c303b53f963da87149fc708a40ec4fe18446099c0ec4fd9838600dc7ec4fdf837604aa7eec09d02ba05a40d24fdb8eb21ed63de87b49fb30a2c0ee4fd78c72045c18c4fd58c72045c24a4fd381c63f4638b86fd8f721bf27e7c18f031a0a84352831a9f9b176c1504fcb9f9609fc13e8d5e9f97353c1428d7a9f9301e404e4fc587b63f122e4c571046e0c2c02d82048b8b172428885c49f8f168420e85c69f8b16e404184129f770bc4065c2eb1cd5032606580c903491c767dd871c853f0eec14f4fc38f5616123b4c10b067a049a3b2c7930ec91d863e087688d9f1b3c3b04fc18ec23eee3e087aa8ee71eec3b9478187ae3eea391c7c10e451cf608681a48dbb1b7439e46d78dae1e023d6c56507e91b4e36987ac8e671b5c3994fbf87fa38b238fc71f0f861cba3d9c7690f821eca7dec7c30e3d3eee2ae848507d90a6e1dd829a9f731c7c3e187249f6f1f0438e4fb58e621c9e3de87269f67159c2c246f78f361eec37b4fb18222045401441138226043c01441078212041c01443c9876a0f227d7c655027e13027d6c5bd011e10aa7d5c05f04093ea61cb81bd07913e9e39f87cd0f893e9613f827d04ce37da7d1c28504d63c227d0c4a9094e126c50a4f9f9c1602f46cd4f3b93f22e3c2518b869e633e7c79d84271e613e7e210841b1e7107660e181d89f3b073429782cd040d3e6e31f812513f13e6634d8693027a0dca7cbc05700b606927cac04507d93e4e1e7846f07c5) (q (ReplayFast.packedGroup 6 0x3140618c9901a632128a0c0e1226f04845e240d3876e0ee40698603059d40ce8198c28a263099c641503385e640cc1718c84a25f168c8988c82a0670bb481951198f6a1702819c27518b24464651854d191a44dc644821f03ae1c44391913f2232328c646913717ee40cc6419131225d44666469137076e0ed456f9135223144de13a8c59051209bc89b512f84ea31647ec87150f6a15342e18427225d44fe1db83b515be44ec88c427584ea0bd4614427585d6322413a82f1227b0efc646427581ae09d489d8c8305d632240cf83b703220eec1da8bc5024e047c4eb89bb049226a289dc3b7077644aa13ac2f104e90a362008c8e84eb32345fb827505d632241da8bc5077e02f44924275851a09d489b513995f60c8c56e51379946320c89ac3b70776423a899c06f013144c61db83bb0b3e16841328083192940ce1b185a320651bb63768714a25f1e046474c938b0a1594649512d80ce014c649c3fd192544ae03c825ca25303847e881daa24f159402983f6a24b00ec0708fd11fcd448e34d86a90c8d44862b29038a23f17c488ec0c70889446e651828b17ed44661b18c82a07f17dc81f51178e6a1d3288ac03f07c2444e84281d8a223073c0e6829ca21f1b2c1ac46018d8e16642f645fd8c0217f2886c64d0cd9442e01d81d4a14f02dc85351098d2a1a942f641878f3a1d2c28681870971441e0df83c2a20b019c7f68fe686cb04cc3268364a2071adc266850ca1f30d6c87c50878542421c34b8fa8a1230e341249090a2033b441108daaa1ff36f41108ee6a1fb153c1f350fb86a243e636490008f970e143e550f7899a2e2a760d0f7045e088476050f79b3a088c6b850f58c9a3f72089c11300520b1418c4ff980f2073c7fc50f39b3e048473c50f180860912877c32b0206189c18250ed850a09fc6ed50eb850a09fc6e750e99c1e09f476150e79dce09f47204b9b894a12ac5cd42ff8f321cdc17f50e5822e12627c4c4cd13153dae71287c11ed6109c7c440d1895a3cea067c0d1019e0692871c64d206929be27184e5099629ba870c0fb02f5437e1db813d0349437609e8374a1b7288c2668a1aa1b303c409450d780f203d62d78260817702ec0fd82a081d303a407a8028a1ab112424a50d38b6e098a84bc1ad212d4346325866ca19f1de43cd4ff38e7e3fca866c117092d432e05680ab16753f7635b8fdca19341ac15050c787ba0f6c25f477b8e161dea862c3412002430634a869721811f2e099864d0f96056a861c0411f9114863698520a18307d4150819d063542fe2248fd4a17b1b4c3ab50bb8d461a2285cc04520cd42961db90a4a16f1e2c3cb4367a10a0f9a09dc13306cd04e609c813b005142d6086849686cf0e141b350b38f161dda858c6950d3a1a22857c0990b8e42b637887b6a15718c435850a9880a429e2ea8432a14b196c1b985fd8bfa1ac2851c1bd21431b2c1e4509f8b0a42763698712a137197c1ba5099837604ba839c1a9212e0e14839509789ce1adc28650958d8a41d2849c69f06e9424609983678c9a0d9a847c5af04bd1cf6285873ca11b1e9c3a7508b81e204b2844c4492055421e14d82a10bba098a842c71b0ebd420e0ce81268c9f193c20284b8a10319842624359837e0d64800507f898a130c22484fca0e7193427386b70f2e1e9c335505f82160c62827c041013d1f2e33687078e0e1f2a825c18f033a04a281ac6b709c616f47eecfdd0a1940a62b882029ff73fec28650238266056a80dc07b014940460ad90070a1940262e790789fff176c14f44b78c9612da7f0c19d025d3f7633687a70f2d3f3e0de90009f2706fc8004f778c961ea24e9c5db05391d163a287a08cdf1e9c33747d1839a412a3e7c1d1209d0a661dd82988f9b01047ee47c9839a41fa3e3c1ad20111f0e1dd905e8f8310847bb47bd884e40a2329c0332069061632981848d7327244e943ad875a1ae23ddc3cf20451ee6145901a8f5b0f3c808472d8b4e1cb23d4c5031ffd1e7e0c88fce8f270f443d641db8386076a3c7c5491fc107560e181d484a3071c1284255838e0952129c1c704a51436280850c87e70f441f943f787a20fda182c3b1060907ce0e281f283df07140f741f1838a07c20f6c1c503d90c1e1d8830686030ec418042ff87620bfa0ebc1c303ad093e0e3824e83bb070c0ee42c183920b021e0c3ad07810f961e783e48ea700f47c943e1879e0f821f4c3cf07d111161ea844487eb0f441fa444387aa110a25ac503096912e628184b88867141c219470b8ea61c2a3a2c7530e8906263cf81888e0b1e7c382474b8f3e1e3a006c74b00191c6e3a5871a8de31d2c37846e78e961b9a36cc7930db11bbe3c986ee8f071e4c3c147798f761de23d3c7c90f8d1e2e3e4878a8ee31f243b847418f921d0236dc7cd0db51e263e687888eeb1f343ba473f8f9a1cfa39ac7cd0e691d263dc87488e771ee439d476b8f7a1daa376c7bd0dd91cae3e1872a8f471f043d146cd8f821b323bec7c10ef91a463e786908f4b1f4434845218f4a14823d1c7a30a411c3e3d485208e1b1e9c29041898e1a0622385c70f03111c2638581888db71c240c4400d8db6003236cc6d900191b5636a800c8da31b4400646cd8d9a0032836c04909020fb21b2c3af06c90d9e1d78366896f140c25b44318a0e10c2217c507085d10d62838434881b) (ReplayFast.packedGroup 6 0x12b45c2458f8f0230d223dc0af1912067c1db869b07721aa41dd83b50b1e100424b8ccd0d4607fc1008c8d009e006400d852d0a5e158c3238265059e1ae46548cc119c62f3c23c8ce9194617c41e8845d07ee1d9c3b186d70f2630d423d911d19d11e4e0e383b7077600bc0618121001a276c12589be8d4702bc2c78401199a1aa4644819f092e1e04691879308f211fc3518be10c36122c5f28c8317ba12cc5088ba71a5f12b45d247938b1e1e04200861b0412333422e847908fe1a8c819802f00a6048403386df0d9e1df43c98d3f0916031468dc3f70a3611123c9c5650f260fdc2458c831a7634bc68d840509422862819c05304123144624856509160fdc3b386cf0e361eac2c3863f186a08cc6688c24a03715247fbd09f03b5348e22e80af19121a6c3548d2717b231040178d230c0e191c5e4823318d9348e644847f1a461a8c090802f08ba346c31f8ce30466183c5e48c6c9a37286c2658a1e99a300c40ed4ccd833e0644659c0f7025132be00c80a09947338c2458ce899431294256896892d725ac47d84a312dd32767f681d8991b0ee41da8c8c993331441148231184a0bac61a4c9580a6159403386df0d9e0fdc24584791891324e03386e30dfa0382477c8ef064a23ca647c6e10e26076a646c61b06c130360908066979308a41db83b902422ee466482cf018244a25dcc0c322511b6638c86ff024203822c7cc89076e0ee41dd905107da003c00880130056012402281ff040e0824296852f0ac6163c13284130db11e0e3c187188db30edc1dc82cf033e1aa45dc86d907a601c46478bc9181a349c6578c6d199215240e385a704e2076424b871108ae1e8c2f88d1e97930f4c1db83b9059e067c3548bc117922fa45e581c30b4e09c42a4849703b2115c3888c8d17c1323e1e983b707720b3c0cf86a918a230946168c310a92070c2d38271092e076422b8711189232362f887a2981b014c1db83b9059e303462e8c5f038e030c36681210dbe019a606c053076e0ee416781c3181a1b3c36683f7018a030c244845719a1303636f871100ca023c88546d9988a346c6598bdd18e233341e881c704e201bc02980c30db2442a5dccc1d17de30345fe8c1117722fcc5fd83d10392030c029807303b61b6636c87188d471a8c0cc847908fe1302644c3b9077632162bd805f040d320e1dc83bb18b3103c2088c298a5a2fde00c820696e316b47fb40b38032027a057c0b318522dc40574bc5808205d480d4bb5824a019a5b8c2ed05e644f4644439386ce0772126c4bb1fed02ce12680b3072509d603985a7081902ce8a1913704ea316401d80b30e321bfc06d86e5049a11bc64788ad17ee053c64682e919122f14112912c851b17bc160424d84ea316401d914301661c6437f914081672f1413a8c59051a088488540af84ea31640598ca10a920a34819803b2286077438c86ff015e32341748c89049a291609180e0849b40cc1c980af191a093444fc179076e0ed434283a8849b093464780af191a09d462c80b31942152414690330076077438986d305d23224113863f192509365fb8a45190602bc646827518b202cc6508549051a40cc01d81dd0e2a1ed438c86ef076e0eec1da8acb15be093444f8ca316e2109420d8c9d192a1a1c2d68b738aae173a5b8c27518b202cc6508549051a40cc01d81dd0e321bbc38a87b5015e32345228c83076e0ed456f83bb1596093444f8ca32266053434183a8913f0edc1da84270b8e227c8994a45815e323413a8c59016632842a4828d206600ec0ee87150f6a1c6437783b707760ed489a825f04ba328c2cf806d084e02642e3889f829a19941d440af876a40cc06b819103320de4057817b17ee053c1468a34815f02bc642828d227d02be0598ca104ea31641db83b505ae034c6448c99044e2914057889e948b09d462c80b319420b5c64483790a920a34819803b03ba1c6437f914301ae06440cc83b9076a2fdc0bd814f148a036c195912314a502be13a8c59016632842a4828d206600ec0ee87190dfe450c05780e308d2119c64788ad193902be13a8c59016632842a4828d206600ec0ee871902a60e1464e80af08d2323c456c55d228d227e11e8a9e87570e1456f428d84ea0a3462c40b384ea3164059828da26209d462c913b226a446a059c0b304ea31642a7828c872711b464e40b384ea3164819803b076a077438c87170e92154c8a280af229202cc1c98c8d074e28d2059c45d04ea316401d81dd0e2a1ed40598c8d029e2fdc7ca846f191d02ce34186851946327489784e90b8d02be37f914304ea316401d81c3176a0edc1d583b907760ed407080e3034e02cc5b98b57165e2d3444f86150266040c5b880af21dd02ce37f827518b200ec8a180e301c2069c0e18bb5076e0eac1dc83bb076a186c30f8b77115a2d745a88b3721de04cc08180af8e72062405980af0db1451633291452293154c13a8c59206600ec0ee87170e761c6437f914308ba11bc647913701b63e548a4514b8bee188a8a4cbf708ba154c819827518b203640a78c8d05d232242318c990bee188c31e8337044a2f128a2c55304ea3164819803b03ba1c643ae86ff22860384071914522922fdc0a78c8d05d2048c644514984ea31640ee87190eba451c1f38c8ea28f11fc7ca5145a06609d462c803b193a13ac1f4828ca287))) (q (ReplayFast.packedGroup 6 0x93e137828917f644d4610400b859e034c005824e851b44ec655424f987a00ec662804905ee093c1468d170a9a0a2469387110e261c8c3698763195626fc29285350c46082c31e86451f66344a3b1c04906c6168c1488250851b16042ab8cab04de0d8c0618049076e0eec105829122162a34388835502620a34311424f987a01241db819103320eec332824f1a2e16043408cab1a1e05fc1b1815305222902127c03b0a9a0a2469387150f6a093c65589bf0b3e1702127c5a30b81002e01f854f1a4e1c643ae800b048230c2005c03f0a9e349c38a87b50e2204c4391899108de002c137913b1859002e0058c2d0ec616044df8c4518aa167c20c85c280170d8c5248251049e147400582c094930a440244a338b5a173a4c8c54f1f350b3e0698c6917e60b3c4c88a33184a0bb46314a3398ce317c519814d007a030c23780e30df21bf4098875b227631741b182c10a260f9a519c46f18ce0edc1da913b18ba0d8c5198a9b0c3e29241c38b5695370edc1da8a9b149e0e245234a9b876e0ed41c3838d16b928ce1db83b515ca28cc56f861f15330e2c576499181a631a416782e918c50b3e167899118be012417d8c67063e01240f283b9076a084c1df823b153126461798bc8859f317c1678991024a2f024c8cc2500920bec18f804903ca0ee411d8213132203dc54d42cf81ae317c02482fb063e07940cf819107722f04093823b0426047c4c841d783de146c15f40d381a6075c16782e118d22fcc63a82e305ae0b746128c6318ce34ec234913b18ba31c402483b707760ed414883bf16562cbc52183850c3e2cda638cc25189300f40a6907a982b047c54e4a459f6e07c228ac04907760ed452242cf83ae034c1db83b9182a17e416782e105c6030463a8515184929161348c488a2b11a401e854b0a26145402481c505ae0b845f98c7f18c6160462e8a450df21df422384b116e231c403986cd00a22f0260ac2e118d1075e069804903ae153c2a68c091a16345c16b82dd05c6160466f8cf5187a32ac106803b1a7609bc88587190dfe2fa62318a4483af034c02482e303ae00fc64a8c1517de11a416b8be918013f1e01f8d279a4e3f9a64acc951f57007c00980a09f37349c6414f3b87d234fe7ed85c29a77030464a4d27841601220ebc1d71a263024024820b077644ec65582670522166c53a4c4985220efc56549bf876e0eec4df4be9841a272a0ebc2e303ae034c5f48c4908c200fc024821103b70d9c0ed4be983ae00fc024821103b60b6e38c875d048311bc1f341d798120124108824103b6075c01d8c3d22760b6c5f449c9852232aa2c0c3b7077616bc4df4241809208442b387130da616042bf81d3009207940cf819107720ed417182d70482049c4e48cde9a470a2c0ec4d1f89661032674c01f059d338e0eb8fe50b85333604c84db1f8d33265fd8763182133062b2858299473fb48854793818a0382057c7931fcd01260578ca300912f6601f8bd899470ee41dd859b208132660928bbc992b0edc1dc85f9059d323e01f836703b1320e01f89ca93b300b44ec4c7b86560cc456a4c6d8a5a173a628c3b707720eec614c25f18520972384c7370e11310653a82ad14f52fa6655826f19e9012605780491912100a5f0c5ad1f552f660198bc0979f155c3408622979311bc6124bbd80a6019a5a9c03b023e089488249d9817a01924e5c3671fcd26fe03c8264900701bc04a47938e321d741f24763876e0eec351c5b901060992024c55d009111ee3c781d5a13a160a024c0af08f6075435186a91912067c24b83b907760fb400780130092081c5de8bd90a5e115c5f0848b08c62dea351c793015e0ee41dd880303fe10040ea847b0ec61a8a068cbdd170a03444f946a38d5232240cf84970d460d5479d48038802075423d80af009e1e4c3518763137e1a8c6448bd917d215941048233178215242c287ab0d9e11e440183f68ec711ec0ea80af0f2632245ec86a9033e125c3b1847913e6200e2458be08ec712943b146a397d21a6c1dc86a9076a191c5e7863f1005163e5ee86a313e5075623d80af03aa163a4dfc3b9077607fc646800f07d9200e4fc89bf16a507563c084010f260754828847919121a6c1dc86a9076a200c09089e5139627644cb823319462f243238f9b1a4d2f262458d3f0c363e6a4ecc2090642323465141d5880232244ec81d501a6200c0908bc90916310469f822918e92f260698d2718da347c23185f91791310606980530916019c69f8c8f18e9200e624848b188107564ec880303a92766018802f1849200e200879319120ee41dd83b5041232640ff8121001e27944e583ed0642323423c8ca283ab322420087931906122c24481d518a230942b28549100612947fb4803992a411424e89f083ab014c1e883b7077604844ec89bd1006019c3708713198231ec66b80c303aa1b44124806d04ba32ea660c1db18ea17dc23c845700260fb2641c69b0d52349c6208c6d199200bc09082291772265c24e89f9186b0d543234be58d9a3faa5eec4891e76128425289f6937f0c8c1958b6c8b1f163c3c9c19f032204a40248ccd07d9163e1dc847b0d5202bc644819f092e0eec4f98121024a163c4df83ed16f6003c255879303fd26fe35480af1912067c24b858f13e632343b1879386aa2e1a3b1c6a9015e32240cf84970d47) (q (ReplayFast.packedGroup 6 0x13d427d845d029a258c23f848308ea34546298d41007a1d4c062896892c714244e784390cca13d44ae8963179634d430d897f8a1225fc2028a0e92c7273c28484390cca13d44ae89631a9510e64e7895d130a352c21c89f112c7258c68a84731a82287624583fd1a5127c621c895d13f6184c5ee4439930a273c4ae8509140a27d44f88439184128166a589631a2a280c69a8421115a307a501c5090822103c008852507d9258e4b184191a69280621a868d8d1a14324e8c0b1016a1b324c2c509179634d44c28a1d140a10144fd49858d02273a4bfca010942280a4bec50912fa2614202897e939f351428489d113aa273c0c9819b17e60bb40bf4bf385d2273a572c50b0a122fca50cc42507d1283e50c84a1143527764c389dd130927464e78d450326066c507868305da05fc4e84a0f8d421a64174868893d303ec0bf49dd899625f24e7cd450a12273c4e889d595ca275450c84e71439275626784db14412746284861f0c1a114c6a0845f1412282c2678980939f33c46a286a103421a640c9819b0d4e14244e78d01078e06040bf80fb05c62fe418c83731a8227443448b711a6a117c2598a0893a314244e889e913ba0dfc50e49cf83421a9c28483a705ba0e8418c89d11432273c4f48a1d064a137c50d861b1411274628489d5144227ac4e884d3064a282c30d8a1e93ab133426489ef13aa283c192861b21b52e564b18d3492d3407c06e495d9806068428581930a1225744b48b95174a2e142028d352016103c2088963183e14940088d15011a0fb486c8a6892d3300c285850912d22e0c60c8c2d16f603c452c84cf09063512616c45d17f2350423087811a2930660d08193025125a60d08193025225a46a284cb185925a63c08d1512c634d420d8c1f12cf05d405149638a12402c5e58c1f084e352a4aec1a10a16064c284896912ba258c60c8966985b142c2848ba509ba13945cc80f114cd30962348c2197fa350260cc405099634d46a2900b081e2f2c60f85251a96109c68a906d0251300e60c8c1f18062faa60cc50b13fe1424508900b13e6101469a4c038a1602f447b4bff805a02f413e8c9d00d52d5e60f8bff16ae18fc1768c02980f14d42e74bef852207c25abcbff18322fbc60f854716ae1ebc3ae8c0707cd306622e846117f2305a5f7cc1f05ea2fba603c03f05ea2fd25ffcbf1007a307c2a3846f07ce1d7c3808bff0d32064c0cd86a70a12306432382e90c2a186c0718c0702f613e40a98c1a98332fc401e854708de0f9c3ab86d30ebe1c6c3808c1916ae08b46018bff007a1a840cd82e905d60b5c0718c0717ea0dcc0a982bd18360e341c0868116d130665f8803d0a8e11bc1f3875f0e361c045ff86a10a16066c31f8c0305d20bac16b80e101c6301c5fa8373095a129415e838116c12ffe2858509018203140618c1717fe180c22d4c018d0213d25fcc50b0a122fe25fec5f708a52fee0bd84f697f3033422a4bf387ba3ff25f7c22317e92f96607906917f12f2e2848bc98b5a103a5e0c5090d0e13d25abc5470a16448460790691f662fe25a8cb09160a13345814b4d8cc205241ba4b4b87160e144eb4b2b8b42152c79d4b29837e0d748004aed839a072c11e439d873a4122572c9851f12261a56fc6c70c8d2b663618fe8953742f42c14a498a8e18fc10d8584948308bc2c1496b994225aa4e6c05503e1272e1848206939301c420f8d1e937f1df437c489f886e131c44f49918caa12f244fc4bd0966107c5be47638b5e173a3a4c5ad08251cc62dc84148e4f13d409f84fc8e3f08a4668470f8aca014c1fa46d9861208122c0c5650b090d9e36c8fe6857740847ec42518e0203820f7c63921c907a610581d883af00fc87e400b83ae002c16781e90a9e3f1a0f4c54f007e11741b341d780160b3c0698049198a302461e81d705f6337c1748cc5009230f40eb80c3007633d40f48d270a22144c2a68d170b0232ac137836322160b040f387310e4e09420f4ccc5187a030c01d845d0e321bfc070812117a9075e024820b0076030c024870f03ad002e00581e90575075e0eb87111fce144c28782bf0e3e07ba0ebcfb70262075a387d13b13910aee60480d3057633121c8ca4919550aee89d8cab187a01240cf819107720eec1748cdf02560bec0918291136d07a600582cf01a601240cf8191077207a45fe8bef05d2300417d812b08de048c4e6424b883230820f4c1e908d607a4237889f189907a60f4913b194a092c1748ca8849701241dc83bb076a0bec5948b4d054a2b620f4c54f007e01240f48bcb041e272a0f4c267072201241db83bb15ca2b3c15d824b0a9e00fc1e781c503ce07a45f24391876e0ee41dd8b4b1652092456c42db87d21d7c38d81dc83d7031c0f542bd807e0772132c54f049f00fc1c941eb8be2111a005c2cf001633d461c803f0a9e0b6c693400b859e034c024800b18122ff45f7803f0a9e030c12781dd0e221c6438b87150e261c6c09886ff0eba1d243da86d305ee07ac160851b0bde099461082bd0c7a191460e821120710af62ab8bcf0c46306433281530721099639187631992106423783e883d7030c0f5846f01c507ae1b18cc917f6030c1e783b907760ed40a9838506fa30641328c210d022d4459b82bd03d5099620c85a10b8d07ae02481c5076e0eec0f581e90e1e1b342cf806d04c9) (ReplayFast.packedGroup 6 0x3492027c25103d614743c0876d0302344420d803904a2151c5fe8d3d00e20f4c285850907262dec5be8b7911620fa421e843f08161d5436687a3009e0fc436b439397fa118469e41818eda1a840c085470f1e11ac1c942bd8a12135415e4393883e2ff404383930dd2350a3c7c465113d060620f8bfd010e1a840c9819b0a123434259889f1712137c2708b8d14b606043418d1916060bd41458c6a8edb2ff40438d311a66342421284650eda34e4374c193033614245be8b7f099a133c5c086e914ad1db65fe8d311a6634242328425172a2bfa374c683030114765fe80870326066c2848c4f188e05f462584b30a3a117c531451d988e313c5fe8c4b0966107c350889f0a120af62708b8883d7021c128819303360af46278c4702fa1474038841f08ba1ba43be878f184e152401b876d0e321bbc3ae809907d2055461f8c3b08f20b7462581eb18651e3e30d82f105d630ec61b81550c7e28f2374c61b00e2107c28486e90e221db461382f105d630ec61b8155013200e461f8479189612cc31f8a6c8edb152401b81dc8a3b0af428e828118751476178827d184d07ae25981ea872710a401c83e90eaa1d7c3ac87610de21ed450e42bd84a21174242847d057a0e4c03781c70a3a34f46998d1107aa169c2a3803908360fa43aa875f0efa0b8c66a80c70be2111400687a30916013c36bc5632032349228ec25108ba121423e82bd072601bc0e386d71a6234242a38039084a0fa43aa875f0efa1db428e878f05c6333a3c7c47d1a620f5422e850b018e1114006848b1a3a41a464b805117bd1db63be83d500de071c1718ccf018e17c4222800d0f46122c02785632032347236bc5a70eda343425986d68edb169c20f854700720fa43aa875f0ec21c6c4e482f50f1e31da1c9ccad196a32dc65c8547007212cc60187550efa07ac1718ca6857b11f4242845d0726286415e8d0d1a12344425985a10daf27243b686d703d60b8c66342bd84a22e6415e8b9b85ea31e215ec3cf0f7a0a2c15e4b99879e1ef43ac87b50ebe1bc43aa8761084e00e41288545143a2e5417a8c73044644525cac28b05ea31ca50ec0710b4227242068a1d05160bd463b4a1d80e2333250cc2511a72351c6a18d19083612cc2a3803907d21d543be81eb05c6336a1c9c47d090a1174128839305ea31ac63c8c7718e6151c01c8a190f6f12cc3aa877d03d60b8c63043938aae09443bf845d090a11f43db80870a16064c0cd850903020e4c6868d091a2233dc259815514ce186c50e4393806e15241c942bd8a920af23dbc0370a920a1c3db8cf719fa33ec67c84b314321d543be81eb05c6330a3dbc5570eff1a0c3b1476b8a12402a128c7b704a21dac6a284830efd0fce367877d088a110c28d840507e51eee34084fa8ed71dac68a8b950f761d7c38d8b9b05ea31f401f8b98973709445ca87bb0ebe1c04263876b1a2a1edc22e850b0a12314c243803d02460f747fe8cf119b2030c1748d0102a6038a5ccc76b1a2a153c3db82510236068434c81930d4e0bcc17182ed0c363f9c67883c70632082435c47bb8ed634543db845d07c61d4c3dd4b958ed6345420b8b94947f28fc2858b9d09462e8a51fc50b140b12b45cd4963915a064c0cd85090f022fea3dbc7b71a2a1dae3b5878118a51dae3b5825092bb1a1427a47b797fa350423087b68f7700fc62982f518f91ede128877f0d4e1a643db850b04a22e6c5d182ed0c8d1ede128850b0a12128c5cc87b7173e133427a8d448f6f0944251850b095a18545ce477f98a61dae0908bea8dab1b5c36a445588aa114c00d852f203110e62858509094a34ba128c2511a8225746a287b71a6a12cc6188d1508ca308421c81eb19b2258c1718c52887310642d0877f0dae1dac3ad840d00061eea128c95d1a8a30843db8d351862345420c850b0a120f747fe8cd90872314c01e8471018609443dd4439947e10e24aec4390342064c0948bf318421edc69a8c311a2a10644ae850909ee05345028c1f02ea314c01e8c2517fa1eec5be8d410ebe10fc38080dc940b142427b84f5184230c468a854b0f6e34d42d085bb00e200e41428a04987311e45fe4c31887206840c987810251308621c81a1032604a45f98c20985b148c6364c219842352c3db8d3512ba14246008d450966117c2458d2907fa30b2600c509180130b65be84171a2927c634089f0983315648364c0388360fa25f9c0f708712f0604381930336142427b8bc102f528fe07b8bf8943b142453584a114d90af684282bc8f6f1edc6a08a0f8a161424208840f003e14d422d425184a21d7a3dbc5090f6e402c60f47b792c6314c17a87b693e3120c50747b78e6232f4037843912c6314c5e58d4b0b46142463e854d051600dc3db80f713e2287427b8a058cca352c0a68a05215d28766a5828b13e203dc507c50909e927c66808d4b010e1a8434c81930336351434481810cce055451f47b792c6314c5e58d4b0a121edc21484271a8a34540bb848109ed1ede21c896318a603bc3db49858d321a9c32347b79796352c145854d0e6232f42d189850de21edc2e147318a12020c3984985806e2f2c6a5828b12ba200c4c28a1d1a2926161ea8509130a11742328d45139f1a1427c498580de168c01b828b0a9a1ef43aa875f0e461c6c12982ab03b1258e06b8c19087310e433289cf0a12)))) (q (q (ReplayFast.packedGroup 6 0x102c02581ea881702641b3857f0902157c26a83f112c60f5445881db07da07ae21f86530eaa1d7c38083d50ac622c401780d703d60684285819309fe14240948121140e282c4fe8a091016037421e848d13a21e8c09a81ad0816174c28e43f18a16142422a43678a160fc204cc57f06ce07cc2bf809886cf135445882290ac600c42a48366887f142c21f489f8aba3e522b1c0c50186227c4b186030ac5135622e846309a9227e28585090182031422d896282e705cc8274733818a2fa236bc4691805158e28589ce89ab2ff44b141eb8a162edc8348bb283b707ac2b285670a1e158c285850903b6258c44f8bfd08f217dc36b84d508b6030400d8a9d203204845ed47178dc21bea1f0c03b01c1076e0f581db0aca159c28782eb05da0f8436b803b018a1ccc07086fd0e2e3f9c11488b08e670484458445f8c2613ea0f5c5650ace11745fe81eb12c6118426a41eb88ba15942b3857f17fa258c231845f009e07ac456873283b715942b3857f130a013c3998a1912c6076c22f846103d622b426a41db8ace15943db857f130a12041f082270a4218fc35386990c8e143c0ed84d50342064c2428a3f025e28320edc03f03b528662bf8985113e14824c2c5670aca1edc31f86a70afe1a6432381a10a16064c28480d7024604ac40d8985018a030c4b18ffd139f332c8348c86930b06840c980d7025615942b387b702461a9c2bf86990c8e18fc50f850b142a126c2848a1b0a1e2a7426a8bdd09960fa40f549638a16326c8348d209163142c5ed9069178d1ede2858ce520d2322a399c50b17c91cbe7db86de88cb08441148bc6887714d429385ce87c3142c21d41f38a42120402782510a12227c0f98c7717ea2dc43c089f118e631ac63c8547082e11943db83e089f301e413042bf8dce1d9a0f9c1f30a420bb44c241f392c613e4386852104a21e042a4889f09aa343464882ed19c20b8c66385f1018e0bec15f872f0e663ef438b81f300023f9a27cc521113e258c27c87811a1913e6285906912c622c4290804f09f21e0467087811a0a14245b88d0904a227c468884b30a16142431f848b174d258e38682510a92148444f804f0a1200fc5ab8fe716e21c643ae83e507ce27c42308d3d082e34c2458c2ed0a41227e23e8bf88ef72d5c605470d84460942290c481009e09445f88c270a42315c2a4877b187e00fc44f87570da61c3244fc50916e2311c1f283e7082e11746008c4e8ef714245b88c470a921b5c0d0850b032642e44568479189e312c25983fd177e04a4621822900a6122c1fb8a110d9e10e47e1470d8a921b5c11185828a4314842d085a3188e1cc4617452184a21204613852118962ff40e2847908ba30fc627842304fe152469f83e08a431204613804f17e209442908c3f115a313c3b58c47083a12cc28585091706122c1fe8c428a431424290900b188d14862a4803f08320f943af871b044609fc0ec44818f7a0944240877b0a42315c4568c3f0a8e071462586d70a12402c62385a108320f541708c33039217c4386875d0f5a2efa290c8ad187e151c0e28c4b07aa157c36b90550d020b8410485cf1866167c0e485f10a42160a3dec4810ef605d4284848309ed1dee02782f517e1120617a8481009e2fc46278c570a12402c623841d0d421a640c9819b05e20bac0bf8c3b0d120f1c3338b5116de0e1c5304481809e094435086990326066c28482f517e2313c0218b71188e0b8417882eb18660dcc0bf8c3b186e0f1c052848100f2312c61784b306c609a457344f98f02302a240cbfd0c3618fc72d41c588ea2ff2027c04f1796026635586990bd9013e1288509009e07144588549006e27c413e89c90e321bbc24084f91a721ef427b8071029a02644b1877a8f7b142444f44f984a2152401b827d139213e43de44818e321d7422e848107ce342468c84f988421684038848309f1272601b854904fa088c0ec495d8ac24142458c04f038a22c44f882f5190122c635586990b7617b244fc17709ed13e628487190e2a1bbc3da80990b8e053433284f88f7b1ba424184531a621c643ae87bd12c634223dec3d508c21ef23ddc56700a208740f8477b883634623b6c5491fc51d662a481d88dd305dc2848483139d16fe2d7826288a711dc5fc443b8ace15941f8cc5b20d231ba0e2c04f038a0fc41f4c50908fe25744b141c5988607141fe8c3e838b013c623876d0a16310c8348c2b038a0f4c12886d7010e064c0cd85090a8e00e420d83e907ca1d745e08c570b4216fc38686650bde13e4229817b189610ec3bd43e984a2311c20d80390a8e013c22e83e90dd219942df868118ad16fe3ac87b50836151c2d085be8dd3013c043819303361424374817b09f51ba6623841b007209442a3845d07d21d5c3698c430a1641a461586d70dd11dee62382510a16310c8348c2b0dae106c01c854707d21d5c36986e98b06086c10886e88edb064c0cd80870eda05ec3bd8c3f04a22efc20d80390a8e142c621906918561b5c10e878f95360f923bdc50908fe25723b6c5090eda30fc23f84f68edb094403885090a8e00e420d83e50eaa1d8420685a10f76315a374cc3705ca309a36bc50b0ace15946159069188514763bd843289ab142c2b38565087f32448348d0487e30fbc20143938a1614245d38b97080a2e1a0f5c50b0ace15940c0cc9f20d2) (q (ReplayFast.packedGroup 6 0x336e1108e5299b30e848514a8d951a23a448a89111992438a546c2a7036e2a348718a90952f2a5c153891c99a724c41558ad099a323ac15589a2999f2a2449982ab15a533361a78f929997418c2864cc9836606bc48c4cc789462afa15fc053224e0afc0324cc39986373c1338de8998709f41358ea88ecb1d944e64cbd83ea0cec11e4ca985860e72653ced7044236c2652c10313e91b4603286e10da132860d683812045316e35f8c5a99370ba41224c9780a632565d38cc0992312a42568b148cdf19bc3a74c8b9e62383c70184191c0d321e6de8db708423572640c0310cbe014c7f74c7d822e0c6a522ca450e2131d61a6824498e331340514803807e200a636d1190e291bde37b80be939b15a44e64c638376028a5f4cbe917c9317e7c58e4108363de262ec1ab07160eb24fdc78b0e9d200e88989fa8ddb00dc40186ed03b1316e7fd83c098ab1e2409b4c5380760762626c3a120ed312e5438c47931a12b45444c4583c20912619c05b040930c66188d9d042e35f2618c22f042a3bb25ffc22b042635aa5fccbf917fd2f7603b8bdc985f01ec0504c25984a3b62615ced91bba106c7704c25850a374a610c14906ed025e04b8ee11db2105c7724c1f80be080a60acd6b042e35e2601d01500d52f1e02d8bc697ff3ac41358ddc8e3b159c3dd871d0b052fee1368d6c97f30a141368dca97731af40d88bb88b9317240d24bf386d20c72059c00f01652fae4d884a1135d2fa625684a516312f964d98b2309462c6a5eec16301392f6e20c87ac83e33ee40f847658e421d947e64bc7861608125e0c4ad15a12ee6877911707812ede19289a497671b3c1fb4baba00206f4051472d8e461cb25d3d04300c905e60bc80a2973f085c05e872e813712b45924097812e3b5420e8ed2812f10642118edc8007026c0018096972f00cc5cb4b9991d612b44984b9780ca40543d64b95827a0dca5c3c4ad12652e1653d8a8b06fe29e25c1ce15083238425bdcb7b1da610846e94b7b884e10646eb4b79883638725b8c07901412d5e5848ae106fe2bba397c03300a21eec397806496a32d4414182811bb92d466e882851da12cae556838d14512ca60c583729607153467142bb806e0aea573c54718291b5e01e86d695b308845ff4a6d88322caa520c545148129a601d8bb8907b43b487347d7907a1f5a4b1d05b12c50b6e2a782da880f133c2034a67806e348a531c03b1fcd29662a3907c94930edc56c4a1b8ace2922327c0b7215104de09b864e93f7153c50d47c384f227ea3b6c6cb2001115622e84548cbf00c43b642bd89d20af21b2c38506c9194e32f87c2879f0f3c329472d838e1cb23dec0d70f7911f623e903e947f1b1481244f18a1213c250ec34d0751286e01f83e4907b0aac153883c908b21141528a19855220f2422c845054621723ebc7d705461f62504c5470f5927fe2a7847105b527f6760821f045a35e24fdc06f0b46094a4fbc4bb082915b631c90cc8ad715ac2b686b093a313bc4e849f58c4e0c0a4f9c07900ea0a7a21ac50d219e10d24e8c44913a1277600f801302de027a4e8c13f0981273e0dd90d880b301640d2498584563b0246fc2d505a205fa408c1cd07b215ec0f1480f901e20442a0458f8c7a163a469c8d30946237a4c1c983084610647aa49839e8e10747a1497f835e06cc4b749639f42287c7d0849f17550b6e01f82da901701e4131470f8d922ca222ac46308de2ff46864407826a06b40ad43938d9e1e8c203870e83d7115461c81eb07260fa469e439383d602641c9845503b615fc24581a10a16064c0cd83e90f0214840be8963101604a45f381211305258e29081a10a16064c0948be7024227ca405cc1b006a02345f3805302420fdc15f80628ba7048450941eb81320e4c22a850b0326066c28484c703d6122c3c0817d081610e45c284d9174910e6285850909ca133c5c1440b8a16142452c8a67099629a20f5c4c70726115461c8193033615fc60b804f01ae05f406b81510342064c284812903d62f8a1c9c57f08aa157461c8099115a1e042e983930872148402283ed0342064c284812917c6048420589f517ba27dc30984cd13f5102e2bf8455013230e445687810a420e4c5f1802f0242064c0d081290ba610e43b58d310d321a9c4bf863d0c8e0bac63b840b0a92411221cc5210342142c0c98509025210e45f143938aba30e445687810ba6148402283ed0ed6122c3c081a10a16064c284812907262f7c21cc12113e628442658a128727142c28484b3174a2e0c50884e308722ea430983928ba714843b581a10a16064c2848d3d1a66122c0948be7024227cc508840513fd158e3be84448a87122c88f44ff818a030c66944d5956a128455b445581320fbc1f8443d80763f4c7f3440b844631da0f5c12113b9026604c836703d6151c21f804b0a860fb40f58547087e15fc04c83670902035c45881a10a16064c23f81290302048423f80d7087907ae04c8367081607ac458857f0902035c0d0850b032611fc094812108aa41a4692843d8326066c284843c88ab22c42bf809906ce12040f5840b0242035c0c981a1025211fc0cd8509193e10f6178861f02fe2752205c43f03d61174458857f01320d9c240856302422a720f5c09906ce25740f583f18afe100a0f5c57f01320d9c24088b103b60fc44b183d509aa) (ReplayFast.packedGroup 6 0x2d641c28b74819b033407f444f898a130c22784fc92a71594520494f80623fc24a6c54d16a525060dc81ad036625ea49fc9eb034e294249ec54b172d23c6356869f0d561a5c47849098b62104a3efc07700ea06920d7c5db0fbe06bc34b8ccd14fd241e5c38d7a8b6716cc13048f589ca2aba478d04d040d041e0838ee500511f7e4298697035e0d642ed89470fbe23c469d8907056623d2483c4a7165d23f607783531fbd23d6253893c91e324fc15985928fbf176c42982a50b26214c15382a50bb202ac2eb87e30fca150435284a712a6289c3e5c4a112a91d0e2508a068d23007c07f41af8bb6214c34b81af086a1a4415382a311d234a434881af10a60a9c2ed843511fa336447388f9035e214c34882a711f602ac2ed84350f9623d22e8c4e7212217443a182850e0a32823e5c4e70d6a16f42e88c9111e11a462ed81af138623b4429843501560ac44c786910d2e34a2348c1b70d2e27143488977151e26f2348c08b09ce425c3cb8703194232444dc443598820a9c15989ba835f02ac3ef85db129a1a4442981af054e10d44b945d1871a42447d3910c886b25bc35b897f0d2e258427185bd0a1a1e5c3d3843512123ea4851894f06f2443221ac9610b7a25bc27186b712fe02443e58c91129d06be2ed87df129a1a444298a951282176c5a385db16921adc59d81af2196214c2e88b3909c616f4047850d086a1e5c1f78771085a0f7c483494d90a6251c4a682a7054a12b44ab494d90a6251c4a684ad127d253642982b31666214c2568946920f166c20147df8bb6214c0558907129a1f7c159896492e312b42c9496590f221ec76e47df929a176c05587dd0fbe3b724a6c853120e02ac15382a50fc61f9476e4947928e25041598b34928f0a9c1528958920f176c42986970d2234a454a46918d22214c59e82a705461a5c2568d2912311d061a683c48d232cf42ed84ad10a60a9c15183b301561a5c2e886a512e21fb43f5896512321ad482c8507189a0d346488907200225340c690910c9a34543a089470c4e1a42798ce4304da395259ec5db015612b443e887f20b212ac3078b3c968312945a04df7813a330a697c27f04fa371a689c0431f9130d661a828304d23bf261acef904da3cba5cacfa31bed2b3e87590e8954f09fc1338e6085970e6c1658b94910f1284553486d90020cac443485390da214c2cc86970d4a30d2429c86d0b2e1a5c352864710da17642eb85db01562b3c3048852959f0d44436485390a634ba436cd13159e34ec4364d139a26176c53f4a97952e249a776c6810b9d2b3e2ed8d131d82344c2ed8acf094e243a772c0e7024d214e4298541108a2142429c853055220fa667c33d199d248656382ad12412b3e2ed8ace9a27344c4364d0f9a1e2b32770caf115de101457b4acf95e62b3c156892a9dbb183482c4871828a0982436c86d01561fe43fb8edc90db21b459180ab10e221bc82c84a90c1e2c52436c0ab095a21b44358edda0b2183c5484ed5952623aa760c93915f53aa6225849499231a5c1ca8c911a4f062c1e44c918bae1a7c1b9837503a20b2c130802320b12a4654889b319222c8a548ca911a4e2c4a69dc3531a753a9e077812c9ca704f41cd8e0785860dca6eec5b309f1373e1ef84029ad71f143354d4b85960dca5bccf5716f23d2a6a2c39b06e5350609e839c9a6b0cec0fa8d349a7f0c7c69dc0f7025934d616383169a5f217442f854098f70f741ec84908f3f31ec89c460383a20f74301854086830d0486281f50f3d34a61a683a30789349e5488c911359348e435886d0a81347e19e905e9a2b0b1c18c4ccf858e417a166c2cd06e5311672784191ca92a4625584a71361289e225902a93fb112c2484985930a27f249cc933055a2b4a487ca911261164e66782a7166502ae05585db1a2a082451389388157345405585db121e164c1a98c449a2b02ac689c69719992a5654a82b10546250254aca95054e246a687c2ab124d342e03e82609a0b04dc859864e8e0f192c09a866b0cdf1c1c0ac43ad8d6a0e240d8866f075934060f2823c875b0e2419883ac99f312b45594cf18446082c6c04ce5871628ea671cb0519a712b44d54bf9845e08541108ea6970f099c6c44ad19f4a2fe2055c0ab0bb62b445c38ccf12612e1e2ed80ab15a2334c6718b87054a18642568940970f18645c34ce38bb602ac5688cd30c3212b44ac4cd3988223aa667c95719930a9449f4c4191da0a944794ad18156176c56882b3054e26ec5998619095a2cd2568c0ab0bb62a4454984ad0bb62b44156861915f52b4630c8ad2952f2bbc1568acc9527268c15689a895232be41568ad0815702ac2c981e118e92a3e8518fa9074a0de44dc90e313892a3618f82448157176c0558a7f944e243c49cca7f055e0a8c49c4a7f924a0aa448f490f944e243448782a51225289e51382b1056a0aac5654a2798820acc1538a8e92870b0c7eb4937822e0c72055c5db0bc602ac66c861d0146289c15882a311da24ec49f89031286138c2de81b30d6e0e340488e1d0f960e5449b4a27952e289c48a88ff123216f41c6809114fd289e1538a911526289c04785bd071a29fe70e8395151902ae2c885db19b202ac6688a7f0c32333a53fc5db095a334a055c61d131a243453a8a7f19922a2c5128a7d150e139405585d10d6e10d41f7855d0805))) (q (q (ReplayFast.packedGroup 6 0x8ee5ea8cf5226a0e446558049033e06441dc83bb047609ac13380d318d2331417782e5187a049c66f811f05f626da11dc04917aa08540288cf5226a0e44655823b05ca31a401882e704a6002a11dc3b9077633d489a8391158e0ed4565804917aa085453a81e5033e064466f823b06460bbc09389a28b8f0ef44b741b1836206d447c41d58b46171a0c0c047202501b60ea8d110e62313c036845d08d22ff469e406d80da31e41758ced0e62313c522870d17ce0604115811f19251c5e38b80668e6301b45cd470d83aa34440198be683ab01b463c81a10326066c2008be709021ef4094812103aa306c0be870d1a8e2f2c699897d029e0bc467e470d80da31e420081d518362f9c240802f04a20ff469280bd173907560368c79009610042408be7024206840c987bd02521dac69986ab0d32142405080a3189a27cc21a8ee111d60ab44d1406d80da15342a48d470bd20942036c06d1a223b740ea86ed880209420eac77f03b6160c3d8871b0cbe2f9a036c06d0efe153c5f381d50dda14248058d330bd210646a341d597ce153c3bf82510e1a076c0ea865e8ddb0884401406d97ce306c3bf8221017a2b946928c8104a201b469986ed08023442376c77f12e501b60c085090e6201b465c86ed0a9a2f246a34ae58442060401b877f0a1641a464f8ae51a661cc465c829104a52b96110877f07fa25cc68841818a160144029818080db00dc2848bcb081e283c2088d470a5a34f40368019084e40641ea8ae51a2234943b3840104a23356245912695cb070c0068a45018e313c1718cd48eff2b94772855704f61dfc67e4ee584ce32e276ec22117cd2b9613f8d46948b03140618cd515ca34f2288c03f007a3912129c06f04a5050e0a180d484a72914288850f03e307c41294a4583b2291438885190e46094a754c5490452197c84e8580948b29140ec4e9f8d9617b230bc18d2001181e30b86070a81177e1dd85df0d613a6e1798d2985d204aa0a3c1471a513a4e08681bb02513896170837299a703fc66984c29aff19ac846896082930524330837286bb0d740df83c69a6b154c3114cd387b6155c66945f38bea17dc2f9819f092934a60a180289a2b0d5c096465d832e131232cc149210103fe32c865d0a81009600a802501fd1a46008869099e316ac2d684bc99a716b42a04a6382ea413a113c22714c5333e3679126998f18fc2c44ca58b4210320f4c54f03d13276016806498b706e462d4c95877218bc35843058c4a1a9418281e5054132467cb820698fb18d424b436d86da434a60fc5db1f5e307c14e45c98b923eba638ce9f1d26105c74d45ff9f8a310420945fb8bfe17ec35847498e923f14620c0b9053d307e05c8262982b10945044c038d9631c25fcc571040917d62fa85f30d612fae07580f920d518a631586290a812fa636483511f9d2f9630290708b8b165c56f406b810e05ea001c5c5215a000a034c47907d90006035800100d12ede2bb86b09747409c0be40db80763f9c7e880da8b6b16d42074ba18d3e1a4c2f640e58b1a16440f140df83d60942002c0e5000a037a5cec0530a8a08bc64a4b97831e3eba4aac0c501863c8a337c66f12a9090601782409667153c59940cd82ea0332318c6311d512e1e3628d2896db18cc68a4b698c6634d25b3c32b194927f631889fc94cf15345334ab38c66333a165c65b0595289e3188a2693cb18e463e49c58af6307a28ec5070a39234e5f28be917d5233e55988d3119e2db2469c32f06662792467c32d13f120664e28ba2902b20544698818902b2d9c40a84a5119d2d9e25684a1101d26b64d68b1309462c424d7c49b095226ba2d8c5b1081d09c677382711c812af65608abd094a2672260c19509812d6626c84e5174102be2a7803f015d2d4e2ba8200969311cc4ae4b47968e267c250899a968f12b46634b41893e2af2520ca7b15120c9453b498d94f626341988a88930f261c5204b3d9d8a106c7644b3b97f233c460a4ab3932e2acc1988aa496730cbc1948ad4966b03142348a9c9667152c2a38ee6965f15242a6854f1ef12abe2b3872f8422406a23bc21d0e5d0336020847701992a3e5478da91ae608446bf4a8f951e3b3c10e8ea4951f083c1148ef094e70bb40944a4d8c3a3b72138c2711e25292e3d68033180529065208a50927f360c1398d708e8b1d1449f479f8f3e26a2520cb5907022be2506c3251915282e2678b7c940b072c0ef802892df1e7c5db89b29283334c583493f928224fa052c01500420292313c62712dd27ae172824292e7106c436c54f1005189e4b9833110d90c063138300930f261c525837b1475271e0908e6a938b2e742518a0c930f0e1c1be8ae88e87281482d874314151bb613886ec90e3414c43890488e8b25040d881ab130d19be337837f0716292a337cb6706fa29c2336c64d026619bc336413ba12e1d1409d49c3a1aa13ea227c143089d25be4b7881a937b26f41bf838b149926f6539837d16d126ee0db89ba8f8338947b587c1085210947b749bb811a139480849b98e021ec2185c245061608fa4a4c4ad0fa51bde37b850c928b05b40e048ef929223bc198832b128925264ac88fb064625224bfcc9d00cd25ae2568b408237046c4b5497793ae0c944e3497390da0c943ff496f91520c8c44549659e7e38342138f3692c31af41e0495594a2) (ReplayFast.packedGroup 6 0x3ec2434345874a1f940de801d0a620e5c10283450f8d0e5e0de80230a6e20a480083c30d2e0e5c40048298046421c0cb81bd0a6e31341d088df0d2e3e64400c26305391f960de83a521f21f1e29d85290c4510ce06c8023002e027c219468d8d1a238a3b8c69307911a3626788dc8cd3008c29b869f0cae13c6131829e886713c421586550cd21b1400e85310866052c1cc839f078a428436c8b968297009c00e80230a6e14c460f8263029608147ff818f03460674800830d053110ce01185370cae19dc1318433214119a61ed83dd1321195629485370b9d13c621583d707b61f0442382b110c110ae21585290a6e2e1c2e74433831e3ffa215c6cb13110e7e36283991a4e4122123c8d9112e0e14383413b8276136c27388d8827720d4266883081b3176c45387e5113614ec29483db07ba06dc09d84c7048e229432c888f01b222bc35b850d0f2e1c0c1cf842b105213bc311442b811a287a1cfc5970276131c3f281b701b222bc35b850d0f2e1e9c1ee83db048e229432c888f0d8e0e7c2dd9078873f193433440d987ba0f6c12388a50cb2223c284813b098e1f9444d83bb0d8613c432a84ed10521ac426288a1011a04cc0c58195073e22a435d87c701ae03640948800873f18b424d88a2848f04ec26387e5036e227444d80ad080a0e7c2dd8433048e10aa219c76f0ee61dd43cd868d08650e7e44e889b080a04ec26387e5036e02b41ed8cb919da14343ca87970eea1e243b88433026e217c7d6868f111e023c45787a91c6e20a4141839f1c2933b635986bb20f2165c4544cb98046005c050413b8fca226c0118017014222741ed813b114a132c2028e33048f023c42f413b87b60f7432c8cb9218e12f44478829032e19547ff88af048e04ea674c195031a05fa66fc62d18f533361ec83dd198b04342494cb9827e431a43dc7e510be0a9c43d4cab895a128c65588c90c5a2312655c4a318f62312634c1bb01de05fa615ce7f1d0612cc740458b8a4614bc2c5823a96f731a448c4a3585620abc4a8490196f630aa33fca35056a240233ac67f0cea1ac24e1c9c309f932862ab8c1a993f3b3c10b8ea499271b2c6664c8f835a133c6654c1d9a92109c60e4c83884e106c69b4c8189ce06b47ee4c7998f2375c01c8ed298f300dc01f8e209577138c26e8aba8b5316a42d586b098d30acc5544c4f869e441a5e5cbcb079130f62a78c8e958b29f41598aa492170e1c4854aa395562a8c1bf8ac4983740dc2a085af053d302630585ce97fb0ac41598aaa92b3256448d82af12652d1e2538b4697cf267456084ab156d2d1e4cc84ad157124264848b46928325045824b479f8a0a72599c46f15a92cbe5978b331db2151476b46118c0a18442a04abd968e2af255fc4a709362afa558cab119f2265a5eac44f09f52b962d78ae48f971f2c4ab4bcb831e0a82162c2c51fad2ed61d0903a973b27cc0504b9b895a23a25afca7d15de0ad44934b0385220d8c5644ae58b7e097c03e82a095af087c56ac54f19052b363168646958f06b4267850c940302b45004a458d8641e249bc10b18651efe3df80048e5718e449b472585d60b847eb451f817a000210cc0510431110602983d50d9e1b342209126806b118c01a421984322ed228dc47514890ade392872b056d0226821858480ff01fc2084063840a410402b829e806b048406283d5006a014c2458ac70a3e146c1fb87670e021b9c00680dd0112018a563c121018a00d4029848b088a1e1438086e701ba02340314a458bee28c625d84588e13040c3848b66943f04cc1c2815a86bb1b241ae49f9845232024f6c2910f7525f628590aa92e726cc4b989ed056623ea4b9c97d136623ec1588972936f0ce410249898b3641e24bec98913da25f447d49a389c63f724c4c8fb143e06dc51189b30562267c4d1898921460e5c1bc89e10c9a40d44fc49a39446053484b9007144626cc4c484e720621b2c65089e1072a1d024bec2b3136525ce5c3899e92df11fc49cc55d07d9248620d83e2900f0ec4081870a900b132c2028802858f18cc163831c9007143485b84b88f73155c3b143c58d960f123cfc65b1a951dfe008825c8e63201c40280288e1b14e429585ce8b3f167c584837f15c1167e1c4837b16bd0e462e3879e855315b44e289e4851b166436383490c8d094e1628314827304e40bd423ba0b217b204ac0bd0129000e11d8d1700060a14136828d1811000e024800319be084c11d8d1707760aa42cf839104a629d22cfc3b7207a44ec683842118110aa60018cdf0092084c53e82538476000c66f82a90d5a180412942a980920edc1dc83bb076a2b2c56a839105f6097c12e8cc50a6a33a2129c3b9077624e4192892083cf2b5c5778325160d000e1db823b1a2e094c81e913b1812341c210870d03ce000c67a82a90776097c142859f05ca2c0c63441e7876a08ec68b82532276302414280490e1a0ee456a81e714f60edc1dd825f207a341c210859f0d5a1a6c58185ed047231a2001c285055a2b841be837f00051c3611d8d1704a644ec6048285076e40f4683842107762b32129c23b1a2e32ac1c8826d04a633d4173825319ea345c1728c690f72002a129c3bb076e2b241b182d7198908ee1db819103320eec1da823b06f244d4655839104d214545658ac919be0d8c1be8cc5146201ae16a806b01a5)) (q (ReplayFast.packedGroup 6 0xe601c82870942127401b8365060e09bc04687ec860f0cac183841b06510d9625088b8850f00e418188d1094e1aec462814d098e0f6c1ee861f11ae13ec32c8895070a0d943268286881b186c45d40b789163a0201cc303006e0f7401c840d085e0cac1838329083622cc05b84611e3a0b8c740442f829a0f6c1ee84331192231c655880d06ba0be41be842f112510ce0a683db07ba126c24f88e1102e0d7417c837d085e225a206c14d098e14ec29485370a620f6c1ee88c511aa2344254880f06ba0be4206837d112a10be32c84f6881b14dc29885290a7612a4407835d05f21afc05b840d119a04d4647440d835a0f6c1ee8659112a04cc66540b787ae0f74231846f1e8900e618184c707b60f7405b803911a2233432c84ed112a235c32683650d6e0e14143c73f1ad500e605b845d006e10bc01c830704df008c29b83d707ba0a1c2458dd91c4609941c3826f014e09846f84287804614dc1eb83d91c3e3754132826f070e10cc6f74039850e00e21f1cf6909163d8a143c14f08ba0f5c1ec83e30916120c72682871d110f8e22e8483029e0f5c1ee8e8d1ca20a1e1438264807306b422e84c7065601c4194803908360f8c3aa8761081a32942d28fdd1176184c45e432987ae0f641ee8328885f0f5c1ec83db07ba236432c84ed112e22e4471838506560c1c20d83299e8a122c7a040b7816e230c258814d08bd0c1e1ec83dd1c26122c70b40b7826a12c40a68303006e131c27d830711c2234445c8329014e0be443f835d102e069c05b4329880a0cac29d85290a6e14c4194432b87b20f6c1ee8f4d09163d4a183c135035a0cac24683070c2622ea183c1ad026a0c1c17c84b906ba02dc46a4307880a06b409a86bf0a1a1e543c483070eea10ba25cc0a705f20d74441442f897212d4347848b085d123629d8027003a14a401185370a62005c4078731080a02dc3fe80a70d7e143440187950d1e1dd43c4842f091612d205bc4050766193c2ea80b70eee14743c5848d09690cae25183078c262352181c037098e0f641ed83dd03de31ec2498cdf199a189434a869d020206540c684c5068a13c41818739060e236c4618669107222ec4708405065519a666f83d907ba124c1ed8c7b032a1a7426288db199a206c312810109e20c0c39c879d11c2197625481b3195613cc88188e4860f00dc1ec83dd199a124c0c681950cba12b4253880d060e43843fa4307898e0534183465d806e0f641ee8ccd092606340ca84c7102e12ac46390e1060d14462028f7689e30f641ee8ccd19be07bc3ff888b095a22221a2c31f09e10cae3ce874b06890c1e18383d907ba124c1ed8c7b032a1a7426281ef0a7614a429b8531095a20d444488d91182069c09a83b116ce0cac28187090e6a02dc3a6887f014e2584194c3871a450c1e1ec83dd09260f6c63d81950d3a13140808625199a337c0f78489004e0074011801710261ffc40d88090fea205c39881ad026a1aec202850d100a1e643ca868f0e6e1dd44fa83070c9e10bc194876485bb337c25584a911c105661ed83dd20ca056444a8659119905660d5813502b100de32e82f305d20b741eb83dd0cd219e424585111d6a37f47328f15006e255439981230df21df42228513043e4492288c6690a221a1c7318ad71c891a1e1ed80c50d0e3acc6e68eb90e66407c49046878a9e099454e812304fa37e233cc3d707b20f6c7938f211d6e399c6ff8f170a22153c36b901f0e6519a61eb83dd1e463aec56b8f188cbb0f7432e846108de0bcc16e8e688cbb0f5c1ee82f305ba39942318f228c4f18bc18b453f818e0d8c1608fb5202d141609e836e89e30f1c313449987ba0f5c07b84868867029c130428d8c5e0a32215c54b17b5101e2a781d88733132c68243458f521a2c56342f9814e21ea09dc0ef02f5036609d868d1075029e06c80a7068a0be400e853119b220d421582051f5e0e640c787f5069e1db21ccc3d707b212b441c83598b2e100a1a2c0a701b20d1419c80230a6e176c1e2876d072a063c278434599b2208a1a0c1bf0ed906f61868204829706f487c40a781b20d140a580a6820b0f641ee85050a0e202466288be814f10cc0d4853b0a5214dc29883d907ba0e6443188730a0e02b4053834110ae0ec469190970f2a1e8420388070db61fe4080810506b2219c34a8498880f0f6c1ee8135026621a432c885a814f10cc1cc814d0046005c04e84c7014e023443040a7907e029c43180ad10e606a429d85290a6e14c469186b70dee018410a82210ff237241a1853e873310cc1cc840705622132203c4c7011606a415883db07ba213c1c690970f2e1c0c50f84071086196442543998d9614a429b859b2011098e0a684fa829703641a2814d004614dc0a5876d078a063c1cc82631ffd052e5c386c5004614dc1ed83dd0cd20f241cc867904c6052c32e8ffe8cd3176c1dd818f032619a47d786b1061a14fa219c7ed0d9610cc00e80230a6e14c400b87db013a1f4c60f82631ffe063c1e490010fca1a1c50e89b68fcb0b9456847d38866007429883db07ba19641ca90a1078a063c7d787d30db20e7c27d47d3878a0d6c3f287ee88672fa421987ee868b03641a287d28fcb1fb4365907512911f4e3f287ed0e1e1f4c254861b0fcd1f963f787ed086712843f48ccd12910d1606c8433068a1f1e1eb83dd072f) (ReplayFast.packedGroup 6 0xdbc0c5877106e107be0f7846108c639b20f7ce7308de3cca0e4c91b122e128448c4187869a2ed20adc47f20cd05662f185eb0be904ee82e84d4826f159c2a482110b09036601e80d8820b18ac2be40d992d20f9a063c1ad09ca023437b40b58c2a13d2058c35b0b3208f2053c93f1b3d00e670c8e11082e3852011c9831eae3d2c20b8f5e803b1df488f400d87ae0f641ed83dd001a00740f78c7b0926337c66686950d3a063425e80230072041424380a70c3e0bcc17a82ed01b202c41a28f2b1e6a0f1c75f854f05f20e2412740b1804600746668cdf103a12b447240a787ba00341eb8023003a333401c8397020900e6011801d199a337c09b4023803a333466f881711c212ac05380c7001a0f741eb801d199a0f642498c7b102e337c47084ab014e121c17180d707b61a7425e81950cca1ad43e380d9106a0bcc0d38373048d00761ac801d0046003424c4037899e06b435b87068047008c05a88c7016a0ca2011c03711a1007601188d1003a02c2011c0230276186c01c413b804614ec29485370a62203c256861b11a902c640b84a511c100e625084a31035003665c800c802f17c429f400d8a7614a429b8531002e02c409d815b001a1284256880f007220bc143866502b20e2c62782f88073005c00684a10c7a056c09d80b1007100360ad813b002e00340c388d50946206c07b82eb025906ae0dd8b4f02f5061e30d813a82b731ec34e83db07ba0f642498195098a02c40c6813b21c2187c27d413b802e0d6405a8037199a041409bc4a9030d0416655880c816b126c25088c8806f231425388d4804714ec29485370a620c1c46284a9101d005e45c8017006e008c4684017806e234445c8681002d00de01b80b5018f187c47140b58cca00dc1ec8c7b07b60f74249869d032a1314666881719be238426388b902b613ea058c2f1001900de463803711a2337c66688e10956205a01bc8c7001a0c1c24e88e105ea3452013c35f025900361eb83d9001a100a011c655002d007630d8306801b003400e85e9002d007600688b90936128420688b2802f0f5c1ec83dd003a005c0118421004e388a00ec3d907ba0074137841b1c76122c71740278916387a011c3d707b20f6c1ee83e2802f109c20c8016803b0f5c1ec83dd1ee6122c7b3401787b20f6c1ee8e2b091638c2006c13b19be33340068027003a008c00b80370e61029e65588c6806f22e425688ba801b00dc09d8137029a0f6463d83db07ba124c0ca869d098a13c41d88101199a337c26383cd07ae13dc22e8105034e02c447088db1186101463c800d0f1a1e243bc8795214e143444186bf014d02c608083d707b612b446c88c1080a31e409a8503034e0ec41e6800d0f221c2c05687ec801b04d40e487a9096a1a3c063911f0a3a1e1405880b5001904160e483cd07ae0f6c40b881b1026202408286bb035a04d42028ac718f21e543c486db096a02c405a80c70daa447a09bcccd19be04dc16e8817030f129c40d413787b231ec1ed83dd092606740ca869d098a13c41d881010c4a333466f84c7026e205c3fa880d1036204c40481050d7613cc202881d0c96061c39c87a50baa1ff40538325060904de1ec83dd09260ae42638137095a20d446384f311c6056e0c681950a7614a429b853121c20e8469182f90b7a0eb209bc3d918f60f6c1ee8493032a1a742628cdf098e238441c88db118619743ca8789026e351444c413b91a204ec46284a706b2235209dc4c70a7614a429b853102760de434288d70c36235435a88d1095a203c0ac882f09de233432583a11a760be442481b9065e35fa0acc8d111ae1ad41ed83dd04c6196444a88b5026626ec3f4413b82760be430d88d5006e0ae429d85290a6e14c40ac8303101d056607b834f05ed04ee45a813b105e186c46a861f11ae0c0c1c581ab08ba00dc26383db07ba05644668659112a2344326903510cd05661c581ab0d7a0ae40ac8c5d063e1c1c06b82f682b304d41c581ab07ae0f6c3a8874f0e0a1e9c0ac815b21a2030c15d8b3c860712b446842878c3e235a09dc61b11a200e629d85290a6e14c41b240378a7614a429b8531006e0c0c01c8287105e04ec468832b06cb2354256880f037603c4813817a8657186c09dc8c50a7614a429b8531065604ec407432b8952234209dc1bb06561c9c09d432b89e6231446884a70c2a2352143c039050e0cac1b2882b09e622f21b2c039050e0cac1b288350c36128441c4365806e00e4143832b085e0d94332845d08661032217c027003a008c00b88b909461cc21b2c32b1056131c0dd84ef01e222e445b817b0d6e192c09e866b11223fcc3e2432b9172126c4594329893a2382183c307118e128c40643078936127c40b4287806e0f6c1ee830706560a1c22e849b093e127427a88e111c6205c32c835d06ca225a143c32b006e00e418383290866117c251842f11960a1c464442f806e00e41838329065610cc22f84a30c36206c47280f1037605ec0ca813d025610bc44c445f91c2186c4634433894a128440b88c711c603c40dd817b032a04f40958897085f0d3c1b2c37f05f10cae01c832909e60cac24e84a1118d0cae01c832909e60cac24d88e106b30f5c1ec835886570f5c1ec835911910ca641a849b094220b430d8838850f20341ae82f907122192137c3d907b60f747c2848b1ef9))))) (q (q (q (ReplayFast.packedGroup 6 0x435c5eb8c6b195a1524148871c87271abc35586a10d321a9c1f78392881b1abc35586a10d321a9c3bd83fd07270f8c2be43718bd209440ed8021083e08ec26381a10326066c28483710ef615641fe83151776303c2f7822f07262fd424087bd12ba04840be81290c1627521c9c3d3038615242c183930f550dc6263823b0bd210bc1288021081a02640f28370885f064c0cd87bd0ab6173c05183a702fd0dc611d81a10a16064c59d823f03e6155c06b846d062a04a455e860506e22aec55b440d8bd2008411d83ef0806156485c8c0906290af64e780a2847708ec2d785ad0a5a14d429c8345034617a47ff82bd196a10342228d1d088e10bc06b81f2888f142427184cb168a2c84153896c888b142c1fd8433801e32ba217c23b0bd2148429685390a6a0d142d682bd0b5e32d4206850b0a123eac22d8d3108ce2f7c0c4c05303111036263819303361424609804f04d6035c0a8817d14de28ea15ec23b0bd214b429c8535068a107c15e877b07fa303c2068c39182d10362858509085d0af611d85af0a5a14d429c83450a16142415e8fab07fa116c206850b0a1232c42178cb6881b14d4284850b04760af47d5845b0146068485c89cf07fa17a412881a30b5e3ffc2068d21013212cc1488b3f1382128c5a1440d8a6a1424285852d0a7208ec7d5845b068a10345f1842f8966122c5d484e317491036051825100a608bc20683cd0dbe037c7db89ec881b03ec29042bd882e08ec2d78cad03463ffc2f4852d0a6a14e41a2850b0a123eac22d8d0d0966037c1488b4309c62d1211dc699057a08ec2058d39082e3462205c423083a342211dc5250a7214d4200823a857b14b42848a0f2016104415e80191406406415e84c70326066c242817d081a315c6a18c231a5a122c0a8840a881b131c0cd819302fa06842858429181e2fc460b848b02522eec1d085d2857b0af468c842918150af6211842518450406284810114ca29742688a6a8203142415e810116fd0e8621c840a86072d2c4bc837f12f5043e65e81f516d2077c0f0810f069e0e5a156c2f11c4909d62718c5a84931864304831483ab2f9c5a38ab90952267a0c4c48b0242031425787870d9e1df468d4135818a11a422240b189b604d2012c1d50f6609d2010c0b1004208442068024804302c40108015081a0e5442c40b1804200543f087d9072a0922010c3a104220c0c01087d50fd61f640c48249170e1fc2010c2110396073415382ad10d62174058910f00410e8610883a10492009412487d887430e8400a440d854e0842203c9ad135e26c424f8b1880bb1d0c4b1881880b3017402c4083810616e413043e383ca41342b880de87bb0c3431d4135826a12dc4fd8c5c856f09ac15b87c287b7031422343d98bee11e422b43d78b12143c2c343cd805e30321e0c573176d00360068c1a8767003465043b1801a18421d6c00d0b150e5e00690c886e30034303436f801a334a07fc00d01fd08ee006823a828f00340a34139801a04e21b6c00d17c90d96006862886bf00345f540e5801a03921aec00d14990d6e0068a04820f00340834113801a044a074c00d01d10d660068ff8869f003481b4345801a41c2195c00d20b10ca600687d0864f00343e741e3801a078a191c00d1f6100a60068028862b00342a043059f8a10442d88c4085fb09f413f8e2885f3165c17bc62d15bd0aee26b85108527142c2f941e9807e07a2129c03f080d089e2a48226836306e40d8410f821e094a143c07906d9098e006828f042241aa0e8c3850cd9062635b85d0820313a45ac40a586462ee204ec46f0f7d00561088315002a029415382a5074a1f8a012c2ad10b9008617b87f6802b005418a826904ce0c9a00ac0a5042200545c387d6802b00544228210802b00544358015004214040e881cf014a414c10883b3039a217440f82bb03721afc0998ee91dee0a4c08081890ea20f0418f82fb05f22152010c01503a2073c052905310b1005600a81d1039e02948298211054e1f8200ac0a50042005404e828704c6209c4198a3f004a0bf2131c38104c50a1e15282108493084415282a70fc502961088315014a092414381cf0e1a0ca478440a5814a0c541828211054a2232194c1cf03960c541438211049209fc75540a5865207440e7836f027a0292194c28704c60c52143c329062a0c140e881cf07120e341438505104d0ca618a8211060a0a944554315862a072c0e68324864f08440e581cd039e3aac1488ea4864b166c11f4315860a217450c8210860f10746d74305878a0d34181c7d704210bde256886e804b2fa40e881cb06a20d7417b861b00490bf63f984ad106d0be60e881cd0e5614f429585390a66415c313881484230be4108410183a2073408082fd10aa0cec18a42f9839a073c4e942dd874e31a215dc2bb103e0df442c42bb86f60e1c412428790ba22ac1c1888c84232144108887905661f72137c12114d1098e0e581cf048e093e6e8826b1d55091e133827d1bd508464288c930ff6084444084ad10f90846108884103960734058421199261fec10881cb049e098c12387dc84c7093c10881cd039e099c1058ee8849f093c43a8c930ff60c9c0e58021039e00541d082e91bed093e19c81d1039a0c5c18a86950c2d0846108887710a20e0c1c08885074a2082123c0611ae508460e881cf072a) (q (ReplayFast.packedGroup 6 0x22600e831f0112013c03681a10a16064c284812f01a2309c06fc48301310346027806d038a02245e1801d024a037c068825108aa31ac01780d718ee0dc40628b3504361be428983670ac5037e0448bc3005e0074092831f0342064c097804f00da142c1e38c7708c61ccc37d86e104320d9c23f8a0681a3013c0368c6b0a8e2cd40e28c76816b1c4c3698cc0803b04ac00e80b5026a02245e1863d0c8a094406f810103b604dc80d80d10f6200fc5df871b02622f5a09ac1a10a16064c539805c826302245e1804f00da22b460c8bbb1fb22fb205ac45d009e01b4241847f177e2f5c1c980891786013c03681c517c6031487e82650eaa1d7c0988701016a038a080c08904a2040406f40b5809e01b40e28be305d20b5c5e98bcd070217c4160401d825607ac05a845d003902d6027806d0342142c0c9850900ba02d4094401d8256007417681eb07aa0224027806d0d42142c0cd8135142a0484613861f05d20b5c23f8baf18760dcc61f83c916c504d60f583d50112013c03682dd072604d46138c6b038a0b5c0908408826b1a840cd81350242128c61f861f05d20b5c1328bb118760dcc1c18b64826b013c03686a10a16066c0e2861f05d20b5c09a8a2307b60dcc2cd820f13c10b76027847f00d90076027806d08fe04ac0f5801d094a0bb41ea84a10112013c036839305ba309c63581c505ae102627f8c7706ce0dc454e86f90a8e1b3c223825085bb013c03686a10a16066c0e2861f05d20b5c09a8a2107b60dcc2cd89df041f2af41c1820f04ca0b7200ec3d50112142c00e8a1302420bb4027806d0d42142c0cd8c270c3e0ba416b847f175a30ec1b98c3f16c20f261c18264803b013c03684ad08fe0f54044804f00da0bb41c983c9038a0b5c63b837118c2007437c43c9809e01b435086990a16064c0cd81c50c3e0ba416b8a1706e6276c1ed837f0792279a1edccf719f630ec2a78b3487ab06840c98cb285bb3434245843e83d707ac17682dc83d70f541aa835702421914044825103d6186c080899887ab0224027806d07aa071432282ed18ee118c29043d585da0b740908455080204d216ec6450a4108761108fe683e7088456a412b82562f440448c6503e600c410e8ce105ba1b8c37e83c719d6031423180e0878f013c0e2806c85bb00c422d87b7177a08a4376421d809e01b42a78b35038a33aa095c12b186d04d612880df08ca1c7a095c04f00da114c675808918ca068434c850b03261a9c097812b00ba191c3748cdd08023384230804f00da09941448c0119e504ae027848300d902d607784f681130224027806d05d6068428581930a1204bc04cc0b500b9022604482eb025602645e8412b809e01b423f8483072611740e282eb0a1204ac6758ce1186e0f540f980c501c22a7437c86fd0a2e144c2a5877d0eb604d41ed8cf30ea6122c5e487b719ce014420486cc8437086436f86e30d9e1bf416e873307fe310a095c2eb0112026612881930342013c036848302561a64353861b05e20b841e383190b361ae2044c04f00da0714175857f03d612043de8089043a11fc670839317ae343409187330436026438b421d85d615fc24087bd0112013c036821d07d2338210ec2eb0afe1ef424080890872013c03681c5043a2574686421d83d608742bf8481023e0264017806708f71b8c37e873288730bac2bf84810f7a0224207c04f087201b2044c1eb009e01b40e2840f08f6151c2bf821d0111103e0f5804f00da071422e847b01320f3c10e840e891b1b9c1e6447b807a2f445f18a1b13721cca222c79f0629068e0d187ba842f085c22244678516109c43644659fda116a044c2510132076c0d0850b0326148409483cd0e86022222fc4611879116e0188051041e019a223c2dd07fe31ba222ca9b079d10e61f48bd6885f0904207d0150799102e47c88f7094223ea1d0cabf15810d9e63b848b06cd0e4e1c9803d00662efa1c9cc3f005e2f5a1b8cc770f26309a16ec48b1f9907ce090812317a104060f28465043a2f0a068c03b0e5d013e0f9804f020203440d0850b0326186c5c78e9b0b1d040606884c70326066c30f89e906e10346263819b0202102c16e80d083e707cc1c980d1009e1424205861b07410e4e02781f30a16163a0f9c04f098e066c28481f3072607cc0d089ce881b30b410243a1a1ee2e4a1c9c2dd074107ce1c9804f0a1205340f984cf0872040425086131715102e027850907422e245c884d316fd0346027850b0c2a03421d0c3a109be13245c643a1970213345be439386e2013c1d081010c26128452f4371809e142411d8b911712136c52e423b83e629842668a5a83e7133c2738b8c8203013c284810103e6138450541f394b6132452b41a38e421b941e6404f8d561a641b885ed06e2068c284823b081e131c0d08193033607cc6848bdf0726304c02780bd01ae0544090817d0252239a1c9c251045e076c284840f008a10bc5b88c73196a1524018847a83e7068c284823b081e0dc421281f3182502660288053013107ce12885470a12103c0ed84c7085e31cc111803f0b061ebc3ae83e708e207ca1b8c1a30a1208ec2078401081617a469c41a38346105c20e86ab0d32346420085ec8347105c20f823b098e17a41b88251081a10bc0d18223045e2f0a0d1c2510d56068c3538393013207942be82a107fa) (ReplayFast.packedGroup 6 0xeec12385af0793173436181590ce20f221fbc5590b9d0fd63dc824687b719ec0f543d3972e0f0a123c5e904f6091c08282671e0e176c4f983cf1dfe028c050814d0082361472f803f0a92048404e43cf808a0282082c105088e0d1c1e7845316a10f3e0828597035e0d1c22383cf08a6085a1e7d0a1031616bc204847115c90d260228b70868f166c53f4105888e04145a8834904d20a0c7588ddd1d3e111c0828b51069209a414183471d610d26223810516a23b441368eab1bba3a7c223810516a23b441368eab068f0f6c53f823f09f214b403c825d1bba17b4051845516e1093e2a3878e842f093c13482811b95071e76282691d5904161ed8347069a071c1408447068e114c6ed82691b96353c11785af04be03d40408019002a428436590a30bc606340df813708c2372410b80511ba6156418a810518fa2af2028c0510ace08bc019854708c9085e2b383fd1ba6151c10b845d08de1a446df4347838e09a422383db002a29fc2f5823f0692435c1e78dcf1d5a01140508019068e079402484ae879f079402485e30bd615ec6429069061a3f54128820d08710d2653f8447038e09a4140823f0bc617ac10480151bb6372c6a7808301ea16bc6eb801f0102097c09b843f1baa0d246e985590b9e0c542bc81a08693159402980330a8e33043d587af0d9e1b943ae83f507ee019450483cf09120acc153840508ba2cc422b8658838f11ec229844708f6435c75581c71d9e0f6c53f82090bd63eac5f08ec907a6169c0398d73047e120476384411d8a0114050801909620d1e1038349068e15b424c8947086a0a9c4b544b1888e319c257cc2d0ce20f8a24cca7f06920d1c2b6811b086911062b280530066151c66087ab0f5e1b3c3d1875d07ee17bc22083cf09123b2c22e8456890329fc20783da88f7111c1ed8dd108f6428c2f1834d088e09ac75585af04be03d400c84611ae62a3c05e88ff0122245223dc4471ba209ac75580f50022020c7648d73017a11b420f8b3d1d9a0ff42ac83ed20da11cc7638e49006a3b2a236c951054a24ea223c44708da114c13e827f04f6091c70e80f50b5e020412f84718aa200542c686cb0bc20f02236c44707b60d34223845304fa09ec70d8d5504f6091c13f827d1c3a16bc12f80f5003200c42a482230bc611846f1856700a2119638e8583054e2e9a230c2030af206846164453a146028a223ca7f0b3629fc1ed8447047e028c22990d71bba13e403c8b710bda14b412e8455801e272c7cc445394fe0824133827b1e0e36142a4803108aa114c7804455881e29fa223c27b04fa386c6aa803114fe08fc2a48209088e384c229c0530aca33043d587af0d9e1b941fb80650566164c2518bbc888f09ec123827f04fa387407a80810b5e097c2f185eb026e005421fc57b0873155c18a440f86763212204c571002a03d42d785510032020412f83151f3a196c1b943e98b3609121edc3db0b360e821edc24507410f5e31f8946851b1664363902d051a0f561f18206879b083c050436d8d8e195c2e6836501a217641b643c987c60c521e3cadf0aae0d92166c0150d3e02ac19582cd11e10f0609b831487430f1453f40d5832e067406a43938f0607621b8c32309250d9e08f822b14950d660f085ce866f063c84143358d8e166483c42fb81ce03cc1314257867a42620a2c257028a424c14f423180b6015c05742278ac241b41fe80699d0e36ac7a882310dbe1b9c37086cf0ebe1c4c1138ed100d23d7c17d8f4b19aa2d247ad42fb9b56151c12040699b5608c4373875f05f638740348f4b08e22962034c2310dc21c4c1138ed100861b7c367856119aa01a47ad42fb898e36ac11886e70ebe1b7c367811f01ae0c7c0438151182a060c7a5812d08da33544c084791eb508c60298231023e00bc03341eda03a082419b8f61046a36ac779805103da1c8437283cd05ea3a1a0f6d01d04120cdc7b08dab046a3bcc11c8f2f024a07b417d82e11e3d07b602881ed054e0a94000836706690cde1ac83710f5e1ec437286dd05d63cbc6d5812500020acc19b437186b20f5a1b3c73b0dc50d6631f82eb1e5d0ca64e28c8506923f5a16ec60f07650b0633b85ce80b3016409281211c8d01666b881231ac1007600e8058853300741e04159803a0562128c01d0b5108ee00e8674844b00742ef421b803a1722107c01d0fbd083600e85fa83d700742fa41db803a32420e2c01d1929069600e856a83430074524419b803a17f20c9c01d21bd061600e8358819f00740674137803a429209ac01d053104c600e87cc825700740c24101803a0ca206fc01d1fe9032600e80c881a3007435840af803a069204cc3a1157102260448099156e128c55a409989522d02044c9991336126c4ce406d94de08ea027c38b18b5007604c840f011200fc04c801d015e0834458804f00da07145f1846121fa1d543af877d0e02150c3998bcd05c62efa057c0990112013c03680af1776037c5eb8b3308ce03445df40df809e0fa403640af8132013c036876b17be02bc4568bd6815f0264044804f00da2ccc0578bbf083203464f88bec8133013c03681c5003a0224112803101be026422e847f15aa034204cc01d063e06840c9812f009e01b428585090131034668680d108f630fa06fc01d063e06840c9812f009e01b4285850901bd034610c8c99087d))) (q (ReplayFast.packedGroup 6 0xcdc11688e884bf386c7008d551c22370c2a3811f166a385c17087250bee37ec22b80c308ba2b9a083c1e500920054083421788ca10e20f0c03f203a0a140458f4b1b563d847ab822f083624520e0c2eb007d022e15982b1011628a20dec579037901b614280bd1b5501a617a8026807300fc119818500da00e45ca806907861d040c5818d0d2a1a4c1564069972a020c0f6803f08da024410b80c9050a023c17a8068819311b45ca808303da00fc70d8e1d08ca257430d83d681230054040c6c306ba17b201cc03f04660f14036846d0072023c0488905054a240a01cc06d08da06140e0803f0102185430d835912ba13f42d68038810306140f2803f1aaa08cc0f080810282012400a82f502b211046e185cb023e188c69d8434810303d42d7825f003202042e782cd019107060f28049002a085c083c5cb079103262e580f504be006404081a1195215e4103406d807e08cc1e28185020e2e5401f81f903ee0a54082903d052e08cc0f68601085e10ac01f8185020e08cc0f681f903ee2e5414a8105207a0a5c30090790d8610bc34981f503ca012470e8d550632385401f88ef03820acc064835b010202bc08c907f09f6386420e806d16d503262278bd5019238642228dc2885f0a0c1408e5b0c7e3902215c2851b560bd405e806980d20ff41b343199a76257413641458c362572082c145020a0d6a083c03f04660f140fb81f9007e077c119818503ca012400a842b0bb60c643a4829f0282063c05c8263020e10bc1ac85ab089e2f54229826b1b0a3c0c78280bd083e01b44af445388a63552217c015085d114e01f83590b56113c5ea8e1913aa047c17a8dc2885707e401f81df030a0794024801504d20a042ed874906320a7c0cb8263085610be1ed834488570d642d58375089e2f544c3806d1be50c660f28049002a115210bc21705660a9c59b838d1485085e2178216855b0b841568319185109b61048e1b1c3a355470a8e110a8a10ac3ab86d3198d07b623d82830502383a0a0c46104d20a046f44105828204120c2c03f00860614055d00d014602ac85180a113e629fa0c2c185090200fc11982090086079402480a3207602845b8846d003201ec61a845312ba0a3469d80fb128e10d4257845b04da07b2229cc35007e010c0f28049002a127c011816f02ea12c40348c8508a641a2258c26d1dfe1064781449f829a09a41418f0d1b123c3c78984170a8e3c440ba80d91cc106160c2803e88df11bc6b24481807e08cc02181e50092061486b80a1014600640c3849f12ba0a3469d80fb128e10d42578481138e3642257c269205e0efc4b8449f807e08cc2ad8185062317ac246840283370794024819b062212661288314891b07940248c850af641a47ea8fd70c7209443014481866225c2236c46d05660a9c5964185808600540c28b9c88f738041428f2e88e32de4232c28517051186700826b1df101a60348f6088b7361408f8e5e88a718e408b820f02250d9e6d58f611e5e3d2c70e8f5705ea106c2a383671d0d111608f89d4848308cc0e3c33903fd061605581af0c120d3a082c259002a07842224041832e063c0bf403f830a04142ed89f3079e04140e38faf031e42840ce81850bb627cc01f845301420104120859b0b2e0ffc09481c90ada1ae41b08ebd05063b0a120c24108a704142ed81c71f5e063c0c289d30b5e028c0cb89f308a602820e3c185020a071c204c5db13e60f3a0e3c185020a176c4f981c7048215c42cd859707fe0284051800f214608141fac56d0393072415982b11552221c55541c992b2072415787ca848f05bc0b280ae8347068c15782b1042d09060c281050bb627cc0508041048e028c0a6803f04820a0c1fa42419ae63b3c117824087eb2cbc76c84091af5071e2f48185020a176c4f9803f0142028c020814d038e35cc7628ecf07ea39220e3c269030a028c0a681050bb627cc0508041007e116c14a81c71ada3abc72183f58a8e0fd222dc105077600547ff84558b5e1102217c3891215102677383f5845e03621e0c6e30dfa0012120cb2f1ae63b1406cc46f0242090406c875f00121232123c03f1caa0a0c724413180f204c48274217920a0e344ad41a396560e1c1c48a2e830b00fc5a885e9002a041401f8b51042e06141408ddb1a9e08bc14085af07760a3c1238dd307fa37540298781088236fc0d18dc8848f0a0412380511b91091e2d783bb0881061601f8b51048e085c2d78105030a09ee2a880150bb63ebc2f38c1f0b1a065c1e04247807e06147528c9f020a3744767828f048e3b1c4e680550e421b944ec8d72848f0ff47628b9f1ae5061601f8217020a2d442d783bb002a110201fc18504fe09ec13382471e1209f470e8105051e0fd4779820b08023d2c6d5803f07fe3d444e687650e421b943ae845b093e43f21fac3bb052a36ac88084011e96153c1ff8f5100a6028c098842f1d0d0616123827f04f606147798f6104ce3c2413e8e1d06923d2c0288daa830b09fc13d824704fa38741338f0906923d2c08282951ec2088c1dd80a302622ccc743413180f204c40b4805b0309091e12384090b5e04141fa8faf01462dc40cb818f08a701040bf84478aae3bb2220c5570792173a21fc1bb0e7910e65628914881317a413d827d07ea378c1058105051e386c2a4871d1aa90fd61fa8015020a) (q (ReplayFast.packedGroup 6 0xa6c14f85750bba09220c9c039015604e40b881af053a0a7c02b83a3081a3a7a0b8c139015600e44e98fff00ae0814291852d02e21b1c13482c120f105c609c80ab13a63ffc02b82050af214bc291803906c21ae40b8819303420bc466141a1815640344c2823a832704e44e9828f04220eec01c8081020319dc080417181561ae41b0813913a63ffc02b82050af2065c2ed8039034205c4661840d05b241e4349837682e300e41cd80a281d303a40944139836604e409ec13d0d9241e209ec1af1d3d049e1738121024d027601e809c827306cc83c86c30d2a00e409e81390216095c0b3c3a906d2347a09cc13d036641e434a85db007204e4150819d06360b4418e41398156064c80e8295036641e4361816d027a04e434a83bb0072100c7e287c120d2045c4e1817102cd064e0d98fc5027a04e483c86c30d8e1a4c34a80ab03260ff41fa4193815620f47e5822f087208ec3e0840320d2045c72989c2827b04e40d990790d8e176c0558039032604f4135828084bf097c15782b112b509ae05583cb04d604f605581b320f21b1c09c81930d861a5441e8fcb045e097c21c85bd05063f141e583fd027a09f44804283a16a0722140c2a104f70bec172833683270d8435c8acf203a3f14645816d946a10e209cc13902da042c12b80a282db04e401c80790bb605cc0c9904b054104e601c81b320f21b0c0b186c70d2a176c055827b0272028c0b6828105422cec11d819d17e50a060d990790d8e02ac1dd8295015e045c0e4427b815606cc83c86c706c200e43618139130a028c1cd823a832702ac1a4826c8273344c806839b0271059e0c980af207a059c3e0426d8796100a135d01d0805022630d808884d3176c147821107761b1c1b280d083671ee43418038836306c415782b1129623cc4ad895112ae19340d989a28363097c01c837916f609a415981b1122a438c4884269954a244c54f84e3036e43d211dc03906f2097c5bd8269154a244c11d8a9e818f02b4063426985662e6c4ac426187c6081212fcaad0566247212ec2ef05ce091212dc65b0629093e4be86350629090601c82ef05ca04b211dc1b721c5089e8348402842f04940918d6883fb38fc0918d4c83db096c18a41e180862dc20efc1df050a43ca0efce3f1aa5058e1b58163075102ae05582f10071071e1728038838318dc31983148237046c20541ab954e3cc20d1c2f3024d061612c831482b70bf461241398a4a202a093cd2f1b7e0a1472a41198c82190c068410795ca0a72082c5af062903d600f811881933abc1358dda8157326c01c408b845e093a041c38d13dd01f60c7819d05f6049a036c1bb02f501460198547192d00fe2e78651062900e6041803f0156014401c9013002229fc0368b9504c209742db83c521420b4c594406d8bd200e6055803f0106407409c8051015600fc041901d0072411c008806c80a300e402883d306a206bc3658bca80a300fc04180512026011c2aa8039015640742cb858d13a63ebc0ce807d038207b419b86b9020a0b1c7778471119d01f64e985af04f5014601f8039010602ac80e805102720f4c1698351035e0a8414e8bcb032e032457240518072020c01f80ab13a63ebc03e819707760a3c80e80150272156c82381410b7e16bc023879f062a041c16982c3066e173c1b686b900a20a040458f2d1dd6364423b8f2880a3354c6f08e0d00a2380a055c083007e010c055406d81ea01b208fc2510476173a036c185023e01b40d1826b1e0e014477f41398072056c0d5813903460a147b080511e95020e2cd8082835736ac1428d548347386c0288e10830b09a41408ddf1bea35440288dec82b70a0c140813d9abe39046f380511c5104e66f182851de5047e774826b1bc5041e1ce8c2c810700e40e0824280db36141358d54807300fc01c9061010601b2082c28305020efc08f8d5f04562652041c339078901b601f8039046a41842cb8725039100e601c808300da428c53f406d830a04145ca8083007200fc0e0903b03da41e43638fc5020e40ec0f6803f203a06ac467813903fa1194036836682730a0c14083bf023e39041168994820f03bc16f86b91fae0722082c03f010600e40c2855b208e05040078011008e060c7ff8105020e16fc34e840d027a381a082c1e50092176c7ff823b0ec5020e01c8185007e08cc0ad8105010503263498372810740ec2368b95010607b401f81c7030606ac21a811f01920a140478f61044e0d9a082c15b002a02040ad8185172a0a5c300803f03f20a540fb8105207a077c0fa823303da00e481d8015038e060c09c81bb11de0acc0d1806d12de09b20d1c11f13de25cc1c18976823f0a0c1408dc7023e357a0adc039007e08cc0d1855b030a077c0e3818302b60c420e3c2f5007d068e01f855b007206140f28049002a07e40a0800d0bb60f6c0c28039007e07e400a855b0282301c0064141802a065c0c7835f02f500e60c2803f007205041d08a7f03462e5474f8241003216ca0d1d047001e071a0a0c039007e05041e285db21423a7c0c7855b208e0a7c00885af05a616fc1cf85ce828300e40c28015038205045ca81ed0102068c7e281e103fb00fc80e8e1b1c3a08b410b4141838200e401f901d030a00542ad9047001e004c0238107034610340fe825f04d6022c2e785350b5e0ecc0a0845b1e0e) (ReplayFast.packedGroup 6 0x403218dc033007a358a18cc2f513090c4649984ad11d50bf62fc834e85df3f541e58491092615e46194115855207fc4e28201022a31f2172c2e516b60e145bb41df842212a459281df15f10b964de8a5285bf19ec33881b0854f06541534147828e131216cc03d20f509867d78a7e843f087c645422593ee14d45184135844a2f1c09a41c5838a0982169c3b90c5e09420d8c3b903610b4601c8a90859b00e420342c786fe2a82161c99306fe2682118c6c10461058e3218162858300e44a042b3804203d2158c3f30df10abe01c8b5e855b00e462542a7831a05ea098cc510261043e19d810e801b0084006429580420eca09cc29502710a96888839683d300e40f4401f897611cc2928415003e149c22c42a38b9a172c0108314832707940c9429b836e280214bc1bb17450a1e00a835c850b00e4429428395e62a0415a892a83db00e4687411382262acc0f641c7838e2a220d0c1a11319044e19e8112843f087c48042819b26109c6cf427f85220ada12dc25b205509f636183ad0bda175c1d8427b84f6356420c8d5e84f7109c20d8db884f31734361834503c625f2135c9b116460cc457c424f849e0342134c1df0149099e593837f15d5084610889a8849326a44d882110491097e1058d71042a3a8a102c20515f109762ed8b528417082c110821f1af9096e34e824e84630d9433880d0840708c41014257960e2c142508b00839307244d44249842e316a120c37d1531086e34f8688842f26d427189aa842326d41bf89a6840b339459241df86fe2ba2075c0eb01f200a20e4c9b5071625d20b9c3610ada234a0b8c17102e62c8c24e8b1882e705cc24d8b1a82e32c540b88b12838f128454141a396722bec1908adc8343068457d832d1365068619783331351064e02483e282e7129c0b8c4a1162105b64d58b0109462c120b1c64102c5059e2ab862282c70944124415f82be28ac26e8a2c82bf138447a41118222085a08dc273051637d2064c3a905a2032202cc0590236291c1c18a5482b716dc068413b9aa635c41458d9e824f376c13c8eae82370dec1c48a4e82030c0c4c540898b3e2d541c18b6e80b30e1c1c6838116b900e61088059192602242cb8163023629fc1dd810100b200e409d8ad1039205c414a812702ce3a4c0af843e824f04ec0808089023601640e48a7f15a23f2c0938193094e16442c685db077610041ff815b02da05cc34e90b482e725f4777825682cf1a5436190b502ce0f2a0b8c10d1f5e063c17381288277058c08d8a7f07760164044803902e2318c09d833d17f105c62ed89f302e6412c7d741638072077c02c412797fa2562091c18f1fc104061208059840a00e41748059024e022408d81231f9604045688acf0eda0494115818d03aa07042c8840107fe18c47778997092611d43e041278112046c01c812305b20b94093876d031e3ebc8308fd70201048e0b1811b04ba016401c81a302c6046c12e80590245058e08d825d00b2071a093c11b02c6016409381c715a1049e044811b14fe00e40b88039023601640d08acf1f96049c0b1c16305620a8c47641a180b2046c7e5822b024a058a0b8d013072a1dfa02cc20500b1058e4c782a711d101666018059035e022408d900f007229fc12e836113e602ec0d081bd02e20eec143829501a21b0c4a281630435068608d803900b20b441b0872b039101660d780890236403c01c825b13e605cc02c81a104bb097415982b11329097647982af11d1096e08d8a7f03431b2c5d54171834204840b841a3959e049c7e541238072048c0d141c780720b940e341df85e604b20e3c2ef038e077a12bc1f31201085e2268492842317a404442058b2e02220fec12d013303dc04c41c783fa0a1410b405980b209fc10b90f2838315bc63e40df876e034406f825a8237166c04440c98cc23082055c6c30bd90226044802101ea02ac04481af1d3e29fc064811b00720974096411b840a0702064c1c70112008406480f58d8e0eb42f685d70491032604480ab007206bc74f8c9b14fd022604480ab0072046c1d18a7e811300e417885570156046c53f80c90e1e1b2c1da85cf0bc616ac12881190c5a26140444019803203d2064c0ab023629fc54a80390aae1d8c66c82e905e2028c064863f1985076e83782068237046c01c82f118e90326064826704fa37d208dc1db0ab600e4172811b015617ac24681c10806257430d8d3b040b251c256843483b702ac1228355128e0d4c21a84ad0383164c1598cc88277003c5ee8230813304ec04c41ab87c6076a0d0c90704fe2fea09ccc51031e342c29681da823727ac11f4101957a0ac408d40ab827204040558fff031e0ce43b6417180722b440b981aa815704e47ff8101040a02ac09c81a120f21b0c12f816d0b7a3ffc0cb81710201068609c8fff020200e40e081a1040b063c17d87688383176c14782110776172c36185cd0cee06c60e080d0834316ec09c8fff032e0404055817184be064c01c837902da05c41cd82c30e8a0ddc324903483272dec15782b112ad05c601c83790361040601c80ab02e204e47ff89d300ae0814291827b0af214bc1dd819315a20404055813913a63ffc02b840c832705c409c80391ffe02e40ce818f02e634a20b8c13902e206840c9423b87760a7414f805704c106ce02b820483430a3c10890fb031e)))) (q (q (ReplayFast.packedGroup 6 0x3b0206fc0a302de0f3206ac2171361022606f835501be166c01080890b9617342f180d505d608fa06ac4030d86204420182271912093a054c923123e24a449789310732249a044c08901be0d4c16840898072037c2cd80e7080617ac2f182eb06b608fc644829d01a2123c0548c2d0676095c1a982090042022418840a985da121a044c4030bd632242f180d1091e0b94147805f08ba0fbc21d8c2d0b76131c07e855705ae0ba40b0835d05ba041406a86530112084414c80a9032e00ac0268101098a021c0a68147085a1dbc3b987750f360a6c21884051639051e56a82ef04da04842a38d7881fb03f407d814709f50a7606f859b08060bac11f8c890b560d72136cad507ce03643aa8d770e5a35b212bc7490b5a2fdc20940e7869a037e073859701ce1854073835100420bac19f826d05d2190432185570c7a178c616816301be000c5ec825700722e120d9cfff03660a720ffc1eb0c7612620fec4a7126503ce01c817081cf07fc0fe82ad0bd2100c19e80f301ce0f2c0918a7e855b07fc82585e9080607f419e83cb04c108ee2538a8883ff07fc2e685cb0bc607f401082df06c107fe2f185eb03fa30b421d85570b9e04142d581ff067a08ec53f41ff8876155c2e782eb0c4617a42f581fd06c23234128830d0c720c0a0fec2e9076a17ac2f185e92142313c0c784030aae07f40ac8623185a0b7419c82eb03fe0ab20f6c1ed14f90ab659d82ac81ab155c16e80d504c5081e352829e8327064c1034369880209121b3c58d0af6100a1adc59b044e08fa0b0c45d06b605821b2c223045e35821afcd651d0a08a47244085810a124a1adc47f179d0026004806685530aa473d41d18b960d6a0c4c4630311073e7e281d0821f00840874139832e04e2082c1cf02090d760e6844086b707341e442dd80420b721acc55706dd022e019808a810b06540ce808482ab0d3c0aa81531b810d3e7358f2b02a238021a5c4d914750d0e2d78871211d098e131834f053d0d06200823e86430484190433787fa15b2199c47522950cc6029894f193a0cb62878bb30dbd0bee17d82a0859f000c61e82ce86430f04033426d84da2cea18ccd87017a37ca181cb3b15790bee17d904a85fb08bc1118d7482c311d40b0416b9cca447c746416182d60582177ce451c92394472180171c9d0b9620789c482f7065c0c7817a85c7098c14f416b82d63b146b98e491d96151c0908b3484df0bbc1ee416b84ca05ac6d08f1b04de39ea0b5c265045236820b0cecf04ca3d22057c12902d605840574085810a0c8a163c14f1c790b0e56182c7155104fe09f84be83ff41bc0ff42a99b86106c73f42a58836109c7c54299961e2bc41bf8ae281f3028c07c81690799080e10185c281ff03fc262420585320812151c931011a28ea14cc29916ea0e34528429987120e1c538421f826e0cda041c083043e25ea041c38701050a06121803684ff00e41c8425f80722a5a12dc0391525095e0248cff155e319a10fc3891315056e89d815b101508361408d52841702f413f42039fb60f92100c92512660cc447541fd87b619c414c82a283f707ec21284271e7907ee70784231c15074686e8b4d0b6902260448b56838f06a447c41b9806e166c12141a3865a27bc1c189d682930b0c4ca41238bb60a92089cc6d03b104063378101095a044a080c303020227bc1be89e2822726f417241098346290204cc193040500de12f812d01ae042404c85bb0246044c1798039150e29ec35f81b90c2a2a2c0778a250716139c01b81d1150a0b8c0a48a7882470d0412f41138212097c0968039150e2a2407b84a71501026612f81230682066c04c8ea704bd0266089910915be097c0e38109025a3f1404c91090682008408690b507fa02044e187c10871071e12f812f0259044e2cb8112825f03bc0514113825e044c12f812303373ffc53f4181807204c2089c113021207f412f4131838e2a1a089c5910b1a073c097825f025a042480181910376430c098818113ca0aa431c81fb022506062008fc500722a2453d8a77141a29f2098c5910b1a073c2d785e70bc20c54106825a825f097c0968109200a0262084c25f025a0c642cb825f041615c449b81cd0b2204242ed832b16da0802084c5e9041604c4084812f03f629fa097c13104be082c2b88937025e06ec059810900c600e40d184011f8a322c157413184be082c2b88937025e063c0e6812d17f240a4098834b0b2a0bf43178571039a0a7c089c0f3022504c6105902917f2097c2b88937025e063c2c88181080204c20c0c5db0ae207342f3800d033618cc82f413184be082c2b88937025e063c09690290bb60a7c0988bf9030200e41ff856d1f8a087c12b420b84be04b40c0820a8213097c096831904be06fc0978109068604b40c08bf90415097e12f803906b2234c5488c4b130a250480e8403068a068461889c505de0c84225844906660c14645435995be186c316840684bf17a42cb840100722a4462588d307fe15b44fe85e51282097c807901320c200441a281a1191624241a3434585e20f1212fc5910b1a082c3e48063001e3bbc5b8821e8417097c1058bfe86230c4449841a5834a0c5219bd09b06290cce0f2804905de008420185eb0bc60fe41e5848f04a2034413c89430cc50cbe1ca83c480c715c4031432d87120dec4f143218abe) (q (ReplayFast.packedGroup 6 0xeec1da8a7f05d208f2017c02f0641046e05e80928223014c2b4821517dd03d60b08d8a81c303840a981511c3503861638f5c81bb0bec1b04095805a025206dc4011d0902761dc86390255007e18a81e304a21a2200bc01308521e0400b83fd1efe25bc6da804b02423b6c2a68ad8802f0ff474a40139f7e02746ed895d0b7635743c08dc5005e005a008c01f08e60fb4008801304490276070800907fa38b46ae812100a615340e985bb1f8a046c1108158802f117423f84791c7a0734062848b1aba04840c484cb09ca110c4df80dc801316ec00b81d3001220f404e84190842002471380170a9a036c070c7811b89036e0e983fd1aba38b4090805302aa0562004c039002e027420c80f51b6200c4070854d03ba1c543da800901b63a44241811081b7002400b854d013a106407a8db10062077438a87b501c2036c2a68db10062077438a87b50e321bfc09083e1018a3dc423a811081b7027407080170a9a11740884009802e153404e841901ea36c401881dd01c205d47488db100621c640a686e50442048400480da8223168427e86650b8103d645680e1813a107420c8f750f02027420c841d1eea108471e80451272117404e841d1d3a0a7404e841d1d3a027420e8017084238f46dd82210a9a00ec7f387190dfe04fc0024017802e027420e84191eea3b8c1fe8f7f1b76257407a8e9d01c211e47c640e192ba117407040f5883a10643c08f74802f027420c81111dae027420c84211c4e0bc47a481cb0b760784785827705d6157c0bf866505c23c9400b8f7108ea03d48a5417f9e6e078478583bf02fe0d8c1708f2482ff405c156838e827f05340514111813a1084456813e80ef27f42488fd506e2124c08886950d3a01dc03c818d039206aa070c0c5005e048424582b101c104fe6ed80d788fe257204ec09d1c6a16ec1368781013a38d42148f870b7609b474c813f01ae36da09fc09d1c6a3b7c2a68e991dbe36dc0908ad881af2d241fe8f83006a3dea04ec0a301ae3db42118f8712ce3a642a5814d013a36da06bc89f01ae121474c40d7913e028c45682631dbe0ff46db81211ef63e1c06b847905e204fc7c18ce902fe0624245849309962842131c89f014622b47c3814d08ba00ec23c83fd1f0636dc7bd80c50242062424580dd099626fc221424d8bd20f1a10cc0330431091e175803684530d3419741a7835a069a10fc57904dd084600a821e839300841314083810607220aacd5d0442376a0a7c155069e382c0a78e7483b3156451940cf80720a0a03fc24d097614d403f845913ba033a012c4b3083a00920e0c4270115016e1148053006205640ec8ea90e221294667405783ca0124059805700b6091a0bec197031e05f20d1d069062d067e0d18210811700cc045412f8802090a066c2f5019a0eec1da8a7e819b0cb42ce82f304e20cb40978015033e1ab434d81990d5201741498495038234d423e80cd06b20a62138c209010e11742428270865b0bb46808048861b380c1868e0a80db409c036417f8376409c0bf4319808a30ba186cb491c1103e60ce80f9209500fe2d5803e860f34ec4ae43038b02449c2528bbc857b02240df40658916014c4a7832d00c908e646982bd02e102d62a480b518a50276090809c840708e4807408b8a8a00e4045851904050bf61a8832e85df19341c28c8085bf109c68142ad8e461d1a0afc23902bd044e2a68112820331c40808e8f083a3a2a125c4e909ca2c4a11bc4eb09ca2c920dfc245006d069636185530ce2172c2f083db034904a602185db1739043611b81bc81ef28ec125897501ee043451c84a11a2a28f2086c24b12ea043407b8129025a06fc1a982de81ef0ab412580f712e90ab651b8a3b049625d4253849b147a28e431683570b89092e1568a3d147612a412542dd820e17b2125c61b146d086e35d86b7164d081e641824b182101562b4805483ff1a5c10d41639faa12541038c8482bf08d40dc4159806225fa083c10707760ed453f8107011201240f282eb0681041e0838401011104c62f18278820f008417482eb05da155c08380a3086602241fe88ad0bc642e4674861f0c3611e44e78c2d0b9e124c2f584090b5607fc16e833b0605041e2ab82eb0042041c19d835501120ff42f1823f0bd605640e8835d0c4630b42d785ad07d611e404281fe820f155c17682eb05ae0ba4098861f0d0219ec33881830112178c1f680d1001e06f40838b3b05de00e45438a25121a29d40af8de505220c62098c55705d6008404483fd0876178c1fb8c2d0b5616bc2d685eb02c6034401c862307d611e41378085167604c216fc03905bd0bbe2d7834307ed0b7e33f8a24820f1a740de82a1020e065c1b941a9a17202220abc1a9011a055a16ec0d1061a0f52167caeb15d212b44d342ad895a28ea152c47307d90a760908dba85370eac57e41f187a2014c3684055852201540f840fd9202088407e427ba16a05c207ec27b01f907367c68e3908523e3a02fc1cd00be00a214cc69b217509c601c82ce84db0a942108f6c838f071c7138e41084638f20e3c1c71ef210947c841c78852109c7ba4127963a0d2c582411b84e2049c08d8270834f069c0e3425784ca255421e424f86b6089c181421785fa329a0b0cd8f084636320a3cdb3060e36b2080c42308323a5a07ecdb31b5a10846ab40e78072) (ReplayFast.packedGroup 6 0xcf41a98e93079601ac0c040af85d601e204bc9410202025c0908265028d01e61ff81b920d202bc03a80791ffe32147eb82e1037d02be1ff80a121e200da00ec3ff00420bb40dc80af003a413a057d06905ea01d403c8fff048a045204cc06907fe0aca048c61f087501b614a813c803709741b086cb05b9005600280e30242030c07a400f86f2024430a82870d86425400a801f001e006c036812305c615c430f812b019e096472d84a7130d01b684a8a7e80bb0084195401f8312008430f806d003e42e40ae82bc803f02bc0d580af006e0e9c02e8ce9216202bc07c806d0c3e187430a860d00420e9416b8361063a1b0c344801f102215c40b6405d815e03e4036861f0c2a0e9433e867302de0594219812505ae0d8404c872b00b9026609a8098824b02bc01b40f981de04b4036861f03521b0c16b8d4101de01b41d380af074a03e40ff90b10082056c0cd40f980da06ec30a861f02ca03e409280f280db0e9c0a580ef00d906ae17680368313091c057c61f015d05660c486da812b025420340af815e185416840af874e23f407781590d0a06ec153817b015d05664b383530259054649882b5150d052e01c861f0c2a2a4208cc2850d860b72034c1070372054403490550bd2178c2ab84330b9e16ac0ac40698bd20464175861b15be18b403482cc823317a42f1823f048a052c2d5811882b31b1c1228159037104ae2a9812b0629069620b808083330a8c582411b807200b408d408f811e03da0c8c429010106362118080831300e428385011615061620c808082ff0c4c18781b882eb0c7c01b4135837a04d20a9c5cd0b96054a0b6cf95080505a601c80f682c3109c040415f84f62a4203fc23f05ca0912001c00300fd007e001801e81f3000c07c415d80060692098c003026102be00180ae81bf000c06f4099800602620acc00303890556001827882a7000c1184119800604620a8c00303a1052e001835c827f000c146411f8006047a09bc00304a104be001820e8257000c0f5412580061cf2068c00301a103ae86a844909810076001815d01d605a400e40db89ce06b484b9007143d032e53d8c5b150d016602c80ca819b0ad449a40cb81ee090414d40b78bb604dc2c8858d030a0842040c081016e0d5401c80b701020d4c4a04081819602dc2cc8adf0c5a00e4040816c819700e4583808119c502562ce8acc809b0fac0264081816e0fa400180b70b36443c04a85db004200e412181f503f201a40f38b0701962c24040861f04f205c2065c039016e443c5778b05094e013c57f908b01ed02de1578c93016e00e4671404f89ce013a05bc0b70b2e00e458380cb012a00e41578b09027a16ec06680d399b203da066c039160a0bbc17e8ae0819700e430a8b06816f00e45834095816e025412f8039170e2c2204ac039160a025405bc03903d9025604a825f029600e4114892701ee41cc570409584be324c160408b88460b6a03bccdb1acd01ae59d8077045a01aa03bc07716763604109806a80ef2cec115806b85d630c2024cc851faa41a2003c0491d0a001c2008e7a809301ac72480491d0e15fc1af80771b86022c533407780d639246b280310afe0d7c03b808b0eb101de0358e49000e39ec02480771d0d022e38986d30e321b9438886cf00d639246b280310afe0d7c0248e870a9a001c73d83fd060639f203bc2730692397a035c0071cf6036c6b2822f00923a1c2a280071cf6158402583fd07da39f466087ab0d9e335423c8e80800f3594024806b1c92001c7438e850382370c0458419001639fa003c06b1c92012474380070832109c73f8dc3001701ec02180a0800f01ac724803900923a1c2a587ad0ebe1bc40058dc3017a001c04a400b80923a1c2a587ad0ebe1b9c0358e490406002c73582191cb101ae01c822100060124743886d08be30f4233842308323a0422e8dc31d0601fc73f4007800e24f411580ca80cb08844364049809200e44938d65017a370c05185e921460abc12f840902520224122405580620192024c04900aa17a4742405580aa022473580390afe18fc0358d65006e04b40df8125048604a417089b30c360ca4203406b87e201560018039002a1564022840107fa2f8485c8d6516e23a1473e8e7f045e397c03985a700aa396445684791d0230ac03b848b162e33c44c883f68093370c6b2802d017a00e40248e7f0552107c1fe84011d0639f474289f9045e392415f8b49016d01260018dc31aca00b405e8285007200542d685e91d0a08bc024855907fa076473e8231057e24c425089328093370c73d8425088e3a0a005c235201d000e0058003009207941dd83b5047e29fa001c0030092079480e82eb025d002e20080038016000c2bf86ad0d360b72005c04903ca06e2001c13f0256000c0358cff001630142f482de8017021c0668151001501ae06985e9076e1ab402481e501a62b94095819103320eec1da8cbb007214541488cef15962b241b1837d19ae01ac07b40d380920edc1dd8153010e033489580d3001600e40a88cbb1606335a0a9c13f00060eec1da8347183904ae095813f87760ed412f412b827e04ac0018049076e0eec1da81530016021c2138a7f041217a41038c7f0d4607a465f871105223edc4e683ff1a55054e095815187760ed40af8a7e827f01240f282e7037104ae178804903ca))) (q (q (ReplayFast.packedGroup 6 0x1361aa81af0b360b74361869300720cec1a982eb069a018457c89b1164a243c052837f040a2ba40a082cb1f323ebc25582d5059207dc589804d064d01861aa81af0b360b743618353069a041c01c84ad136a26a4020801e80bf0c1462c405b811a023a028c015080500ee01d8ca300cd0066097830b00310126834848f0091003636390790bb6186c028852d0a4a14d4006805b00fa04dc31682cc80b71b1c16e405180421b1c16e824c8083166c19a810f0072010404085c704ea26c2020c041036a0ef41df83790b3641e4359833512e629142ed810f0072020c0cf89a513623e6415c82c901aa14343cc8737060207941508123064a010c0a04041807223aa00fc0391da9006e030801f1cda006c06b8e468037358c01c801f003639b200fc01f1cf217a473b80411b82007c73c8d630bc606e40108081017a08bc20d80511ce239bc2d690690af605545b94041808206fc00f85e91cf10106030801f1cf2010c2ad8129050a17ac08f81b90d3a015c06f817f0325007e007801f02c23704122804100f6016a020c05b02c23704021801f15da0c6c6b18e7700821d5c369824312a639bc834805f20160c8c22882e10285007e18d8d6302c23704040801f03e6391c02087551f6e0ffc737900f046a395c08881e11cb90186030807700e637042008d6307fa257473b802d017a39bc11782bf091601aa03bc0731b8239d47368425010101860078d631c8e01cc6e08e7506d201842128e6c8037100400d85491ced01ce73a80731cda01dc0398e6d1cea2f840d28e7080ef063473c40739cea0c647388d63080239dc02280651cf242e45b88e5d0b4e01cc01c80770ece1ca438d82550cbe391c7dd82e106c6398a03bc3fd1cde358c66a806b88f239ca032c41d0101018e30f81d880c300e40328e6c80b7061473840418a960f941f3801f88ba007c73684270832108c6e08e711cea000c0f7401f92ba15747238f950a9a37046b1828b00370ff42008e6f00b639da007c00f00f2006c01c8a87001e324c623401b8042006c00786cb19260a14030801f072a0102030c00f0d960254142803900c224cc155839515a601061e290a100820b72030c00f192600e45cc803905562f0400786cb050a0e541e282dd001e1b2c1ca90a10083062c05b401b801e00e4069814d0146006a00fc03919a1006e0078c93012a00e4167800f0072324c04a808111a62a440d3801f09ca006c49989b3161a023403080ad01b6356c05f8b2709da1bcc62a8b1e803f04cc1d781a7029a26c40cc89311616018405680bf0de61bd40ac87030206047456d8157217e049a00dc00f0072324c04a8081152212b4475808d01b6187c4da400f850a00e400d801f01ee010403585e900ee0424200809717f24184031803701660d8400780810c3e3f1412580fd0195025e1428a7f008201dc06e81b880ef0a1400d86c314fe01dc010806b0176039401b810d01a101de1428a7f0176010400d8021007209840c7819d017201dc04e817101d2234a03bca7f00d6006c3618021050a307c32b8591036101ae00d8119006d010600d8021050a165c04b401b80361b1c53f8021050a165c2f6843b185a155c082831505a606ca00dc03900822be401c804115f6129c00d40418072010400d8151007208ea020c03902a20ad400d803903f9006e067801b1a7e026403b801b019e00e40208a8900722a2c061810b007242fc7ea80b11509010600d8099021601dc0678039008201ac15a80af125a42fc7ea892f016310dc05889cf01ed02be01c80ae813300e403b8099018e010415a80af1259031e04c807700722a24061ca83015f12840a840998072042403b801b019e02bc07b80c301322a2a061c03902a200e4035804f01ee02be0788e9280ef006c067803915f601dc0788af909423a4c57a407780722be401c80f715fa2bec00d80cf14fe0a1484b87950f12128457a8a2701022bc401b82bb15ee42fc8448449043e037200dc039003603dc03b8afb15fa29ec49289a90d6a018457c8081018e2bc203bc03901ee068403b89350133013c0a8407780720ad4625406b8072033457e40418072256415a8afa803700e462580af0bd6033c07d80990102053453f806b006e006c175830900ee030c87f80091f8a0c140cd84ef05d20102061c039045e088c6bd8d6f0a8a030c16c8217066e234a057c099050a0b7401b409980720ffc0b98036812f054c13e4095841201e61a8803680ef0d9403b4069829e05a2011c039063e2ed40348175004601e408780e70402096c256826a80ff3f5c1fd8577034501e6034831f176a09fa034c31f02ea186c36380390129008e2cd8174803b165c03482b2802b028c1fe8079011200741ff8099174202bc66c80e3049e0054104807f0bb641e44f982e9004600ae16b8f98804702240a680a100561224597801f063e0b4422e862113a20b5c20880391282092404b8333004603d4725839302d503d656a8c448047048412b8d751aee29b46bd401581320ffc1fe8079086602bc00e80e3049e0fe466c8089165e2e8400f9109029a0d8472980f50db20b942ed89f3014200ac0118217022e3f54168808108ba435423a83e7082204043af87010029008e1b081171faa2ac40ea90d505d211d42088023058605242568aa281eb0d8416b872a81c702641ff801d00f2) (ReplayFast.packedGroup 6 0x3e04773802d817a24c447584a3066100062cd802900de0534104801f007e24c46de802d01261bac3708001024212a47508483125500fe2cd801f017a36f2014c0810052002c2cd8209003e00246438f8b011e390417583fd00e2016c0168ee71f02070c0f880c1107a0cc402a848907b23e3a014c00b0b363f1401380490bb63ffc18285ff00c6065c064909b00b2001a013c59b050a00c4023805d0081002e00580810b36007c0148013004e00c401c803e804f002c040859b005200c4104814d004e005c1f4895d0046117407d80671b39009e2cd801f00463cfa005c0430052002c8458079004e03ca021c0310146002e040801f0b36023c0e389650372166c201906f00d2002c642804904fd00fe02d819911d612b4251893305f224b2014c06b07d10096043859b080600941a483cf01460074174807521463ffc1a98040804b166c00f8013010100861ef801f0b3600d456f8081035e322c0fd8fc50486100c01f82270042076c02f829f097600a2010c3ff20de01fc1708244801741a47ea82c50a35000e01080031b26015c6b8800b1b322d246cd802500ca365a012c0031b26012c18c8d528017012c6a980571ae2000c6c981e11b0610046ce8545115a0bc46cd800b0cce09dc01280428097021c0018d9300ae35c4025896f00d9015e0018d93080216ec0e98061130a015a030c0031b2604ec1a480a680af01dc6ce80031b261e0400d83fd016a3652021c3191b2d000e0018021803e367a001c0210086366c00182f51ae2020c00582890116010c2358d9a808700840018bc5030a365a010c3df00e5000e1ef80730036020420c84231b2e366c010845d08d2000c6cc402187be01840dc80810832365c03d80430846366c02b80210182027c0a6831b0036152c83d40838102108c0bc8d9a80c300e40398d711b26006c04180611b35020e6c98077010210646cb80831b3235c46c9898508bd01ce2dd820d010101b66a981911b3501a6006813e80c7007c522405d803e3a7a027d0c1003e2622015c02b0063003c1a98077006204b2024c01f027900a60ce8494804300840144047803e1802005c04700ee001c2a280491b42002c6aa804f1ae6088c4e487130da60ff46608da2809f02040248da100163554214895d08fe369a024c00b1aaa02042138046801701dc003800b1ae6007c6d580390446013c6d380810092368412984190e3236943ae8bc508de075a024c049009f01dc003800b1ae6088c01c804f1b42003c12283fd05da025c6d1404f803e06346d5400b808e02040058da5083210746d08049915a369a023c01f1b5500fe1b381b8807b166c01ac01f221100c617a81be800f00c479681071ec200f4023878100623cb40838f6100e600fc0038da9007a0ff47a780111eb200d4040403f800e00f4043804e807b386c01f8319007a386a01fc0311e5a041c0398f608063020401f80491e92109c0188e1a809f03840c18168809300fc6d483fd1e9e014c0248007129a3b3c4ae808100120c6470d803508523d642398f5c80930bd4546800e808f05847a4403d9e9200c6040803f08463d74004807b14c6001c01e854b01063d64062846907ce1d7c38d8c49013e36a402180311d9d00fe00f8f60806f00e40af401f820e00dc0248559020e166c122895d0c3e1d8c0318d3b028a012c0358047004200e400f82a5010a234a00fc03900421564083859b048a257430f8c2d007e02443b180631a7605140358081009e01741888f9f046e03dc07d801f02fa3ffa02ec0390b3609140358bb50eda08a407b818b031e08dc261806d1f3e02a2027c1070b3609144ae8d3b028a090c1a28039072207d402040498bd2100c023c0470bd2041c8348280808f00841fc8131020e17a417b843b02ce013c21d85e9020e17ac2ab8b73006e0a0409b8763048a012402380ed0391013e083812d08760fe40108557011200fc02e804f07fa041c01b8095037201442f5817b01a23ffc024404f812a041c01b804f0bd20bdc05184fb048a0f14034872504fd013e1fc8107004211242ab80890b9e16b407f8195032e013c0dc4095820e00dc08385e90129025e05a8006812b0bc4122408f8012317a028c59b00a1023677d8de9084e3bf2044c61f0ec5019e033801a810711d4001407d81de0a5a03cc0ef1d25009e077802680ef166c007407380120202034c18300d1004e0098e4080d7010c051828516e23eac171800f003a0bd41758187003d019e029802e80c3108c4ff403180620872027c163092501367208013038d007e073812d003d0106073801f803e00e4256890e801b166c006402b820e010401c802b13662c8c007859b063e0a1474f80ab15f62c9c02682750101013601c831f001e166c14280ab164e3a7c57d804f01ee086c83c8933036e099c7cc82b906760bac56e810301020c9427181e505fe1432020c02b06f200e4591800f0b360c7c142834d05ba2bec34a86930d86316c5938a9111a6131c26680eb163d00ae1748285001e166c16e86c306760d3401c80611f5e07940208adb13622be403380a500560812020c0611f5e12b400781e5050a166c16e86c306760d3401c89a9134a26d4020804d08120222030c285001e166c16e86c30d260d3419d831f007201840cb81e502720dd41248067813612b456d826915f1018600782eb0649)) (q (ReplayFast.packedGroup 4 0x1e000800507d20ba4051859b002a007401c803519d2125c11c400580d60002001c0510003001c1758027001a166c024804f000a000c0008027051e082400f808119163f1404680211e72380c05e82b6800f002c1f44005807200c41c84001804e002c1fe804f07be00342cd80630092000400f808106d20044002803907220c4407b800300b608dc7028e0f000e0c32002c00b06d2257422e83fd0412053400480fb0006006c090802f000a014c37d8e050dc2147a008c00b060e0da2005c027001a00aa004d08b0045001e4a98fc119a90006000800b002a0092000c0810072166c00f80011c82013400980091c4e35742cd801f1c823f146fa85a30a9600a40a6800b041203640198dc502ee03bc00390a3039e00441758dda802330f4089866503bd0006005859b003e00047e2800900750006014800b0b360824000842700220ff46d88f0b002e299c01e8ed6802f01bc1fe859b1b62053438c86ef023500462cd8001084e10a4014800b0412005c00882eb00fa36ec0168ee2807b08cc1058ef4802f005c7b240118b3600040048403001600441a9835511a600f424840018b36007c0008f128077321c04782eb07fa3e0401d87811d4100ee029801f0b363b9c104812100750006014800b0b36082400f8001038e0ff41758dbd00fa) (ReplayFast.packedGroup 1 0x1e0004001801d0b3600d400a80368007000c17a82ed07d1000e0008003008a166c01a8015000a028c003847302de124401880190141))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25191 : (runProg 6 (evenMask 217) (s25191,get4 s25191 0) p25191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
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
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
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
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25191 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z965,(R (R Z5032 u103 103) u112 112),Z965,Z965⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6054,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2956 113),Z6971,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4362,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1090 24),(R Z5201 u86 86),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2180,Z6228,Z2180,Z2180⟩,⟨(R u122 Z3220 122),Z7122,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z512,(R (R Z4752 u72 72) u86 86),Z512,Z512⟩,⟨Z1363,(R (R Z5384 u86 86) u102 102),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6524,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,Z7435,Z3420,Z3420⟩⟩,⟨⟨Z721,Z4914,Z721,Z721⟩,⟨Z1508,(R Z5801 u102 102),Z1508,Z1508⟩,⟨(R Z2669 u56 56),(R Z6776 u68 68),(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3703,Z7794,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z982 24),(R Z5053 u112 112),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1934,Z6094,Z1934,Z1934⟩,⟨(R u122 (R u90 Z3011 90) 122),Z6993,(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z4528,(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1180 u88 88),(R Z5254 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2248 44),Z6282,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3255 127),Z7170,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4786 u72 72) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1399,(R Z5411 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2524 49),Z6580,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3505,Z7588,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),Z4936,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u90 Z1538 90),(R Z5843 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2706 49),(R Z6829 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4194,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u68 68),Z5090,(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z2099,Z6134,Z2099,Z2099⟩,⟨(R u122 Z3101 122),Z7034,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z406,(R (R Z4636 u103 103) u112 112),Z406,Z406⟩,⟨(R Z1260 u26 26),(R Z5308 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z6402,Z2344,Z2344⟩,⟨(R u127 Z3291 127),Z7235,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4811 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1425,(R Z5495 u112 112),Z1425,Z1425⟩,⟨(R u113 Z2540 113),Z6664,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z7688,Z3591,Z3591⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),Z4961,(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z1629,(R Z5962 u68 68),Z1629,Z1629⟩,⟨(R Z2775 u56 56),Z6889,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨Z158,(R (R Z4280 u86 86) u102 102),Z158,Z158⟩,⟨(R Z1072 u86 86),(R Z5164 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u44 Z2138 44),Z6184,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4716 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5354 u86 86) u102 102),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨Z2361,Z6456,Z2361,Z2361⟩,⟨Z3352,Z7270,Z3352,Z3352⟩⟩,⟨⟨Z704,(R (R Z4874 u72 72) u102 102),Z704,Z704⟩,⟨Z1445,(R Z5694 u112 112),Z1445,Z1445⟩,⟨(R u113 Z2577 113),(R Z6731 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3642,Z7730,Z3642,Z3642⟩⟩,⟨⟨(R u90 Z905 90),Z5000,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1733 u36 36),(R Z6006 u68 68),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u120 Z2886 120),Z6920,(R u120 Z2886 120),(R u120 Z2886 120)⟩,(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4092 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5037,Z970,Z970⟩,⟨Z1880,Z6062,Z1880,Z1880⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6976,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z249,(R Z4456 u112 112),Z249,Z249⟩,⟨Z1094,(R Z5206 u86 86),Z1094,Z1094⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨Z3227,Z7128,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z543 79),(R Z4766 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1369,(R (R Z5389 u86 86) u102 102),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6540,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7442,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z741 15),Z4919,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1515,(R (R Z5807 u102 102) u112 112),Z1515,Z1515⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6791 u68 68),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3733,Z7813,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4148,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z5062,Z986,Z986⟩,⟨Z1944,Z6106,Z1944,Z1944⟩,⟨(R u127 Z3045 127),Z6999,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R u24 Z1187 24),(R Z5264 u112 112),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u44 Z2255 44),Z6302,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3259 127),Z7190,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R (R Z4791 u72 72) u86 86) u103 103),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1403,Z5436,Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6592,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,Z7633,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z760 15),(R Z4941 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1550 u86 86),Z5856,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2727 113),(R Z6836 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4232,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z5131,Z1025,Z1025⟩,⟨Z2110,Z6146,Z2110,Z2110⟩,⟨Z3124,Z7042,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z434 65),Z4668,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),(R Z5315 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2349,Z6414,Z2349,Z2349⟩,⟨(R u127 Z3297 127),Z7240,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4836 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1429,Z5508,Z1429,Z1429⟩,⟨(R u49 Z2545 49),Z6702,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3602,Z7694,Z3602,Z3602⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4980,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),(R Z5970 u68 68),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2779 u56 56),Z6901,(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3875⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4296 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1078 24),(R Z5179 u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2145,Z6194,Z2145,Z2145⟩,⟨(R Z3198 u58 58),Z7101,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z489,(R Z4734 u72 72),Z489,Z489⟩,⟨(R u122 (R u90 Z1327 90) 122),(R (R Z5359 u86 86) u112 112),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨Z2366,Z6470,Z2366,Z2366⟩,⟨Z3372,Z7296,Z3372,Z3372⟩⟩,⟨⟨Z708,(R (R Z4890 u72 72) u112 112),Z708,Z708⟩,⟨Z1478,Z5707,Z1478,Z1478⟩,⟨(R u49 Z2610 49),(R Z6746 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3661,Z7742,Z3661,Z3661⟩⟩,⟨⟨Z934,Z5007,Z934,Z934⟩,⟨Z1737,(R Z6018 u68 68),Z1737,Z1737⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6934,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4100,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z974,Z5042,Z974,Z974⟩,⟨(R (R Z1919 u102 102) u103 103),Z6070,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u122 Z3002 122),Z6982,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨Z267,(R Z4480 u102 102),Z267,Z267⟩,⟨(R u24 Z1130 24),(R Z5213 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3247 63),Z7134,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4772 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1382,(R Z5397 u86 86),Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6556,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,Z7484,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z745 79),Z4924,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1525 u26 26),(R (R Z5813 u102 102) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u120 (R u100 Z2685 100) 120),(R Z6818 u68 68),(R u120 (R u100 Z2685 100) 120),(R u120 (R u100 Z2685 100) 120)⟩,⟨Z3741,Z7849,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4172,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,(R Z5073 u86 86),Z990,Z990⟩,⟨(R Z1999 u40 40),Z6118,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z3056 127),Z7010,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4593 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),(R (R Z5281 u102 102) u112 112),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2295,Z6316,Z2295,Z2295⟩,⟨(R u127 Z3263 127),Z7200,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R (R Z4795 u72 72) u86 86) u112 112),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1413,Z5459,Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z6608,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3557,Z7644,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4948 u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5871 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6845 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4254 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1045,(R Z5144 u112 112),Z1045,Z1045⟩,⟨Z2122,Z6158,Z2122,Z2122⟩,⟨(R u127 Z3151 127),Z7047,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4680 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1315 90),(R (R Z5323 u86 86) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2353,Z6426,Z2353,Z2353⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩,⟨⟨Z689,(R (R Z4850 u72 72) u102 102),Z689,Z689⟩,⟨(R u90 Z1433 90),Z5607,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2568 113),(R Z6716 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3618,Z7703,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4987 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5984 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2806,Z6906,Z2806,Z2806⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4308 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R Z5189 u112 112),Z1082,Z1082⟩,⟨Z2154,Z6202,Z2154,Z2154⟩,⟨(R u122 Z3208 122),Z7110,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨Z498,(R Z4739 u72 72),Z498,Z498⟩,⟨(R u122 (R u90 Z1332 90) 122),(R (R Z5365 u86 86) u103 103),(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨Z2384,Z6484,Z2384,Z2384⟩,⟨Z3380,Z7350,Z3380,Z3380⟩⟩,⟨⟨Z713,(R (R Z4900 u72 72) u112 112),Z713,Z713⟩,⟨Z1495,Z5736,Z1495,Z1495⟩,⟨(R u113 Z2624 113),(R Z6752 u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3672,Z7756,Z3672,Z3672⟩⟩,⟨⟨Z940,(R Z5022 u102 102),Z940,Z940⟩,⟨Z1783,Z6032,Z1783,Z1783⟩,⟨(R u49 Z2932 49),Z6940,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z978,(R Z5047 u112 112),Z978,Z978⟩,⟨Z1930,Z6086,Z1930,Z1930⟩,⟨(R u122 (R u90 Z3006 90) 122),Z6988,(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z272,Z4508,Z272,Z272⟩,⟨Z1174,Z5236,Z1174,Z1174⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨(R u127 Z3251 127),Z7149,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z562,(R (R Z4780 u72 72) u112 112),Z562,Z562⟩,⟨Z1390,(R (R Z5404 u86 86) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6564,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3495,Z7572,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),Z4930,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1530,Z5838,Z1530,Z1530⟩,⟨(R u120 Z2691 120),(R Z6823 u68 68),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4184,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1011,(R Z5082 u86 86),Z1011,Z1011⟩,⟨Z2084,Z6126,Z2084,Z2084⟩,⟨(R u127 Z3063 127),Z7024,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4608 u102 102) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1235,Z5296,Z1235,Z1235⟩,⟨Z2319,Z6336,Z2319,Z2319⟩,⟨(R u63 Z3268 63),Z7219,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4802 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1421 90),(R Z5479 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2536 113),Z6624,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3578,Z7650,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z768 15),Z4954,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5954 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6861 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4266 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1064,(R Z5159 u102 102),Z1064,Z1064⟩,⟨Z2134,Z6170,Z2134,Z2134⟩,⟨(R u127 Z3162 127),Z7057,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4696 u112 112),Z472,Z472⟩,⟨(R u90 Z1319 90),(R Z5345 u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2357,Z6440,Z2357,Z2357⟩,⟨Z3325,Z7255,Z3325,Z3325⟩⟩,⟨⟨Z694,(R Z4857 u72 72),Z694,Z694⟩,⟨Z1437,(R Z5659 u112 112),Z1437,Z1437⟩,⟨(R u113 Z2573 113),(R Z6723 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3635,Z7720,Z3635,Z3635⟩⟩,⟨⟨Z887,(R Z4993 u102 102),Z887,Z887⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5994 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6911,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,(R (R Z3986 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4326,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1086,(R Z5196 u86 86),Z1086,Z1086⟩,⟨(R u122 Z2170 122),Z6220,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3213,Z7116,Z3213,Z3213⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4747 u72 72) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1341,(R (R Z5369 u86 86) u112 112),Z1341,Z1341⟩,⟨(R Z2397 u112 112),Z6504,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3412,Z7423,Z3412,Z3412⟩⟩,⟨⟨Z717,Z4909,Z717,Z717⟩,⟨Z1500,(R (R Z5789 u102 102) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2635 113),(R Z6761 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3684,Z7766,Z3684,Z3684⟩⟩,⟨⟨Z950,(R Z5027 u102 102),Z950,Z950⟩,⟨(R u100 Z1799 100),Z6040,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6959,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,(R Z4060 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4085 u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R Z5034 u103 103),Z966,Z966⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),Z6056,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u113 Z2958 113),Z6972,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4364,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1091 24),(R Z5202 u86 86),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u122 Z2181 122),Z6234,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u122 Z3221 122),Z7124,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4753 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R (R Z5385 u86 86) u102 102),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6526,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,Z7436,Z3452,Z3452⟩⟩,⟨⟨Z722,Z4915,Z722,Z722⟩,⟨Z1509,(R Z5802 u102 102),Z1509,Z1509⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6781 u68 68),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3704,Z7805,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z5056,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1941,Z6096,Z1941,Z1941⟩,⟨(R u122 Z3012 122),Z6995,(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4532,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1183 24),Z5256,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u44 Z2249 44),Z6286,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3256 127),Z7176,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4787 u72 72) u86 86),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1400,(R (R Z5413 u86 86) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2525 113),Z6586,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7591,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),(R Z4937 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u90 Z1539 90),(R Z5848 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2707 49),(R Z6830 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4208,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z5091,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2105,Z6136,Z2105,Z2105⟩,⟨(R u122 Z3110 122),Z7038,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4644 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1262 90),(R Z5309 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨(R u127 (R u120 Z3292 120) 127),Z7236,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4812 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1426,(R Z5499 u112 112),Z1426,Z1426⟩,⟨Z2541,Z6668,Z2541,Z2541⟩,⟨Z3595,Z7689,Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4962 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),(R Z5964 u68 68),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2776 u56 56),Z6890,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3868⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4284 u86 86) u103 103),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1074 u86 86),Z5173,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u44 Z2140 44),Z6186,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3175,Z7095,Z3175,Z3175⟩⟩,⟨⟨(R Z484 u26 26),(R Z4720 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5355 u86 86) u103 103),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2362,Z6458,Z2362,Z2362⟩,⟨Z3355,Z7287,Z3355,Z3355⟩⟩,⟨⟨Z705,(R (R Z4877 u72 72) u103 103),Z705,Z705⟩,⟨Z1452,Z5696,Z1452,Z1452⟩,⟨Z2594,(R Z6736 u68 68),Z2594,Z2594⟩,⟨Z3647,Z7733,Z3647,Z3647⟩⟩,⟨⟨(R Z913 u86 86),Z5001,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1734 u36 36),(R Z6008 u68 68),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6921,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4093,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z971 24),(R Z5038 u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1885,Z6064,Z1885,Z1885⟩,⟨(R u122 Z2997 122),Z6978,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z261,Z4464,Z261,Z261⟩,⟨Z1095,(R Z5207 u86 86),Z1095,Z1095⟩,⟨(R u44 Z2191 44),Z6248,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3232 63),Z7129,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4767 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,(R (R (R Z5393 u86 86) u103 103) u112 112),Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6546,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7450,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z742 79),Z4920,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1516,(R Z5809 u102 102),Z1516,Z1516⟩,⟨(R u120 Z2678 120),(R Z6808 u68 68),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3735,Z7815,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z35,(R Z4156 u102 102),Z35,Z35⟩,⟨(R u24 Z987 24),(R Z5064 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R Z1948 u40 40),Z6108,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3049 127),Z7001,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4550,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1188 24),Z5266,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u44 Z2258 44),Z6310,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3260 127),Z7191,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4792 u72 72) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1404,Z5443,Z1404,Z1404⟩,⟨(R u113 Z2529 113),Z6594,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3546,Z7639,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4943 u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1553,(R Z5858 u112 112),Z1553,Z1553⟩,⟨(R u113 Z2731 113),(R Z6837 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4236,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1037,(R Z5134 u112 112),Z1037,Z1037⟩,⟨Z2112,Z6148,Z2112,Z2112⟩,⟨(R u63 Z3127 63),Z7043,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4672,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),(R Z5316 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2350,Z6416,Z2350,Z2350⟩,⟨(R u127 (R u120 Z3299 120) 127),Z7242,(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨Z669,(R Z4838 u72 72),Z669,Z669⟩,⟨Z1430,Z5591,Z1430,Z1430⟩,⟨(R u49 Z2547 49),Z6704,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,Z7695,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),(R Z5978 u68 68),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u120 Z2781 120),Z6902,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3879⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z4298 u86 86) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1079 24),(R Z5183 u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u44 Z2147 44),Z6196,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3200 u58 58),Z7107,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4735 u72 72) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5361 u86 86),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨Z2368,Z6472,Z2368,Z2368⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨Z710,(R Z4892 u72 72),Z710,Z710⟩,⟨Z1481,(R (R Z5721 u102 102) u112 112),Z1481,Z1481⟩,⟨(R u113 Z2621 113),(R Z6748 u68 68),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3665,Z7744,Z3665,Z3665⟩⟩,⟨⟨Z935,(R Z5008 u112 112),Z935,Z935⟩,⟨(R u100 Z1753 100),(R Z6020 u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z6935,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z975 24),(R Z5043 u112 112),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6072,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u122 Z3003 122),Z6983,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨Z268,Z4488,Z268,Z268⟩,⟨(R u24 Z1135 24),(R Z5218 u112 112),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2237 u108 108),Z6258,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3248 127),Z7135,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4773 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1387,(R (R Z5399 u86 86) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2511 49),Z6558,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,Z7486,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z746 79),Z4925,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1526 u26 26),(R Z5816 u102 102),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u120 Z2686 120),(R Z6819 u68 68),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4174 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,(R Z5076 u86 86),Z998,Z998⟩,⟨(R Z2001 u40 40),Z6120,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4596 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u24 Z1196 24),(R Z5283 u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2300,Z6318,Z2300,Z2300⟩,⟨Z3264,Z7215,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4797 u72 72) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1414,(R Z5460 u112 112),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z6616,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3559,Z7646,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z765 15),(R Z4950 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5890,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6846 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4256 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1046,Z5146,Z1046,Z1046⟩,⟨Z2130,Z6160,Z2130,Z2130⟩,⟨(R u127 Z3152 127),Z7050,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4686,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1316 90),(R Z5325 u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2354,Z6428,Z2354,Z2354⟩,⟨Z3320,Z7249,Z3320,Z3320⟩⟩,⟨⟨Z690,(R Z4852 u72 72),Z690,Z690⟩,⟨(R u90 Z1434 90),(R Z5623 u102 102),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6719 u68 68),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3620,Z7706,Z3620,Z3620⟩⟩,⟨⟨Z864,Z4989,Z864,Z864⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5988 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2820 63),Z6907,(R u63 Z2820 63),(R u63 Z2820 63)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4312 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1083,Z5192,Z1083,Z1083⟩,⟨Z2167,Z6204,Z2167,Z2167⟩,⟨(R u122 Z3209 122),Z7112,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4740 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5366 u86 86),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨Z2393,Z6488,Z2393,Z2393⟩,⟨Z3392,Z7351,Z3392,Z3392⟩⟩,⟨⟨Z714,(R Z4903 u72 72),Z714,Z714⟩,⟨Z1496,Z5737,Z1496,Z1496⟩,⟨(R u113 Z2632 113),(R Z6753 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3675,Z7757,Z3675,Z3675⟩⟩,⟨⟨Z941,(R Z5023 u102 102),Z941,Z941⟩,⟨(R Z1786 u36 36),Z6034,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6942,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5049,Z979,Z979⟩,⟨Z1931,Z6088,Z1931,Z1931⟩,⟨(R u122 (R u90 Z3007 90) 122),Z6989,(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨Z273,(R Z4520 u102 102),Z273,Z273⟩,⟨(R Z1176 u88 88),Z5240,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2243 44),Z6272,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3252 127),Z7150,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z565,(R Z4782 u72 72),Z565,Z565⟩,⟨Z1392,(R Z5406 u86 86),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6570,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3496,Z7578,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),Z4931,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u90 Z1532 90),(R Z5839 u112 112),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u120 (R u100 Z2692 100) 120),(R Z6825 u68 68),(R u120 (R u100 Z2692 100) 120),(R u120 (R u100 Z2692 100) 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4188,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5084 u86 86) u112 112),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2089,Z6128,Z2089,Z2089⟩,⟨Z3068,Z7025,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z343 79),(R Z4616 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1247,Z5297,Z1247,Z1247⟩,⟨Z2326,Z6338,Z2326,Z2326⟩,⟨(R u63 Z3270 63),Z7221,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4804 u72 72) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1422 90),(R Z5486 u103 103),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2537 113),Z6658,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,Z7665,Z3585,Z3585⟩⟩,⟨⟨(R u79 Z785 79),Z4955,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5956 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z6878 u68 68),Z2753,Z2753⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4268 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5160 u102 102),Z1065,Z1065⟩,⟨Z2135,Z6172,Z2135,Z2135⟩,⟨(R u127 Z3163 127),Z7064,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4704,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1320 90),(R (R Z5348 u86 86) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2358,Z6444,Z2358,Z2358⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨Z695,(R Z4858 u72 72),Z695,Z695⟩,⟨Z1438,Z5661,Z1438,Z1438⟩,⟨(R u113 Z2574 113),(R Z6727 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3637,Z7721,Z3637,Z3637⟩⟩,⟨⟨(R Z888 u26 26),Z4996,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6914,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,(R (R Z3988 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4328,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1087 24),(R Z5197 u86 86),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨(R u122 Z3214 122),Z7118,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4749 u72 72),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1343,(R Z5371 u86 86),Z1343,Z1343⟩,⟨(R (R Z2398 u102 102) u112 112),Z6512,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3413,Z7424,Z3413,Z3413⟩⟩,⟨⟨Z718,Z4910,Z718,Z718⟩,⟨Z1502,(R Z5796 u102 102),Z1502,Z1502⟩,⟨(R u113 Z2636 113),(R Z6762 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3688,Z7773,Z3688,Z3688⟩⟩,⟨⟨Z960,(R Z5028 u102 102),Z960,Z960⟩,⟨(R Z1817 u103 103),Z6042,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2952 113),Z6960,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4086 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z967,(R Z5035 u103 103),Z967,Z967⟩,⟨Z1873,Z6058,Z1873,Z1873⟩,⟨(R u122 Z2992 122),Z6973,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z244,Z4366,Z244,Z244⟩,⟨(R u24 Z1092 24),(R Z5203 u86 86),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u122 Z2182 122),Z6242,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u122 Z3222 122),Z7125,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4757 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R (R (R Z5386 u86 86) u102 102) u112 112),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6536,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3456,Z7440,Z3456,Z3456⟩⟩,⟨⟨Z723,Z4916,Z723,Z723⟩,⟨Z1510,(R (R Z5803 u102 102) u112 112),Z1510,Z1510⟩,⟨(R Z2671 u36 36),(R Z6782 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3706,Z7806,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z984,(R Z5057 u86 86),Z984,Z984⟩,⟨Z1942,Z6102,Z1942,Z1942⟩,⟨Z3018,Z6997,Z3018,Z3018⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4536,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1184 24),(R Z5259 u102 102),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u44 Z2252 44),Z6298,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3257 127),Z7177,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4788 u72 72) u86 86),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1401,(R (R Z5414 u86 86) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2526 113),Z6588,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,Z7594,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),(R Z4939 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1542,(R Z5853 u112 112),Z1542,Z1542⟩,⟨(R u49 Z2717 49),(R Z6831 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4210,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1022 u68 68) u88 88),Z5116,(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z2107,Z6138,Z2107,Z2107⟩,⟨(R u122 Z3112 122),Z7040,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4652,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1264 90),Z5312,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨(R u127 Z3294 127),Z7238,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4827 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1427,Z5502,Z1427,Z1427⟩,⟨(R u49 Z2542 49),Z6692,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3596,Z7691,Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4965,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),(R Z5966 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2777 u56 56),Z6898,(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3873⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4288 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1075,(R Z5174 u112 112),Z1075,Z1075⟩,⟨Z2141,Z6188,Z2141,Z2141⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨(R Z485 u26 26),Z4732,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1325 90),(R Z5356 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2363,Z6460,Z2363,Z2363⟩,⟨Z3357,Z7288,Z3357,Z3357⟩⟩,⟨⟨Z706,(R (R (R Z4879 u72 72) u103 103) u112 112),Z706,Z706⟩,⟨Z1470,(R Z5703 u112 112),Z1470,Z1470⟩,⟨(R u49 Z2597 49),(R Z6737 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3649,Z7738,Z3649,Z3649⟩⟩,⟨⟨Z917,(R Z5003 u102 102),Z917,Z917⟩,⟨(R Z1735 u36 36),(R Z6014 u68 68),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6928,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,(R Z4008 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4096,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z972,Z5040,Z972,Z972⟩,⟨Z1896,Z6066,Z1896,Z1896⟩,⟨(R u122 (R u90 Z2998 90) 122),Z6979,(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨Z262,Z4470,Z262,Z262⟩,⟨Z1096,Z5210,Z1096,Z1096⟩,⟨(R u44 Z2193 44),Z6250,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3234 63),Z7131,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4768 u72 72) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1376,(R (R Z5395 u86 86) u103 103),Z1376,Z1376⟩,⟨(R Z2478 u40 40),Z6548,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3465,Z7451,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z743 79),(R Z4921 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1520,(R Z5810 u102 102),Z1520,Z1520⟩,⟨(R u120 (R u100 Z2679 100) 120),(R Z6814 u68 68),(R u120 (R u100 Z2679 100) 120),(R u120 (R u100 Z2679 100) 120)⟩,⟨Z3738,Z7837,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4164,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z988 24),Z5066,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R Z1950 u40 40),Z6110,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3050 127),Z7006,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4551,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1190 24),Z5267,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2261 44),Z6312,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3261 127),Z7192,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4793 u72 72) u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1411,(R Z5455 u102 102),Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z6596,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z7640,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z4945 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5859 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),(R Z6840 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3794⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4240 u112 112),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1038,Z5136,Z1038,Z1038⟩,⟨Z2113,Z6154,Z2113,Z2113⟩,⟨(R u63 Z3128 63),Z7044,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4676,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1274,(R (R Z5318 u86 86) u102 102),Z1274,Z1274⟩,⟨Z2351,Z6418,Z2351,Z2351⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩,⟨⟨Z671,(R (R Z4845 u72 72) u112 112),Z671,Z671⟩,⟨(R u90 Z1431 90),Z5601,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2548 49),(R Z6713 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,Z7697,Z3614,Z3614⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4984,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1659,(R Z5980 u68 68),Z1659,Z1659⟩,⟨(R u120 Z2790 120),Z6904,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3881⟩⟩,⟨⟨⟨Z194,(R (R Z4300 u86 86) u112 112),Z194,Z194⟩,⟨(R u24 Z1080 24),Z5185,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u44 Z2149 44),Z6198,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3201,Z7108,Z3201,Z3201⟩⟩,⟨⟨(R u90 Z495 90),(R Z4736 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u122 (R u90 Z1330 90) 122),(R Z5362 u86 86),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨Z2380,Z6480,Z2380,Z2380⟩,⟨Z3375,Z7340,Z3375,Z3375⟩⟩,⟨⟨Z711,(R Z4897 u72 72),Z711,Z711⟩,⟨Z1482,(R Z5723 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2622 113),(R Z6749 u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3666,Z7745,Z3666,Z3666⟩⟩,⟨⟨Z938,Z5010,Z938,Z938⟩,⟨(R Z1763 u102 102),(R Z6024 u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z6936,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩,(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4106 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z976 24),Z5045,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1922 u102 102),Z6078,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u122 (R u90 Z3004 90) 122),Z6984,(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨Z270,Z4492,Z270,Z270⟩,⟨Z1167,Z5220,Z1167,Z1167⟩,⟨(R Z2238 u108 108),Z6262,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3249 127),Z7142,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4775 u72 72) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,(R Z5401 u86 86),Z1388,Z1388⟩,⟨(R u49 Z2512 49),Z6560,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3491,Z7568,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),Z4926,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u90 Z1527 90),(R (R Z5824 u103 103) u112 112),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u100 Z2687 100),(R Z6820 u68 68),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4176 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,(R Z5077 u86 86),Z1000,Z1000⟩,⟨(R Z2002 u40 40),Z6122,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3061 127),Z7013,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4600 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1199 24),Z5292,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2317,Z6320,Z2317,Z2317⟩,⟨(R u63 Z3265 63),Z7217,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4798 u72 72) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1415 u26 26),Z5462,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u113 Z2534 113),Z6620,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3572,Z7648,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),(R Z4951 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5891,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2743 113),(R Z6853 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4262 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1048,Z5147,Z1048,Z1048⟩,⟨Z2131,Z6162,Z2131,Z2131⟩,⟨(R u127 Z3153 127),Z7051,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z455,Z4688,Z455,Z455⟩,⟨(R u90 Z1317 90),(R Z5341 u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2355,Z6436,Z2355,Z2355⟩,⟨Z3323,Z7253,Z3323,Z3323⟩⟩,⟨⟨Z691,(R Z4853 u72 72),Z691,Z691⟩,⟨(R u90 Z1435 90),(R Z5654 u102 102),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2571 113),(R Z6720 u68 68),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3632,Z7708,Z3632,Z3632⟩⟩,⟨⟨(R Z885 u26 26),Z4990,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5990 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z6908,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4318,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1084,(R Z5193 u86 86),Z1084,Z1084⟩,⟨(R u122 Z2168 122),Z6210,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3211,Z7114,Z3211,Z3211⟩⟩,⟨⟨Z500,(R (R Z4742 u72 72) u102 102),Z500,Z500⟩,⟨(R u122 (R u90 Z1334 90) 122),(R Z5367 u86 86),(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6494,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3393,Z7359,Z3393,Z3393⟩⟩,⟨⟨Z715,(R Z4905 u86 86),Z715,Z715⟩,⟨Z1497,(R Z5749 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2633 113),(R Z6754 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3680,Z7763,Z3680,Z3680⟩⟩,⟨⟨Z948,(R Z5024 u102 102),Z948,Z948⟩,⟨(R Z1788 u36 36),Z6036,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6943,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z5050,Z980,Z980⟩,⟨Z1932,Z6090,Z1932,Z1932⟩,⟨(R u122 (R u90 Z3009 90) 122),Z6990,(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4524 u103 103),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1177 u88 88),Z5245,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2245 44),Z6278,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3253 127),Z7167,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4783 u72 72),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1393,(R (R Z5408 u86 86) u112 112),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6572,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3498,Z7582,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z751 79),(R Z4933 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u90 Z1533 90),Z5841,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u100 Z2693 100),(R Z6826 u68 68),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4190 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1018 u88 88),(R Z5086 u86 86),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2095,Z6130,Z2095,Z2095⟩,⟨Z3071,Z7031,Z3071,Z3071⟩⟩,⟨⟨(R u24 Z365 24),(R Z4620 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1248,(R Z5299 u112 112),Z1248,Z1248⟩,⟨Z2342,Z6340,Z2342,Z2342⟩,⟨(R u63 Z3271 63),Z7227,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4806 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1423 90),(R Z5490 u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2538 113),Z6660,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3587,Z7683,Z3587,Z3587⟩⟩,⟨⟨(R u79 Z787 79),(R Z4957 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1606,(R Z5958 u68 68),Z1606,Z1606⟩,⟨Z2773,(R Z6881 u68 68),Z2773,Z2773⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4270 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1070 u86 86),(R (R Z5161 u102 102) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2136,Z6174,Z2136,Z2136⟩,⟨(R u127 Z3164 127),Z7070,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z481,Z4708,Z481,Z481⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5350 u86 86),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2359,Z6452,Z2359,Z2359⟩,⟨Z3328,Z7268,Z3328,Z3328⟩⟩,⟨⟨Z702,(R (R Z4870 u72 72) u102 102),Z702,Z702⟩,⟨Z1439,Z5662,Z1439,Z1439⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6728 u68 68),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3639,Z7727,Z3639,Z3639⟩⟩,⟨⟨(R Z889 u26 26),Z4997,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5998 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),Z6915,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4354 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1088 24),(R (R Z5199 u86 86) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u122 Z2172 122),Z6224,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3215 122),Z7119,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4750 u72 72),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1355,(R Z5372 u86 86),Z1355,Z1355⟩,⟨(R (R Z2400 u102 102) u112 112),Z6520,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3417,Z7432,Z3417,Z3417⟩⟩,⟨⟨Z719,(R Z4912 u102 102),Z719,Z719⟩,⟨Z1503,(R Z5797 u102 102),Z1503,Z1503⟩,⟨Z2645,(R Z6767 u68 68),Z2645,Z2645⟩,⟨Z3697,Z7774,Z3697,Z3697⟩⟩,⟨⟨Z961,(R Z5029 u103 103),Z961,Z961⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6050,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2953 113),Z6961,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4088 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z969,Z5036,Z969,Z969⟩,⟨Z1874,Z6060,Z1874,Z1874⟩,⟨(R u122 Z2994 122),Z6974,(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z247,Z4428,Z247,Z247⟩,⟨Z1093,(R (R Z5204 u86 86) u112 112),Z1093,Z1093⟩,⟨(R Z2184 u108 108),Z6244,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3223,Z7126,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4764 u72 72) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1367,(R (R Z5388 u86 86) u102 102),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6538,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3458,Z7441,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R Z4917 u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1514,(R Z5805 u102 102),Z1514,Z1514⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6789 u68 68),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3725,Z7812,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4146,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z5058,Z985,Z985⟩,⟨Z1943,Z6104,Z1943,Z1943⟩,⟨(R u63 Z3025 63),Z6998,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4540 u112 112),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1185 24),Z5262,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u44 Z2254 44),Z6300,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3258 127),Z7185,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1402,(R Z5417 u86 86),Z1402,Z1402⟩,⟨(R u113 Z2527 113),Z6590,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z7597,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R Z4940 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u90 Z1545 90),Z5855,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2719 49),(R Z6835 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4220 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z2108,Z6140,Z2108,Z2108⟩,⟨(R Z3122 u108 108),Z7041,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4660 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1265 90),(R Z5314 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,Z6412,Z2348,Z2348⟩,⟨(R u127 (R u120 Z3295 120) 127),Z7239,(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4834 u72 72) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1428,(R Z5504 u112 112),Z1428,Z1428⟩,⟨(R u49 Z2544 49),Z6696,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3598,Z7693,Z3598,Z3598⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4979,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,(R Z5968 u68 68),Z1655,Z1655⟩,⟨Z2778,Z6899,Z2778,Z2778⟩,Z3874⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4292 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 Z1077 24),Z5178,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2143,Z6190,Z2143,Z2143⟩,⟨Z3197,Z7098,Z3197,Z3197⟩⟩,⟨⟨(R u90 Z488 90),(R Z4733 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1326 90),(R Z5358 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2364,Z6464,Z2364,Z2364⟩,⟨Z3359,Z7290,Z3359,Z3359⟩⟩,⟨⟨Z707,(R Z4889 u72 72),Z707,Z707⟩,⟨Z1471,(R Z5704 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2598 49),(R Z6745 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3651,Z7739,Z3651,Z3651⟩⟩,⟨⟨Z922,Z5006,Z922,Z922⟩,⟨(R Z1736 u36 36),(R Z6016 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u120 Z2896 120),Z6930,(R u120 Z2896 120),(R u120 Z2896 120)⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z973,Z5041,Z973,Z973⟩,⟨(R (R Z1918 u102 102) u103 103),Z6068,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u122 (R u90 Z3001 90) 122),Z6980,(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨Z263,Z4472,Z263,Z263⟩,⟨Z1129,Z5211,Z1129,Z1129⟩,⟨Z2229,Z6254,Z2229,Z2229⟩,⟨(R u63 Z3238 63),Z7133,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4769 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1377,(R (R Z5396 u86 86) u103 103),Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z6554,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3467,Z7466,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z744 79),Z4922,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1522 u26 26),(R (R Z5812 u102 102) u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u100 Z2683 100),(R Z6816 u68 68),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3739,Z7840,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z989 24),Z5072,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R Z1998 u40 40),Z6112,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u127 Z3051 127),Z7007,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4552,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u24 Z1193 24),(R Z5278 u102 102),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6314,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3262 127),Z7199,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4794 u72 72) u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1412,Z5457,Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z6606,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3555,Z7641,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z763 15),(R Z4946 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5862,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),(R Z6844 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3799⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨Z1044,Z5137,Z1044,Z1044⟩,⟨Z2116,Z6156,Z2116,Z2116⟩,⟨(R u63 Z3140 63),Z7045,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4678 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1287,(R Z5320 u86 86),Z1287,Z1287⟩,⟨Z2352,Z6420,Z2352,Z2352⟩,⟨Z3318,Z7245,Z3318,Z3318⟩⟩,⟨⟨Z688,(R Z4847 u72 72),Z688,Z688⟩,⟨(R u90 Z1432 90),Z5606,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2551 49),(R Z6714 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3615,Z7702,Z3615,Z3615⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4986,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5982 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6905,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4306 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1081,Z5186,Z1081,Z1081⟩,⟨(R u44 Z2151 44),Z6200,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z3203 u58 58),Z7109,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4738 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1331 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2381,Z6482,Z2381,Z2381⟩,⟨Z3378,Z7349,Z3378,Z3378⟩⟩,⟨⟨Z712,(R (R Z4899 u72 72) u112 112),Z712,Z712⟩,⟨Z1494,(R Z5724 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2623 113),(R Z6751 u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3671,Z7746,Z3671,Z3671⟩⟩,⟨⟨Z939,Z5011,Z939,Z939⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨Z2912,Z6937,Z2912,Z2912⟩,(R Z4044 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4108 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z977 24),Z5046,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1929,Z6080,Z1929,Z1929⟩,⟨(R u122 Z3005 122),Z6986,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨Z271,(R Z4500 u112 112),Z271,Z271⟩,⟨Z1168,Z5221,Z1168,Z1168⟩,⟨(R Z2240 u108 108),Z6264,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3250 127),Z7148,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4778 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,(R Z5403 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2513 49),Z6562,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3493,Z7569,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4928 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1529,(R Z5826 u103 103),Z1529,Z1529⟩,⟨(R u120 (R u100 Z2690 100) 120),(R Z6821 u68 68),(R u120 (R u100 Z2690 100) 120),(R u120 (R u100 Z2690 100) 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4182,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R Z5081 u86 86),Z1005,Z1005⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨(R u127 Z3062 127),Z7014,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4604 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z5294 u112 112),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨Z2318,Z6328,Z2318,Z2318⟩,⟨(R u63 Z3267 63),Z7218,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4801 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1420 u26 26),Z5463,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2535 113),Z6622,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3575,Z7649,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z767 15),Z4953,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5918,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z6860 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4264 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,(R Z5158 u102 102),Z1063,Z1063⟩,⟨Z2133,Z6164,Z2133,Z2133⟩,⟨(R u127 Z3154 127),Z7056,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5343 u86 86) u102 102),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨Z2356,Z6438,Z2356,Z2356⟩,⟨Z3324,Z7254,Z3324,Z3324⟩⟩,⟨⟨Z693,(R (R Z4855 u72 72) u112 112),Z693,Z693⟩,⟨(R u90 Z1436 90),Z5656,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6721 u68 68),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3633,Z7710,Z3633,Z3633⟩⟩,⟨⟨(R Z886 u26 26),Z4991,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6909,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4322,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1085,(R Z5195 u86 86),Z1085,Z1085⟩,⟨Z2169,Z6212,Z2169,Z2169⟩,⟨Z3212,Z7115,Z3212,Z3212⟩⟩,⟨⟨(R u90 Z501 90),(R Z4745 u72 72),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1335 90),(R Z5368 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2396 u102 102) u112 112),Z6496,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3395,Z7412,Z3395,Z3395⟩⟩,⟨⟨Z716,Z4906,Z716,Z716⟩,⟨Z1499,Z5752,Z1499,Z1499⟩,⟨(R u113 Z2634 113),(R Z6756 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3682,Z7764,Z3682,Z3682⟩⟩,⟨⟨Z949,(R (R Z5025 u102 102) u112 112),Z949,Z949⟩,⟨(R Z1789 u36 36),Z6038,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6944,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4126 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z981 24),(R Z5052 u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1933,Z6092,Z1933,Z1933⟩,⟨(R u122 (R u90 Z3010 90) 122),Z6992,(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4527,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1179 u88 88),Z5247,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2246 44),Z6280,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3254 127),Z7168,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z579,(R (R Z4784 u72 72) u86 86),Z579,Z579⟩,⟨Z1394,(R Z5410 u86 86),Z1394,Z1394⟩,⟨(R u49 Z2522 49),Z6578,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3500,Z7586,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z752 79),Z4935,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1536,Z5842,Z1536,Z1536⟩,⟨Z2700,(R Z6827 u68 68),Z2700,Z2700⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4192 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5087 u86 86),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z2096,Z6132,Z2096,Z2096⟩,⟨(R u44 Z3091 44),Z7032,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4628 u103 103),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1259 u26 26),Z5301,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,Z6342,Z2343,Z2343⟩,⟨(R u63 Z3274 63),Z7234,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4809 u72 72) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1424 90),Z5494,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2539 113),Z6662,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,Z7685,Z3589,Z3589⟩⟩,⟨⟨(R u79 Z790 79),Z4960,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u24 Z1617 24),(R Z5960 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2774 u56 56),Z6884,(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4272 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1071 u86 86),(R Z5163 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u44 Z2137 44),Z6182,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3165 127),Z7071,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4714 u112 112),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1322 90),(R Z5352 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2360,Z6454,Z2360,Z2360⟩,⟨Z3351,Z7269,Z3351,Z3351⟩⟩,⟨⟨Z703,(R (R (R Z4872 u72 72) u102 102) u112 112),Z703,Z703⟩,⟨Z1440,(R Z5679 u102 102),Z1440,Z1440⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6729 u68 68),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3641,Z7728,Z3641,Z3641⟩⟩,⟨⟨(R u90 Z904 90),(R Z4998 u112 112),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1712,(R Z6000 u68 68),Z1712,Z1712⟩,⟨(R u127 Z2850 127),Z6917,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4356 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1089 24),(R (R Z5200 u86 86) u103 103),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u122 Z2179 122),Z6226,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3217,Z7120,Z3217,Z3217⟩⟩,⟨⟨Z507,(R Z4751 u72 72),Z507,Z507⟩,⟨Z1362,(R (R Z5383 u86 86) u102 102),Z1362,Z1362⟩,⟨Z2401,Z6522,Z2401,Z2401⟩,⟨Z3418,Z7434,Z3418,Z3418⟩⟩,⟨⟨Z720,(R Z4913 u103 103),Z720,Z720⟩,⟨Z1504,(R (R Z5798 u102 102) u112 112),Z1504,Z1504⟩,⟨Z2647,(R Z6768 u68 68),Z2647,Z2647⟩,⟨Z3701,Z7791,Z3701,Z3701⟩⟩,⟨⟨Z964,(R Z5030 u103 103),Z964,Z964⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6052,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2955 113),Z6962,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25191 ok25191)
