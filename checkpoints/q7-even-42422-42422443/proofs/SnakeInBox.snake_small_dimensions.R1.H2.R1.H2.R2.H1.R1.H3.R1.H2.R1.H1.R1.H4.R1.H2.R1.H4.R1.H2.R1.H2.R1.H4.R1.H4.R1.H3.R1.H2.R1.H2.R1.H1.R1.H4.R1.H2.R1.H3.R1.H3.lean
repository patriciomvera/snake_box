import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s27202 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3228003) (lf 990893080339775544) (lf 90117)) (node (lf 56628540203047) (lf 864786790262095912) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964745) (lf 1004423672310235144) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852679219) (lf 6272631652368769122316) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 864786796906020910) (lf 86321394720907) (lf 86321394720907)) (node (lf 846771849111306380) (lf 1135043453861691432) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 132506252353681) (lf 990882084351082532) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389615675) (lf 6936777493816350752788) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 7600842263873569800208) (lf 10537312403) (lf 10537312403)) (node (lf 33538661720085) (lf 8043645202929371578414) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407855819) (lf 936859779543466058) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018097) (lf 6936804524210208047140) (lf 17249018097) (lf 17249018097))) (node (node (lf 6936696433977169445004) (lf 1080949679992406044) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570860085) (lf 963875879145504832) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925351) (lf 6789140484234552836104) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 8117540261217354580006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 972880880853516348) (lf 2483101701)) (node (lf 31338833174537) (lf 131948911951912) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772246155) (lf 1004418175020449804) (lf 15772246155) (lf 15772246155)) (node (lf 66528306044981) (lf 7969795157547918180364) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892722831) (lf 1080963977066709046) (lf 13892722831) (lf 13892722831)) (node (lf 7583686701) (lf 1116987273641361452) (lf 7583686701) (lf 7583686701)) (node (lf 133605361377491) (lf 1004423674323501094) (lf 133605361377491) (lf 133605361377491)) (node (lf 68726792364093) (lf 846758101054357524) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12416376969) (lf 819734301850910736) (lf 12416376969) (lf 12416376969)) (node (lf 7010591510958326464662) (lf 864791188308672564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1004423677142073424) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 7748524313849688014884) (lf 3326217) (lf 3326217))) (node (node (lf 1269903) (lf 837755296490618908) (lf 1269903) (lf 1269903)) (node (lf 139100906021037) (lf 981897974504865864) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911015) (lf 6789203534629336137736) (lf 16040911015) (lf 16040911015)) (node (lf 3424585) (lf 7674674294856513683506) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 8117513262709334491216) (lf 13356032135)) (node (lf 102816082649227) (lf 927847081589604392) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 1004411578487455764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986798647) (lf 936825695555420172) (lf 7986798647) (lf 7986798647))) (node (node (lf 114909770817673) (lf 774698303698042896) (lf 114909770817673) (lf 114909770817673)) (node (lf 7583834129) (lf 963864884029227052) (lf 7583834129) (lf 7583834129)) (node (lf 16443482261) (lf 936846585403932722) (lf 16443482261) (lf 16443482261)) (node (lf 1056879) (lf 9002956945263654748180) (lf 1056879) (lf 1056879))) (node (node (lf 972878685320429704) (lf 963849490866438160) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526455) (lf 117653516124212) (lf 12953526455) (lf 12953526455)) (node (lf 16980353181) (lf 122610042896472) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 7969939285930133831716) (lf 3490077) (lf 3490077))) (node (node (lf 1319069) (lf 963856087936204828) (lf 1319069) (lf 1319069)) (node (lf 1581247) (lf 1135043453861691464) (lf 1581247) (lf 1581247)) (node (lf 16040943787) (lf 7748479262460251439112) (lf 16040943787) (lf 16040943787)) (node (lf 3260753) (lf 9002983983354093436978) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9597722763) (lf 131952334995496) (lf 9597722763) (lf 9597722763)) (node (lf 4094009381) (lf 1080977167783411752) (lf 4094009381) (lf 4094009381)) (node (lf 62128917192777) (lf 1004396186398179364) (lf 62128917192777) (lf 62128917192777)) (node (lf 113643749955258445950812216) (lf 7674584206371291693076) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013723795) (lf 6715389541134645952528) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286643) (lf 9298167914032467279916) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 936852082962071612) (lf 66526963769417) (lf 66526963769417)) (node (lf 1958079) (lf 6789167521225479897124) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 9298122862643030704144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 1135030259721961524) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095471648) (lf 7969624018563054534664) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3309867) (lf 7674674288259443916838) (lf 3309867) (lf 3309867))) (node (node (lf 1400995) (lf 783720896249823272) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 9298167937122211463254) (lf 614467) (lf 614467)) (node (lf 16175194347) (lf 945830695786921992) (lf 16175194347) (lf 16175194347)) (node (lf 3440987) (lf 7969903268128231079992) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155655) (lf 3178861) (lf 7969885255928744820796) (lf 155655)) (node (lf 88859811120685952352403462) (lf 981880382318559272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101460473106039095304) (lf 666609717040283660) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16443662547) (lf 7305649320498383061004) (lf 16443662547) (lf 16443662547))) (node (node (lf 11610988683) (lf 981880387217866798) (lf 11610988683) (lf 11610988683)) (node (lf 7449468967) (lf 7600842279266732589100) (lf 7449468967) (lf 7449468967)) (node (lf 63227757748243) (lf 1099000915631702052) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980599003) (lf 801722104780570644) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 8855220860888101011472) (lf 5838921751) (lf 5838921751)) (node (lf 93091568025198314593337380) (lf 9298023799943902789678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 1004421477716131914) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17248952513) (lf 7748461263454904713252) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414155484147122316) (lf 774704901304713244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311925) (lf 1135012667535720512) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990819) (lf 7674584199774221926408) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 9002812842170206535722) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7969930297422576746566) (lf 1105927)) (node (lf 10920724715757726105608) (lf 100060390408232) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1810635) (lf 1004423672578670604) (lf 1810635) (lf 1810635)) (node (lf 13724918087124272316468) (lf 7674674273965792755724) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706439) (lf 1008926174237950042) (lf 13892706439) (lf 13892706439)) (node (lf 4362461201) (lf 9297978762848117375020) (lf 4362461201) (lf 4362461201)) (node (lf 1810643) (lf 1099000915765919782) (lf 1810643) (lf 1810643)) (node (lf 139105067049149) (lf 8117459186528457113620) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12416458901) (lf 9150404794865009737744) (lf 12416458901) (lf 12416458901)) (node (lf 9076653868811560468630) (lf 864793387331960884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1099000918584492112) (lf 14832853149) (lf 14832853149)) (node (lf 3260685) (lf 9002902910864219226148) (lf 3260685) (lf 3260685))) (node (node (lf 1564823) (lf 1008892084880834588) (lf 1564823) (lf 1564823)) (node (lf 139101174472861) (lf 1135020364117164104) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712081639) (lf 6936804508817045258248) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 8117414167024857743410) (lf 3195211) (lf 3195211)))) (node (node (node (lf 40134925950981) (lf 783715955024183312) (lf 972891875969794128) (lf 40134925950981)) (node (lf 8633913991695816810658) (lf 1080969471201902632) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092566125297862) (lf 1004417076045676564) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16712130775) (lf 972854492574449676) (lf 16712130775) (lf 16712130775))) (node (node (lf 936836693155233932) (lf 837748699420753936) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 32439284441139) (lf 1135001672419442732) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106587207) (lf 1004423675128807474) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105591) (lf 1098959680724369428) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 1116971880478736400) (lf 3959660571) (lf 3959660571)) (node (lf 136352328261814) (lf 136347495497780) (lf 136352328261814) (lf 136352328261814)) (node (lf 778331) (lf 120953527591004) (lf 778331) (lf 778331)) (node (lf 3195173) (lf 972867686713983012) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 1134992876326420508) (lf 1319057) (lf 1319057)) (node (lf 1581121) (lf 9298122896727891165262) (lf 1581121) (lf 1581121)) (node (lf 1126030764498567338) (lf 9002857859474782650376) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3227987) (lf 7969840217733447778360) (lf 3227987) (lf 3227987)))) (node (node (node (lf 11476885643) (lf 136347495456808) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 1080981565829988392) (lf 7315365933) (lf 7315365933)) (node (lf 12396716473473078771784) (lf 860290893927120932) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16712130805) (lf 738671709997269012) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161436819) (lf 7600833256674315042832) (lf 14161436819) (lf 14161436819)) (node (lf 33538661834789) (lf 864786790262145070) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777879) (lf 990896933999181884) (lf 1777879) (lf 1777879)) (node (lf 8658067569) (lf 7674611236765148987428) (lf 8658067569) (lf 8658067569))) (node (node (lf 51131384569877) (lf 9150593946049359642640) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 864791188845625398) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9445746397716005191888) (lf 6051198663690790535176) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162419) (lf 9002839861568947552294) (lf 3162419) (lf 3162419))) (node (node (lf 88253503491431971867082756) (lf 864785690750451752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 9298167939321234718810) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 1098953083654602760) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 7748569360841078079544) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 909830486070214716) (lf 1138823)) (node (lf 1035923583015338118) (lf 1135002771930857512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 1004396184787566604) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 8117306059743079727116) (lf 16846315731) (lf 16846315731))) (node (node (lf 11611119757) (lf 1135002774548742190) (lf 11611119757) (lf 11611119757)) (node (lf 855780147877691534) (lf 9297942734051098345516) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12470512451469747699730) (lf 860288695038050342) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 7674674278363839266836) (lf 16846250203) (lf 16846250203))) (node (node (lf 1761431) (lf 864770297587728400) (lf 1761431) (lf 1761431)) (node (lf 93696104730989123407855638) (lf 8265069182209072152622) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 122609103372362) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 9002839860469435924516) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 8043555121041219354652) (lf 188431) (lf 188431)) (node (lf 68723570810909) (lf 8855401031261475225664) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 738665112927502344) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 7674755355251759988778) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 7748569370736682729546) (lf 9597689991)) (node (lf 58827831877675) (lf 1116992771199516712) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712269) (lf 1099000914021089292) (lf 1712269) (lf 1712269)) (node (lf 16712114419) (lf 828739304498331660) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140957193) (lf 702640710196887568) (lf 1140957193) (lf 1140957193)) (node (lf 3020234769) (lf 7600923344060025405484) (lf 3020234769) (lf 3020234769)) (node (lf 1728661) (lf 1004418177033715754) (lf 1728661) (lf 1728661)) (node (lf 1153060609606975708) (lf 7969903248337021779988) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416458889) (lf 7600923328666862616592) (lf 12416458889) (lf 12416458889)) (node (lf 66524279136309) (lf 105557948629044) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843421) (lf 1004423677276291154) (lf 1843421) (lf 1843421)) (node (lf 3178773) (lf 8117477209723059650596) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627507527822) (lf 7084387479601361141788) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898730652) (lf 1135024762163740744) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2031846) (lf 7748461248061741924360) (lf 2031846) (lf 2031846)) (node (lf 3342667) (lf 7674755359649806499890) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152082650513412) (lf 95668450738216) (lf 1098992666073202768) (lf 9740205152082650513412)) (node (lf 1417261) (lf 117653516124200) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 990873288258060308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 1098955282677858316) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 963849490866176016) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 9298086849239174463532) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 1099000916571226162) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 7453232293481722200100) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 8265069165716397735952) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 1117005965339246644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 134148204101727) (lf 1827035) (lf 1827035)) (node (lf 3326245) (lf 1098968476817391652) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 8265105201110486532124) (lf 15100813457) (lf 15100813457)) (node (lf 141300197728441) (lf 9150593980134220103758) (lf 141300197728441) (lf 141300197728441)) (node (lf 110016824881924623630630956) (lf 8117477194329896861704) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359063) (lf 7674737348549831868472) (lf 3359063) (lf 3359063)))) (node (node (node (lf 15944059559947) (lf 837764099630121004) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 1080983764853276712) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174948559) (lf 1004413778584485924) (lf 16174948559) (lf 16174948559)) (node (lf 16712114393) (lf 6936723450620822208532) (lf 16712114393) (lf 16712114393))) (node (node (lf 29139004465157) (lf 8855211853688846254096) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412517) (lf 1135002771930906670) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843417) (lf 1004413780866187334) (lf 1843417) (lf 1843417)) (node (lf 8658034785) (lf 6789203550022498926628) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 774704900767809564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 1116992771199664182) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397715736690848) (lf 6936642379230459625480) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3391797) (lf 9002857875967457067046) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414894044026257412) (lf 981879282806915112) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118211393151111) (lf 122610042732607) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040714415) (lf 7305577262904345001996) (lf 16040714415) (lf 16040714415)) (node (lf 3375457) (lf 9002947957855609290808) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335443) (lf 3228021) (lf 936852083834486844) (lf 1335443)) (node (lf 31338833174565) (lf 4832264232) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 1004413776973873164) (lf 15772278987) (lf 15772278987)) (node (lf 2007157) (lf 6936741460621285212172) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 136350381572148) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 927836086473228332) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 945860936248999974) (lf 14430134419) (lf 14430134419)) (node (lf 2072701) (lf 9002839851673342902292) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 1080943082922737680) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 9150666020136072118318) (lf 101717107859607) (lf 101717107859607)) (node (lf 1567320846489067610) (lf 1004418179583852624) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3318163) (lf 846766897147379748) (lf 3318163) (lf 3318163))) (node (node (lf 1319055) (lf 9297933718055750565916) (lf 1319055) (lf 1319055)) (node (lf 106115557187757) (lf 9150666030031676768320) (lf 106115557187757) (lf 106115557187757)) (node (lf 2023655) (lf 7969741112153366380552) (lf 2023655) (lf 2023655)) (node (lf 3260743) (lf 936842188229836842) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3539325) (lf 9002947967751213940810) (lf 11208351879)) (node (lf 96218878664843) (lf 1008908577555300392) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 1004396185324437524) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 9002920912068589207564) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 8043483056850111528976) (lf 79724190736521) (lf 79724190736521)) (node (lf 7583670289) (lf 8855301941074556616748) (lf 7583670289) (lf 7583670289)) (node (lf 2007257) (lf 1004423674591936554) (lf 2007257) (lf 2007257)) (node (lf 1139548161054572732) (lf 8117504222524730900500) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 828750302433935496) (lf 8855301925681393827856) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 35737953542185) (lf 1080969471201902644) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 1099000918718709842) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 7969930278730879074340) (lf 3326229) (lf 3326229))) (node (node (lf 6509830173) (lf 8265006121918684200988) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 1135026961187029064) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795)) (node (lf 3490127) (lf 8117504239017405317170) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1006739467) (lf 113260637044776) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 136347495497768) (lf 7315234859) (lf 7315234859)) (node (lf 44535523123217) (lf 1098959680724262932) (lf 44535523123217) (lf 44535523123217)) (node (lf 2039929) (lf 6789140490831622602772) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 1116971880478474256) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376620322978) (lf 9298122878036193493036) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1777753) (lf 1004421476508172344) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 8117315080136474017828) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 8043744265628499492880) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 1117012562409111604) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555800657) (lf 6789032397843495747592) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309863) (lf 9002812839971183280166) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 9150593952646429409308) (lf 352291) (lf 352291)) (node (lf 9445602264933595545760) (lf 8855419057754612645974) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13429788193594314358828) (lf 8117504215927661133832) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178841) (lf 891813888537444408) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9887652990688889487364) (lf 1135001675037114412) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 1117015860944044072) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595473) (lf 1004418176631062564) (lf 132505178595473) (lf 132505178595473)) (node (lf 16711884985) (lf 9002758786880050085908) (lf 16711884985) (lf 16711884985))) (node (node (lf 10182836931262867980292) (lf 6715398548333900709904) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 64325524332597) (lf 8855274920576303972398) (lf 64325524332597) (lf 64325524332597)) (node (lf 51133398278219) (lf 1004423676470984774) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249050873) (lf 7969795170742057713700) (lf 17249050873) (lf 17249050873))) (node (node (lf 88521223348365) (lf 85766739132444) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 9298023806540972556346) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 666607518889443336) (lf 876647) (lf 876647)) (node (lf 3522871) (lf 7969930279830390702118) (lf 3522871) (lf 3522871))) (node (node (lf 30239724216359) (lf 1135001672419213352) (lf 30239724216359) (lf 30239724216359)) (node (lf 126458200121478) (lf 860278797419986952) (lf 126458200121478) (lf 126458200121478)) (node (lf 17248952529) (lf 8117234002149041668108) (lf 17248952529) (lf 17248952529)) (node (lf 3490145) (lf 9002956965054864048184) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 155653) (lf 3260771) (lf 9003002001051137835064) (lf 155653)) (node (lf 88859811120685952419553314) (lf 95662343831592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933703852041) (lf 122604674187272) (lf 48933703852041) (lf 48933703852041)) (node (lf 7718199347) (lf 6567779557548658819084) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940491) (lf 95668450951214) (lf 9731940491) (lf 9731940491)) (node (lf 103365704188044) (lf 783720896652492844) (lf 103365704188044) (lf 103365704188044)) (node (lf 1080987069898670224) (lf 1004423674189283364) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8255135803) (lf 7305712375291212873748) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286293) (lf 7895990169053459496976) (lf 1286293) (lf 1286293)) (node (lf 64325524299813) (lf 8265006131814288850990) (lf 64325524299813) (lf 64325524299813)) (node (lf 120410684874907) (lf 1004417079669555274) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 7305739405685070168100) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117288054694580748428) (lf 1116978477548240924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570860077) (lf 1008911876090298432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 6936714436824497684488) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 1098969576329019430) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 9002983988851651575868) (lf 1409392645)) (node (lf 3825541157) (lf 136347495333928) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173398212746) (lf 972882532268441612) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13724936103172250681444) (lf 9002812825677532119052) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222795) (lf 1135009371618508858) (lf 11745222795) (lf 11745222795)) (node (lf 4362461225) (lf 1135001672419278892) (lf 4362461225) (lf 4362461225)) (node (lf 1089990970954113170) (lf 105014501408806) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 114852675792889672658288700) (lf 9002857866071852417044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14563860617) (lf 7896026197850478526480) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651925158) (lf 1008906378532012084) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 114356457824336) (lf 15101305051) (lf 15101305051)) (node (lf 3178765) (lf 7969885242734605287460) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 864776894657495068) (lf 1564827) (lf 1564827)) (node (lf 139100906021021) (lf 1008919572671742024) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 7674647250169005228040) (lf 16577781959) (lf 16577781959)) (node (lf 3457353) (lf 828760195219259442) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7305658333200028598407) (lf 95668450910254) (lf 945870278205522000) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 963875879145439272) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644899552838074382) (lf 909808494965243924) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 9002947933666353479692) (lf 7986667575) (lf 7986667575))) (node (node (lf 720655664502898824) (lf 783705503087001616) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11216124835161132335144) (lf 1008900880974020652) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 2007189) (lf 1004418177570586674) (lf 2007189) (lf 2007189)) (node (lf 1007735) (lf 972858890620960788) (lf 1007735) (lf 1007735))) (node (node (lf 972878685320413320) (lf 981863889644355600) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184567) (lf 119852807815220) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980353181) (lf 1098997069152944216) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 945846088949710884) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 981870486714122268) (lf 10805813393) (lf 10805813393)) (node (lf 1564859) (lf 8043744299713359953998) (lf 1564859) (lf 1564859)) (node (lf 16846250187) (lf 7969840191345168711688) (lf 16846250187) (lf 16846250187)) (node (lf 3293521) (lf 9003001997752602951730) (lf 3293521) (lf 3293521)))) (node (node (node (lf 10403029131) (lf 131948912074792) (lf 10403029131) (lf 10403029131)) (node (lf 3020201997) (lf 1117005965339246632) (lf 3020201997) (lf 3020201997)) (node (lf 53331750363153) (lf 1004400584444756004) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543863466033208) (lf 7748371182666264117268) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14161207443) (lf 6862963493724590800912) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 9298239971626505338924) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977352) (lf 1004418178241675324) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 9445859000902036996286) (lf 6936741473815424745508) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 8265123208911926280208) (lf 1286173) (lf 1286173)) (node (lf 138001260109995) (lf 1117024657037197364) (lf 138001260109995) (lf 138001260109995)) (node (lf 106390194929471083827036192) (lf 8117197971152999383048) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326251) (lf 7969822193439333613606) (lf 3326251) (lf 3326251))) (node (node (lf 1466531) (lf 94561490010152) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 9298276023513268551766) (lf 680003) (lf 680003)) (node (lf 16175194343) (lf 9002983960264349253640) (lf 16175194343) (lf 16175194343)) (node (lf 3539291) (lf 8117477220718175928376) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3244397) (lf 891816087560699964) (lf 155659)) (node (lf 100617059360903) (lf 1008901980485435432) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477229061658451976) (lf 1004392886252634124) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16443662515) (lf 7674584201973245181964) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 1008901984982138926) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 7895990184446622285868) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026183699) (lf 860280998456541222) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980598971) (lf 9002812830075578630164) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237139) (lf 9150368766067990708240) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 927837185985019950) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 990902975072010314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248821441) (lf 7969822192339821985828) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414157133615890572) (lf 6715389547731715719196) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723839311917) (lf 8265069192104676802624) (lf 68723839311917) (lf 68723839311917)) (node (lf 133056612319394) (lf 7748371176069194350600) (lf 133056612319394) (lf 133056612319394)) (node (lf 3408193) (lf 7674692304856976687146) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3473785) (lf 8117504250012521594950) (lf 2617319431)) (node (lf 1400875) (lf 963870381587218472) (lf 1400875) (lf 1400875)) (node (lf 1663117) (lf 76973062479884) (lf 1663117) (lf 1663117)) (node (lf 13724936101522781798452) (lf 7748461250260765179916) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892968591) (lf 702640709391581200) (lf 13892968591) (lf 13892968591)) (node (lf 7583834159) (lf 7084387488397454164012) (lf 7583834159) (lf 7583834159)) (node (lf 16443482323) (lf 1004411579963850794) (lf 16443482323) (lf 16443482323)) (node (lf 141304224719037) (lf 9002902902068126203924) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416360585) (lf 7084387473004291375120) (lf 12416360585) (lf 12416360585)) (node (lf 1515577) (lf 102259413696564) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 972892981051457618) (lf 16980353243) (lf 16980353243)) (node (lf 3293453) (lf 7674755351953225105444) (lf 3293453) (lf 3293453))) (node (node (lf 1826967) (lf 1080949679992504348) (lf 1826967) (lf 1826967)) (node (lf 139100905906333) (lf 981902372551442504) (lf 139100905906333) (lf 139100905906333)) (node (lf 16644964582) (lf 7305739390291907379208) (lf 16644964582) (lf 16644964582)) (node (lf 3244363) (lf 9002857882564526833714) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40134926016521) (lf 864780748316999696) (lf 9002983999846767853648) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 1116998268757737512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191291231262545068174) (lf 1004418175557320724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16712130743) (lf 9002983962463372509196) (lf 16712130743) (lf 16712130743))) (node (node (lf 936836693155233928) (lf 864770297587630096) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 32439150206995) (lf 8265069181109560524844) (lf 32439150206995) (lf 32439150206995)) (node (lf 65426781003847) (lf 122607492759602) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105583) (lf 6567788577942053109796) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 1134986279256653840) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 138546787188788) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 122610311331932) (lf 778327) (lf 778327)) (node (lf 3227941) (lf 9002983975657512042532) (lf 3227941) (lf 3227941))) (node (node (lf 1581217) (lf 8043708243428550230044) (lf 1581217) (lf 1581217)) (node (lf 4362575929) (lf 8265123242996786741326) (lf 4362575929) (lf 4362575929)) (node (lf 68727060930667) (lf 8117459179931387346952) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 846777892263657528) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 7315234829) (lf 1117010363385823272) (lf 7315234829) (lf 7315234829)) (node (lf 12396716465226540187664) (lf 1004406082002976804) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130777) (lf 9002749779680795328532) (lf 16712130777) (lf 16712130777))) (node (node (lf 7748434236364146507923) (lf 7895981161854204739600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 95662343880750) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101272279) (lf 990895278490615868) (lf 15101272279) (lf 15101272279)) (node (lf 8658067553) (lf 7969759141945038684196) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 9298167898639304491024) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 8265006136212335362102) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8302034753247350751392) (lf 6124985639985762959368) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195187) (lf 7674692302657953431590) (lf 3195187) (lf 3195187))) (node (node (lf 88255274414894044227608610) (lf 94562832187432) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 9298239996915272777818) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943791) (lf 6051198665889813790732) (lf 16040943791) (lf 16040943791)) (node (lf 3293533) (lf 7969930289725995352120) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 7748569363040101335100) (lf 1204359)) (node (lf 1035927981061849222) (lf 100059182432296) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 1004403881369075724) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 738667311950757900) (lf 16846315699) (lf 16846315699))) (node (node (lf 774704907479523466) (lf 100059182432291) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071961176664260774) (lf 819749693805723692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12470512453668770955282) (lf 1004411579695415334) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 7748461254658811691028) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 79169669464080) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 8855401021365870575662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1098989367538212938) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 7305757420083579682852) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 8264916049926136627228) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 8855446067257749012544) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 9002749773083725561864) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7748569353144496685098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 7969930299621600002122) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 864793387331960872) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832771213) (lf 1004392886789505044) (lf 14832771213) (lf 14832771213)) (node (lf 16980549875) (lf 9002839847275296391180) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361882121) (lf 7084252365015470014480) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583670313) (lf 7896071249239915102252) (lf 7583670313) (lf 7583670313)) (node (lf 16443400341) (lf 972882534281707562) (lf 16443400341) (lf 16443400341)) (node (lf 1153060609606975676) (lf 9002920916466635718676) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14563942537) (lf 7896071233846752313360) (lf 14563942537) (lf 14563942537)) (node (lf 35737953558569) (lf 927847081589604404) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 115455969452114) (lf 16980386013) (lf 16980386013)) (node (lf 3227925) (lf 909817291930681380) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 8264979100320919928860) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 1008926169741606984) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 2031856) (lf 7969822176946659196936) (lf 2031856) (lf 2031856)) (node (lf 3359055) (lf 9002920932959310135346) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9731907719) (lf 100066497314856) (lf 9003002018643323879512) (lf 9731907719)) (node (lf 3020251173) (lf 119852807815208) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 1004423673115541524) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 6125057704176870785044) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 981863889644093456) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 8043744281021662281772) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 1004411580903374904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056431) (lf 7674593222366639472676) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 8855364976076177129488) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 1008923970718318644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 134155384815724) (lf 1827031) (lf 1827031)) (node (lf 3162407) (lf 6789203551122010554406) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 9298122869240100470812) (lf 15101075617) (lf 15101075617)) (node (lf 141300197728417) (lf 9298167932724164952142) (lf 141300197728417) (lf 141300197728417)) (node (lf 13429734148749317144620) (lf 9002920909869565952008) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424599) (lf 7748524324844804292664) (lf 3424599) (lf 3424599)))) (node (node (node (lf 24740957921293) (lf 864785697394393132) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059301) (lf 1117012562409111592) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448465) (lf 936838888822538276) (lf 14027448465) (lf 14027448465)) (node (lf 16712114361) (lf 7305658332095684329492) (lf 16712114361) (lf 16712114361))) (node (node (lf 1243008891726479364) (lf 9150359758868735950864) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 64324987412501) (lf 7084369475098456277038) (lf 64324987412501) (lf 64324987412501)) (node (lf 2040025) (lf 1004417079401119814) (lf 2040025) (lf 2040025)) (node (lf 8658034753) (lf 6936777502612443775012) (lf 8658034753) (lf 8658034753))) (node (node (lf 86322065875085) (lf 783712100156768284) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548349) (lf 9150593966940080570422) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 7453151213295266594824) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 7674737338654227218470) (lf 3359031) (lf 3359031))) (node (node (lf 1351842) (lf 1008900880973791272) (lf 1351842) (lf 1351842)) (node (lf 126458200178887) (lf 666607518017028104) (lf 126458200178887) (lf 126458200178887)) (node (lf 1974385) (lf 7453151215494289850380) (lf 1974385) (lf 1974385)) (node (lf 3408225) (lf 7969939296925250109496) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 89070240874630) (lf 3277173) (lf 9002947960054632546364) (lf 89070240874630)) (node (lf 22542605918217) (lf 113254932578344) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 936825694683004940) (lf 13893197963) (lf 13893197963)) (node (lf 66528306159669) (lf 7674611223571009454092) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9731956875) (lf 136347495456820) (lf 9731956875) (lf 9731956875)) (node (lf 3154485289) (lf 963864884029063212) (lf 3154485289) (lf 3154485289)) (node (lf 16309248211) (lf 1004418176765280294) (lf 16309248211) (lf 16309248211)) (node (lf 68727329366109) (lf 7453331363877431509012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 1116971880478572560) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 9298239972726016966702) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 972891881539829840) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3326211) (lf 9002857874867945439268) (lf 3326211) (lf 3326211))) (node (node (lf 1564833) (lf 7084333436405832597532) (lf 1564833) (lf 1564833)) (node (lf 106115557187741) (lf 9298239982621621616704) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892551) (lf 8117315064743311228936) (lf 1892551) (lf 1892551)) (node (lf 3293511) (lf 9002947950159027896362) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 3359103) (lf 8117513259410799607882) (lf 13355835527)) (node (lf 129204361732267) (lf 1080966172666970152) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535523139655) (lf 1004400583371014164) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147479) (lf 7748569336651822268428) (lf 8121147479) (lf 8121147479))) (node (node (lf 114908697059465) (lf 8264843985735028801552) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362412049) (lf 9150449846254446313516) (lf 4362412049) (lf 4362412049)) (node (lf 1777813) (lf 122606955888682) (lf 1777813) (lf 1777813)) (node (lf 1153060609204125884) (lf 936830093601931284) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 972865490509791368) (lf 9150449830861283524624) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 66524816023605) (lf 1116998268757737524) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218653) (lf 990910678095855704) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375389) (lf 8117504231320823922724) (lf 3375389) (lf 3375389))) (node (node (lf 4362346513) (lf 9150449837458353291292) (lf 4362346513) (lf 4362346513)) (node (lf 516155) (lf 1080987063388209224) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 7305757404690416893960) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 936846586276347954) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2885787659) (lf 117658683621416) (lf 2885787659) (lf 2885787659)) (node (lf 24741897609229) (lf 138546787188776) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1099000914557960212) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528305946681) (lf 6936714443421567451156) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10403094675) (lf 1134986279256391696) (lf 10403094675) (lf 10403094675)) (node (lf 1089971177395601554) (lf 8265123224305089069100) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348809) (lf 122607895412792) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023647) (lf 747687705345048612) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 8265105194513416765456) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 1135026961187029044) (lf 103916399583387) (lf 103916399583387)) (node (lf 70925010313297) (lf 7305541231908302716936) (lf 70925010313297) (lf 70925010313297)) (node (lf 3424553) (lf 6936804525309719674918) (lf 3424553) (lf 3424553))) (node (node (lf 417827) (lf 9298167905236374257692) (lf 417827) (lf 417827)) (node (lf 1153027620231151776) (lf 9150566962934502342742) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1957999) (lf 936823496532164616) (lf 1957999) (lf 1957999)) (node (lf 3227993) (lf 9002902921859335503928) (lf 3227993) (lf 3227993)))) (node (node (node (lf 9887652997286160605194) (lf 95668450787374) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 846771849111306380) (lf 1135030259721961512) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 972882533879054372) (lf 16175079633) (lf 16175079633)) (node (lf 9445854497302812229816) (lf 6567806583544469602324) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1243022086335799300) (lf 6862972500923845558288) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 31339638464533) (lf 864786790799114286) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978131) (lf 122608834936902) (lf 67626206978131) (lf 67626206978131)) (node (lf 17249050865) (lf 8117369123332002562084) (lf 17249050865) (lf 17249050865))) (node (node (lf 103914654638221) (lf 963856087935942684) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311931) (lf 1008908577555415098) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 9002677715489687502856) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 8117504232420335550502) (lf 3359035) (lf 3359035))) (node (node (lf 30239321546759) (lf 95661001654312) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575865442438) (lf 860288693024784392) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140753663541456) (lf 666609717912698892) (lf 140753663541456) (lf 140753663541456)) (node (lf 3514795) (lf 8117540271112959230008) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 1098979471933669432) (lf 286725)) (node (lf 88859811084653856798556166) (lf 927837185984806952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061658452038) (lf 1098953083654496264) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16577896691) (lf 6789140486433576091660) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049483) (lf 927837191689322542) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 7084333445201925619756) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 105014367191076) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 7674647256766074994708) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 8043564121643404345360) (lf 1237015) (lf 1237015)) (node (lf 64325524299797) (lf 8855301942174068244526) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029675210) (lf 945866978798223434) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018049) (lf 7453313358275015016484) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615939732) (lf 1134992876326158364) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860061) (lf 1080969471201968192) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 7305649318299359805448) (lf 1892515) (lf 1892515)) (node (lf 3244349) (lf 6789203553321033809962) (lf 3244349) (lf 3244349)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 1098981670956924988) (lf 2483134469)) (node (lf 2751766537) (lf 138546787024936) (lf 2751766537) (lf 2751766537)) (node (lf 1712331) (lf 1004421473555382284) (lf 1712331) (lf 1712331)) (node (lf 112434676557187077582389300) (lf 7305739392490930634764) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892706443) (lf 1008919577168183374) (lf 13892706443) (lf 13892706443)) (node (lf 3154452497) (lf 7084369473998944649260) (lf 3154452497) (lf 3154452497)) (node (lf 1777875) (lf 122606687453222) (lf 1777875) (lf 1777875)) (node (lf 114852675792889672121417788) (lf 7674737328758622568468) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14564139159) (lf 8264961079325340647440) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925142) (lf 1116992771199516724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810651) (lf 122609506025552) (lf 1810651) (lf 1810651)) (node (lf 3195149) (lf 8117459195324550135844) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 85766739230748) (lf 1826971) (lf 1826971)) (node (lf 106115557073053) (lf 1080977167783411784) (lf 106115557073053) (lf 106115557073053)) (node (lf 16577781927) (lf 7969795155348894924808) (lf 16577781927) (lf 16577781927)) (node (lf 3490121) (lf 9002839868166017318962) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122313) (lf 89619861667856) (lf 9002956978249003581520) (lf 1122313)) (node (lf 129205167022219) (lf 981890277923356712) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 1004413777510744084) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 8117513225325939146764) (lf 16712130803) (lf 16712130803))) (node (node (lf 7674566190327676371080) (lf 79168327188496) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11216124835160998084624) (lf 1080958476085690412) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1098999269854691476) (lf 972882534818578482) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 115457138689183988937637950) (lf 9002983966861419020308) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1946378259) (lf 1008885487811231760) (lf 1946378259) (lf 1946378259)) (node (lf 16711622839) (lf 123151745351732) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1098997064119607384) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 9002956954059747770404) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 1008892084880998428) (lf 12953329821) (lf 12953329821)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 16846250155) (lf 8117414143935113560072) (lf 16846250155) (lf 16846250155)) (node (lf 3342673) (lf 1098976173398786098) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11476770955) (lf 136347495235619) (lf 11476770955) (lf 11476770955)) (node (lf 7315234853) (lf 981902372551442472) (lf 7315234853) (lf 7315234853)) (node (lf 62127843385361) (lf 860288694903832612) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872528070710259286072) (lf 7969732111551181389844) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12013756563) (lf 7084324422609508073488) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 9298276000423524368428) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 972882535489667132) (lf 15101272279) (lf 15101272279)) (node (lf 2105473) (lf 7305676355290286866468) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 9298140877041540218896) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 1135039055815114804) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890961617) (lf 630578721870413832) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244337) (lf 8117396146029278461990) (lf 3244337) (lf 3244337))) (node (node (lf 1351717) (lf 819749693805658152) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 8855446081551400173658) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 990866692060708872) (lf 16175194319) (lf 16175194319)) (node (lf 3178845) (lf 909828287046959160) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 286739) (lf 3260781) (lf 9002902924058358759484) (lf 286739)) (node (lf 819750800901554310) (lf 1080959575597105192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 860278797688422412) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 7748371178268217606156) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537279629) (lf 1080959579020197934) (lf 10537279629) (lf 10537279629)) (node (lf 131403384971431) (lf 8264925065921484406828) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512453668972421186) (lf 860285396503117862) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 6936804515414115024916) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237127) (lf 9297942718657935556624) (lf 1237127) (lf 1237127)) (node (lf 31339772796967) (lf 1008901980485648430) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1004423676739420234) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 8117396144929766834212) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 7084324429206577840156) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 8043744292016778559552) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 7969732104954111623176) (lf 7852630117) (lf 7852630117)) (node (lf 3440961) (lf 7969840210036866383914) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 9002947965552190685254) (lf 4764803079)) (node (lf 32438747504683) (lf 1008906378532012072) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832722061) (lf 122604942622732) (lf 14832722061) (lf 14832722061)) (node (lf 13724936103172250566708) (lf 7969822179145682452492) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7600842263877932630150) (lf 6346382602065745772560) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7583686673) (lf 9297996777246626889772) (lf 7583686673) (lf 7583686673)) (node (lf 14832787605) (lf 936842187357421610) (lf 14832787605) (lf 14832787605)) (node (lf 141304224522429) (lf 7674755343157132083220) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14563844233) (lf 8855274904083629555728) (lf 14563844233) (lf 14563844233)) (node (lf 35737953558581) (lf 1116994970222805044) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853149) (lf 1004421478253002834) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 7748542328248197529636) (lf 3326221) (lf 3326221))) (node (node (lf 1564815) (lf 1116978477548339228) (lf 1564815) (lf 1564815)) (node (lf 864795044787617948) (lf 1008923970718318664) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16644964582) (lf 7453313342881852227592) (lf 16644964582) (lf 16644964582)) (node (lf 3260747) (lf 7674737345251296985138) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9740061023700435124228) (lf 783715955829489692) (lf 990906274479308880) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 1135012667535654952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297806) (lf 972882532805312532) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880279) (lf 990868891083964428) (lf 16577880279) (lf 16577880279))) (node (node (lf 936836693155217544) (lf 79169669365776) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 92487031301390908245950482) (lf 8855364991469339918380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 1098983324385181746) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105567) (lf 6789149506826970382372) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 7896134284241535614992) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487979) (lf 1008919572671742004) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 1098999263142862940) (lf 778319) (lf 778319)) (node (lf 3260709) (lf 990882085223497764) (lf 3260709) (lf 3260709))) (node (node (lf 1843361) (lf 9298086840443081441308) (lf 1843361) (lf 1843361)) (node (lf 96718788228421268288241696) (lf 9298140911126400680014) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930605) (lf 7674755336560062316552) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293523) (lf 9002857885863061717048) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7453250302387237781643) (lf 94568939159596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1135024762163740712) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396716473473078771728) (lf 1004411579561197604) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130745) (lf 6567788569145960087572) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 8043555114444149587984) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 1080959575597154350) (lf 64325524299827) (lf 64325524299827)) (node (lf 16711885015) (lf 105015977803836) (lf 16711885015) (lf 16711885015)) (node (lf 8658067521) (lf 765702103854563364) (lf 8658067521) (lf 8658067521))) (node (node (lf 85835946946058649289785356) (lf 9150666003643397701648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150620029082) (lf 9150449851752004452406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 6567707497755597504520) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309875) (lf 7969840207837843128358) (lf 3309875) (lf 3309875))) (node (node (lf 88255274378863047984037892) (lf 927836086473162792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 9298240000213807661152) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911055) (lf 6789068428839538032652) (lf 16040911055) (lf 16040911055)) (node (lf 3342685) (lf 8117504242315940200504) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 7969930291925018607676) (lf 1335431)) (node (lf 8486322024707295297670) (lf 102258474123304) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328519691862294538) (lf 1004411577950584844) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 9002749775282748817420) (lf 16309182643) (lf 16309182643))) (node (node (lf 1171471) (lf 102265520603188) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260750) (lf 864785690750517292) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14698602707) (lf 1004413778718703654) (lf 14698602707) (lf 14698602707)) (node (lf 16846119099) (lf 8117396136133673811988) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 927820693310439440) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 9150548926545760272430) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1099000918181838922) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 7674692301558441803812) (lf 3285391) (lf 3285391))) (node (node (lf 1319067) (lf 8855211860285916020764) (lf 1319067) (lf 1319067)) (node (lf 95507501207548606221221916) (lf 9150593972437638709312) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6912794663) (lf 6789149491433807593480) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 7969930282029413957674) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 8117504252211544850506) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 102259413696552) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1810573) (lf 860278798225293332) (lf 1810573) (lf 1810573)) (node (lf 16980582645) (lf 846753703007846412) (lf 16980582645) (lf 16980582645))) (node (node (lf 5435957261) (lf 702640711539064848) (lf 5435957261) (lf 5435957261)) (node (lf 4362444817) (lf 8043645201829859950636) (lf 4362444817) (lf 4362444817)) (node (lf 1810649) (lf 1004421475568648234) (lf 1810649) (lf 1810649)) (node (lf 9445872513900345000124) (lf 7748569341049868779540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14564139169) (lf 8043645186436697161744) (lf 14564139169) (lf 14564139169)) (node (lf 66524816023607) (lf 963875879145439284) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 122609640243282) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 9002920925262728740900) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 9297996768450533867548) (lf 2214830097) (lf 2214830097)) (node (lf 1135011022429847708) (lf 1080983764853276744) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925227) (lf 8117396129536604045320) (lf 1925227) (lf 1925227)) (node (lf 3440975) (lf 7748569357542543196210) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9664798854) (lf 105564055535656) (lf 9664798854) (lf 9664798854)) (node (lf 4094009387) (lf 123151745351720) (lf 4094009387) (lf 4094009387)) (node (lf 53331750412361) (lf 81371108990996) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577650871) (lf 6272631656766815633428) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 1008885487810969616) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 8265105209906579554348) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 1004418177973239864) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056415) (lf 7748380198661611896868) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 9150512881256066826256) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 1117010363385823284) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 5460866824533992112136) (lf 1827023) (lf 1827023)) (node (lf 3211559) (lf 6936777503711955402790) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 8855419025868775440412) (lf 303139) (lf 303139)) (node (lf 869299194305118368) (lf 9298276019115222040654) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13429788193594314407980) (lf 7748569334452799012872) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3473751) (lf 7969885253729721565240) (lf 3473751) (lf 3473751)))) (node (node (node (lf 80999653353768227677749252) (lf 1080958479508570156) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1135026961187029032) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353743) (lf 1004417077119418404) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018073) (lf 7674593213570546450452) (lf 17249018073) (lf 17249018073))) (node (node (lf 1243022086335799314) (lf 9297933711458680799248) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 33538930286629) (lf 8855256906177794457646) (lf 33538930286629) (lf 33538930286629)) (node (lf 16711950553) (lf 1004418178912763974) (lf 16711950553) (lf 16711950553)) (node (lf 8657969249) (lf 7305712384087305895972) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914386186381) (lf 85765396955164) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738222026805) (lf 9298276005921082507318) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 7674512142180183867400) (lf 876645) (lf 876645)) (node (lf 3424567) (lf 7969885243834116915238) (lf 3424567) (lf 3424567))) (node (node (lf 11544076450) (lf 1080958476085461032) (lf 11544076450) (lf 11544076450)) (node (lf 117661570228358) (lf 860277697908342792) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584194641) (lf 7674512144379207122956) (lf 7584194641) (lf 7584194641)) (node (lf 3440993) (lf 8117513249515194957880) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 872488965) (lf 3309941) (lf 945859283089244220) (lf 872488965)) (node (lf 3825541159) (lf 117653515960360) (lf 3825541159) (lf 3825541159)) (node (lf 15772377291) (lf 1004417075508805644) (lf 15772377291) (lf 15772377291)) (node (lf 68727329415221) (lf 7969759128750899150860) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956871) (lf 138549404860468) (lf 9731956871) (lf 9731956871)) (node (lf 4362461229) (lf 1008900880973856812) (lf 4362461229) (lf 4362461229)) (node (lf 14698569875) (lf 1004421475300212774) (lf 14698569875) (lf 14698569875)) (node (lf 68727329366077) (lf 7674692292762348781588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10134659209) (lf 1134986279256490000) (lf 10134659209) (lf 10134659209)) (node (lf 100617327796375) (lf 9298276001523035996206) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846287716380) (lf 1004421478118785104) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3211529) (lf 7453376408669798318116) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 8855220867485170778140) (lf 1826977) (lf 1826977)) (node (lf 139101174472891) (lf 9298276011418640646208) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892519) (lf 9002758780282980319240) (lf 1892519) (lf 1892519)) (node (lf 3342663) (lf 972870985248866346) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 3383707) (lf 9003002010946742485066) (lf 11208417415)) (node (lf 102815948431499) (lf 1116994970222805032) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028331806795) (lf 1004403881905946644) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147447) (lf 7969930265536739541004) (lf 8121147447) (lf 8121147447))) (node (node (lf 88520417976457) (lf 8855139796094808195088) (lf 88520417976457) (lf 88520417976457)) (node (lf 7583834153) (lf 9298023798844391161900) (lf 7583834153) (lf 7583834153)) (node (lf 2007261) (lf 1099000916034355242) (lf 2007261) (lf 2007261)) (node (lf 1056891) (lf 9002947938064399990804) (lf 1056891) (lf 1056891))) (node (node (lf 972878685320429716) (lf 9298023783451228373008) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 66524279119913) (lf 1135012667535654964) (lf 66524279119913) (lf 66524279119913)) (node (lf 2072797) (lf 1004423677678944344) (lf 2072797) (lf 2072797)) (node (lf 3391773) (lf 936838889694953508) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 9298023790048298139676) (lf 6509830161) (lf 6509830161)) (node (lf 516151) (lf 1117015860944044104) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 7453331357280361742344) (lf 7181262891) (lf 7181262891)) (node (lf 3211601) (lf 9002947954557074407474) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033271307) (lf 123156241842216) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964965) (lf 981897974504865832) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412305) (lf 860278799299035172) (lf 53331750412305) (lf 53331750412305)) (node (lf 13872528070710259515480) (lf 7305649324896429572116) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 12013707411) (lf 6420241635954756255760) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376418857106) (lf 9298140892434703007788) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769431) (lf 1099000916973879352) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023615) (lf 9002758795676143108132) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 8855401004873196158992) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 1080987063388209204) (lf 138001394393259) (lf 138001394393259)) (node (lf 106390194929471084095537232) (lf 7453115184498247565320) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3162411) (lf 7305739406784581795878) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 9298239962830412316700) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119008) (lf 9298140915524447191126) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927727) (lf 9002947931467330224136) (lf 7449927727) (lf 7449927727)) (node (lf 3277145) (lf 7674755362948341383224) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9887652997285959254020) (lf 819750800632234030) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365704237220) (lf 1117024657037197352) (lf 103365704237220) (lf 103365704237220)) (node (lf 15101206673) (lf 1004421475165995044) (lf 15101206673) (lf 15101206673)) (node (lf 2056315) (lf 9002776801278559600660) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 7084333429808762830864) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864357) (lf 7600923345159537033262) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 1098987168514957382) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249050849) (lf 801730900873592868) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 981870486713860124) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504365) (lf 9298167921729048674362) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 6125057697579801018376) (lf 942187) (lf 942187)) (node (lf 3391803) (lf 936839989206581286) (lf 3391803) (lf 3391803))) (node (node (lf 56628540153895) (lf 819750793317302312) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933703852103) (lf 909801897895477256) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990771) (lf 9002677717688710758412) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 972878681830260792) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 7674737350748855124028) (lf 90119)) (node (lf 88859811120682653817520134) (lf 963865983540641832) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1477229061188665352) (lf 1099000913752653832) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16846332147) (lf 6936714439023520940044) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537246859) (lf 963865988708352046) (lf 10537246859) (lf 10537246859)) (node (lf 3154468903) (lf 783720897994670124) (lf 3154468903) (lf 3154468903)) (node (lf 50033618214931) (lf 122606553235492) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 7969795161945964691476) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838659603) (lf 8264925050528321617936) (lf 5838659603) (lf 5838659603)) (node (lf 64324987297813) (lf 9150449847353957941294) (lf 64324987297813) (lf 64324987297813)) (node (lf 8191345281055680184474) (lf 972888583004946506) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248952545) (lf 7674674287159932289060) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939724) (lf 6420241642551826022428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738221977629) (lf 1116998268757803072) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990891) (lf 7453223270889304653832) (lf 1990891) (lf 1990891)) (node (lf 3277117) (lf 7674647268860702900266) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 7748569368537659473990) (lf 2483200005)) (node (lf 3825541129) (lf 864791188308672552) (lf 3825541129) (lf 3825541129)) (node (lf 14027415693) (lf 990868890211549196) (lf 14027415693) (lf 14027415693)) (node (lf 13724936103172250681396) (lf 7453313345080875483148) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222791) (lf 1008923975214694486) (lf 11745222791) (lf 11745222791)) (node (lf 7583686697) (lf 9150404810258172526636) (lf 7583686697) (lf 7583686697)) (node (lf 16443449555) (lf 1098983323579875366) (lf 16443449555) (lf 16443449555)) (node (lf 139105067245757) (lf 7969885233938512265236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10805747849) (lf 8855256889685120040976) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651826838) (lf 1135007169977434164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 1098992666073096272) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 891802893421166628) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 981870486713958428) (lf 1237135) (lf 1237135)) (node (lf 139101174472877) (lf 1117005965339246664) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503777959) (lf 9002812823478508863496) (lf 15503777959) (lf 15503777959)) (node (lf 3162443) (lf 7674692309255023198258) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134925950983) (lf 774708755769425936) (lf 8117540284307098763344) (lf 40134925950983)) (node (lf 6862972516324592599178) (lf 1008911876090232872) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 936830092729516052) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 945832894810177548) (lf 16712130791) (lf 16712130791))) (node (node (lf 936828446616682632) (lf 819734300642836496) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 1116987273641525292) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1004421476105519154) (lf 1761367) (lf 1761367)) (node (lf 2105595) (lf 9003001981259928535060) (lf 2105595) (lf 2105595))) (node (node (lf 1946378251) (lf 1080943082922901520) (lf 1946378251) (lf 1946378251)) (node (lf 16711688377) (lf 131948912115764) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 1099000919121363032) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 8117540260117842952228) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 1116978477548503068) (lf 15100813469) (lf 15100813469)) (node (lf 1564847) (lf 8855401038958056620110) (lf 1564847) (lf 1564847)) (node (lf 15772246187) (lf 846751503984590856) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 7674692312553558081592) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476787339) (lf 136350381572136) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 1008923970718318632) (lf 4094009357) (lf 4094009357)) (node (lf 62128917192721) (lf 1004403882979688484) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710125068344) (lf 8117306064141126238228) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 14161240211) (lf 774698305577123856) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864371) (lf 819750793317351470) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711885015) (lf 1004421476776607804) (lf 16711885015) (lf 16711885015)) (node (lf 8658067577) (lf 7453250307880231714852) (lf 8658067577) (lf 8658067577))) (node (node (lf 51129237020685) (lf 8855446040869469945872) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260044443) (lf 1135043453861691444) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345474265) (lf 9002641686692668473352) (lf 141302345474265) (lf 141302345474265)) (node (lf 3326257) (lf 828753598149492774) (lf 3326257) (lf 3326257))) (node (node (lf 29140078370853) (lf 837764092583575592) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 9150593986731289870426) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194287) (lf 9003001974662858768392) (lf 16175194287) (lf 16175194287)) (node (lf 3244381) (lf 9002920936257845018680) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309933) (lf 7674755365147364638780) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1116988373152940072) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328519692063694914) (lf 1004393985764278284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 7969732107153134878732) (lf 16577880243) (lf 16577880243))) (node (node (lf 11611021453) (lf 1116988376039227438) (lf 11611021453) (lf 11611021453)) (node (lf 131403384938639) (lf 8855220876281263800364) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470404365078690807826) (lf 1004400584578973734) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 7453313349478921994260) (lf 16846315707) (lf 16846315707))) (node (node (lf 1499287) (lf 819734300642934800) (lf 1499287) (lf 1499287)) (node (lf 93694038668630720082395158) (lf 1080959575597318190) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 111057922941002) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 828752498637864996) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 774704902646890524) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 8265105220901695832128) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693605) (lf 8117306057544056471560) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 846770195682263082) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 8117540278809540624454) (lf 4765048839)) (node (lf 32438613270539) (lf 1080963973643681832) (lf 32438613270539) (lf 32438613270539)) (node (lf 1810641) (lf 1098955282677751820) (lf 1810641) (lf 1810641)) (node (lf 139104933028083) (lf 8117396131735627300876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 1187857) (lf 1187857)) (node (lf 4362444841) (lf 864785691287486508) (lf 4362444841) (lf 4362444841)) (node (lf 2007251) (lf 1004417077522071594) (lf 2007251) (lf 2007251)) (node (lf 139104664395965) (lf 7748542319452104507412) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14564139157) (lf 864770298124697616) (lf 14564139157) (lf 14564139157)) (node (lf 31339772813353) (lf 1135009369000722484) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103053766813) (lf 990907373118521426) (lf 139103053766813) (lf 139103053766813)) (node (lf 3424531) (lf 7969903257133114802212) (lf 3424531) (lf 3424531))) (node (node (lf 1826959) (lf 1134992876326256668) (lf 1826959) (lf 1826959)) (node (lf 1135012671898730668) (lf 1080981565829988424) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1966310) (lf 7674674271766769500168) (lf 1966310) (lf 1966310)) (node (lf 3293515) (lf 9002902918560800620594) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760605864921497911300) (lf 94568939094056) (lf 9003002014245277368400) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 113254932742184) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125265038) (lf 1004421474092253204) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577880247) (lf 9003001976861882023948) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 927820693310341136) (lf 1204243) (lf 1204243)) (node (lf 92487031319405306755432466) (lf 9150512896649229615148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571270) (lf 1098976173398679602) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105535) (lf 7305658340891777351716) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 8043708236831480463376) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 1080977167783411764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843423) (lf 1099000919389798492) (lf 1843423) (lf 1843423)) (node (lf 3309861) (lf 9003001990056021557284) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 8043744272225569259548) (lf 12953329809) (lf 12953329809)) (node (lf 106115557171361) (lf 8855446074954330406990) (lf 106115557171361) (lf 106115557171361)) (node (lf 13429788193594314408036) (lf 7748542312855034740744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 7453376419664914595896) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1155085) (lf 819749701120606252) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1008926169741606952) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206735) (lf 909817291058266148) (lf 15101206735) (lf 15101206735)) (node (lf 17249018101) (lf 6789149498030877360148) (lf 17249018101) (lf 17249018101))) (node (node (lf 29139004465171) (lf 8264916043329066860560) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140480991253) (lf 1116988373152989230) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950553) (lf 1099000917242314812) (lf 16711950553) (lf 16711950553)) (node (lf 8658034801) (lf 9002776810074652622884) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 9298239956233342550032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 1008906378532159542) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005126304) (lf 6789068426640514777096) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3375413) (lf 846767996659007526) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414891845003001860) (lf 963864884028997672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 9298276029010826690656) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 6936642381429482881036) (lf 16040911023) (lf 16040911023)) (node (lf 3318163) (lf 936849884811231288) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 8117504244514963456060) (lf 1204363)) (node (lf 2751782949) (lf 105557411659816) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 909804096918732812) (lf 14698537163) (lf 14698537163)) (node (lf 9224480056519836713138) (lf 6789149493632830849036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301739535) (lf 136347495333923) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 94562832252972) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 1004417077253636134) (lf 16309215443) (lf 16309215443)) (node (lf 9298289549712696230074) (lf 828743702544842772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 1008885487811067920) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669491) (lf 8855446057362144362542) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 945870277333106768) (lf 68725987057693) (lf 68725987057693)) (node (lf 3293443) (lf 7969840206738331500580) (lf 3293443) (lf 3293443))) (node (node (lf 1319063) (lf 9150359765465805717532) (lf 1319063) (lf 1319063)) (node (lf 95509714816837451367415836) (lf 9298167925027583557696) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1958119) (lf 7674593206973476683784) (lf 1958119) (lf 1958119)) (node (lf 3211591) (lf 8117504234619358806058) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 936859780415881290) (lf 13355786375)) (node (lf 102816082665643) (lf 963872580610506792) (lf 102816082665643) (lf 102816082665643)) (node (lf 120960239353996) (lf 1004393986301149204) (lf 120960239353996) (lf 120960239353996)) (node (lf 138555110105330) (lf 7674737324360576057356) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5435957257) (lf 7895909104260166680592) (lf 5435957257) (lf 5435957257)) (node (lf 7583834157) (lf 8265006130714777223212) (lf 7583834157) (lf 7583834157)) (node (lf 16443482329) (lf 990885382885965866) (lf 16443482329) (lf 16443482329)) (node (lf 1153060609606779068) (lf 7969930269934786052116) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14564139145) (lf 8265006115321614434320) (lf 14564139145) (lf 14564139145)) (node (lf 66524279136297) (lf 1008911876090232884) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980386013) (lf 1098993765584724050) (lf 16980386013) (lf 16980386013)) (node (lf 3293461) (lf 7748569349845961801764) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 864776895194464284) (lf 4362346525) (lf 4362346525)) (node (lf 1135012671898615964) (lf 1117012562409111624) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449976939) (lf 828737105475076104) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 7969930286427460468786) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1138699) (lf 10939334696) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 131948912115752) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434569) (lf 122605479493652) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150697582724241866934) (lf 6567779561946705330196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82814444134824463330082835) (lf 1080943082922639376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837769598262853778) (lf 9150548925446248644652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798001593970114710) (lf 972882535221231672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 7969741127546529169444) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 9298086833846011674640) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 1008926169741606964) (lf 103916399648923) (lf 103916399648923)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 7674647266661679644710) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 8855446047466539712540) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 8265123247394833252438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13429788191944845590572) (lf 7969930263337716285448) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490135) (lf 8117459206319666413624) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9887580933094851559428) (lf 1116987276527599660) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 1080987063388209192) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573265) (lf 945860936114782244) (lf 123709085573265) (lf 123709085573265)) (node (lf 17249018041) (lf 7969741118750436147220) (lf 17249018041) (lf 17249018041))) (node (node (lf 1243022085866012676) (lf 783705503489703952) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 33538930286613) (lf 7084387489496965791790) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 1004421477447696454) (lf 1794139) (lf 1794139)) (node (lf 8657838145) (lf 7674647265562168016932) (lf 8657838145) (lf 8657838145))) (node (node (lf 121508719730843) (lf 864776894657396764) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 8265006138411358617658) (lf 35738222026797) (lf 35738222026797)) (node (lf 942181) (lf 8117233999950018412552) (lf 942181) (lf 942181)) (node (lf 3506487) (lf 7748569350945473429542) (lf 3506487) (lf 3506487))) (node (node (lf 1368103) (lf 1116987273641295912) (lf 1368103) (lf 1368103)) (node (lf 126457663250566) (lf 1004392885984198664) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175194321) (lf 7969660049559096819724) (lf 16175194321) (lf 16175194321)) (node (lf 3473761) (lf 945857084065988664) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1409359877) (lf 3342709) (lf 8117540273311982485564) (lf 1409359877)) (node (lf 2751782921) (lf 123151745187880) (lf 2751782921) (lf 2751782921)) (node (lf 14698504331) (lf 945832893937762316) (lf 14698504331) (lf 14698504331)) (node (lf 68727597867061) (lf 765688909715030028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745239183) (lf 138546787147828) (lf 11745239183) (lf 11745239183)) (node (lf 3154485265) (lf 1080958476085526572) (lf 3154485265) (lf 3154485265)) (node (lf 16309182611) (lf 990896932522786854) (lf 16309182611) (lf 16309182611)) (node (lf 68727329235005) (lf 8117414150532183326740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12416376981) (lf 7084369458605781860368) (lf 12416376981) (lf 12416376981)) (node (lf 135801968418983) (lf 837769590141796404) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846489067548) (lf 990906273606893648) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3293449) (lf 7674737337554715590692) (lf 3293449) (lf 3293449))) (node (node (lf 1269911) (lf 819740897712701468) (lf 1269911) (lf 1269911)) (node (lf 103916399599773) (lf 963883575726948424) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911047) (lf 6789167505832317108232) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 6936804531906789441586) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355901063) (lf 3441023) (lf 7969939310119389642832) (lf 13355901063)) (node (lf 129205167038635) (lf 105557948629032) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465358) (lf 1004406080929234964) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986896951) (lf 8117504218126684389388) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697043081) (lf 9297861653864642740240) (lf 114908697043081) (lf 114908697043081)) (node (lf 7583637521) (lf 927836086473392172) (lf 7583637521) (lf 7583637521)) (node (lf 1810581) (lf 1004411580500721714) (lf 1810581) (lf 1810581)) (node (lf 1056887) (lf 7969939277134040809492) (lf 1056887) (lf 1056887))) (node (node (lf 972878684649324680) (lf 927820693310603280) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 66524816023593) (lf 113254932742196) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810589) (lf 118760074477656) (lf 1810589) (lf 1810589)) (node (lf 3440925) (lf 9002947946860493013028) (lf 3440925) (lf 3440925))) (node (node (lf 6510092321) (lf 927827290380369948) (lf 6510092321) (lf 6510092321)) (node (lf 516143) (lf 1135030259721961544) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 7674692286165279014920) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 8117540267814424346674) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5033517067) (lf 131948911853603) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 1008919572671741992) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 1004393987374891044) (lf 62127843434513) (lf 62127843434513)) (node (lf 13872528070710259515448) (lf 7453223277486374420500) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161191059) (lf 774698304234946576) (lf 14161191059) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 9150593961442522431532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882121) (lf 936853738470637628) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958111) (lf 6567806592340562624548) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 9150548910053085855760) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 1117015860944044084) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537184) (lf 7674476113383164837896) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195179) (lf 7453313359374526644262) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 9298275991627431346204) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 8855446079352376918102) (lf 581699) (lf 581699)) (node (lf 7449731119) (lf 8117513223126915891208) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 7748542339243313807416) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9887652997286160605188) (lf 837765199141748782) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 95119165653132) (lf 1135039055815114792) (lf 95119165653132) (lf 95119165653132)) (node (lf 16174948497) (lf 990896932388569124) (lf 16174948497) (lf 16174948497)) (node (lf 8389615707) (lf 6789203541226405904404) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220755) (lf 783705504831881232) (lf 1220755) (lf 1220755)) (node (lf 64325255864341) (lf 7896071250339426730030) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 1099000917913403462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050817) (lf 9002812838871671652388) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730829) (lf 1008892084880736284) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064504349) (lf 927847081589669952) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 6567779555349635563528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440955) (lf 9002947947960004640806) (lf 3440955) (lf 3440955))) (node (node (lf 30239724199943) (lf 837765192095219752) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535120453641) (lf 1004421473286946824) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852679251) (lf 6125057699778824273932) (lf 7852679251) (lf 7852679251)) (node (lf 3162467) (lf 9002983986652628320312) (lf 3162467) (lf 3162467)))))))
set_option maxRecDepth 524288 in
private def p27202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa4e1e3829285330f1c14c44518aaa1142123c1e1048d092e0f0824a8493078412445058aa214125b6c1e316d9112e2aa844a88931554224444f8aaa113a191c3c506450c9e1e2832686530f14194437187860dc21b5c3c306d50da61e183688427077c109420f83be083a10ac1df042909360f0824c85af078c16b42db83c60b6a106c1df0419135e2a984d689ab154c26a44d38aa6134a190c3c506410c961e2832485bf078c16f42d983c60b6216ec1e305b9093e0f0824e899f154c26744d18aa613421ebc3c107ad0f661e083d887ab0f041ea456d8a9e15b2286c5510a1914262a885088a0f1544283450b8aa2142a2b5c54f0ad515a62a785688adf153c2b75151868a454288ec1e1223943f60e290fc8e8b154c3a250cd83c64332852c3c521490c660ef8318a2d3032c8b3c03904214596577809f03610416082810f022245945924295841a084c2d08294a2cb2d5432183128e6f1fbc39b80f6a2c716b48b0c5830c6d1d6e414875aa2bf0a945775135822244d409d47d78ff61f5a3bac8290ee945760e480caa2b70afc1528b6321122bba8acc1cb07b5455e883881c851f1b8c14781b0a2ab01042d383faa2a7029c051801aa2a30f14325810f0649453e2a386f70abd453615882b31271452e1e3809f211145260ae809b03611d0e3c98742a28f072409c51458d160daa2b1c5470ac5450e2ce85b0a283178c2f0858aa27f0f140878320a27b053c00d513b8fea209e4148826a2731b2436886b0810b05440428180a26f1bec35951358aa641a4896865109a944ce37d90d12256162a898c5c70b150db61e1836ca25f06540cf81388ec71e243b1512d806a084a895c5a50b421b8a166c1db059944a60e08138a1a31bec868471f8fde1c7a893c1c9028144960878326a247166c1fb512183be1674107436f87860dba88fc153030d44762e3806b0499446e373861f0d4544660e1808b01910a5e1e38296a22f0f040e283d4a22b0a4c889c5ef0bd6162a1eec70b07b9444605a80b71ab1443e08884d2a21b06540cf813a83eb077413c81f4a21706540cf8140a213034c01383072136425684a80f6a20f1fbc39b47398f121ce2882c5810b061a5a834c5a720d1440e37f86b6a2031c2c0e983daa1ff027c06450fd875243ee37f83daa1f31bb41e650f7839e0f6a83ac58d20e943d63ae8746a1e7180406880f7059a033439850f18d0a1be437150dd83a243722b8c70b0ae143be33686770dc51da602f8232819b20c43b440c7819a066406341f383ba07ca876c2a7057a23f22b8c54f03a615c20a1c0a1018904fe09f8197028543ae07484a286230ef41884f8783b2076c7c350e9862a41a2873c55320e2439600d814f0361438e41b873ca1c304440a046858d0e1a142c550df839e437604f80ca8423077c108506983be41a286dc3c107b943660a584fe889b1554055844ca1af1a3424d8508a1ab1e3c3fcc7fb0ff1036606c801a829b1a0c0a68350a1a70f0c34990d18bc21b8a29ac54f0a6a15b2867c55107861a5437150cd8c2a03a416d418b813e073c0614189831206540c550b18afe42c42eb43eb8b2a00bc1f550cb80d216142c0824f02ae006a864c1ed009e431e3a4871d90661c72862c0bf00a9430e2f385faa18300b402850bf8d161b8a85ec6fb0d6142ee0f685d52173202c3a550b78d36175a85ac01d016601e2859c57f2163202441887fea15f1a6c31550ad83aa009413781f0a15716e42e950a9839604f20bcc1c1027905ce049817302f206c2405c8211015429e34e862a8e2b1c5440d862aa14b195408d8324a147059c03e47a78f4e20c43a350a1824e04740d8509f8c261a5416e509d81a603e284dc591060e07c23a2c6550236134a0c9c1b90326157c3a2883d0fe142661f185ff01a6124a84bc0f9212b1d3439ac8130e69424e3d388310e454246334866f0dc5423e0b3807ea11b11c4845c5e50bf542262f38296a10f19943b9883d104542163448508a107019404950818a9e15c22ecc66b0cea1b8a18cc59d063200f410945d58bb215d42ea507f825241f608f81b0a0f716e42eb40d981b603640d8444d8be2113283cc3c705291aee2aa85f108a11ae635c86c70d7541de2aa844c8f371fbc3cd479590621e9a387c70f0f293b9e2dd85b91dcd1d76418875c800b001400085bb046541d634e85d68f9704440d847978e2a1f2a388c7110f2d1dae3d588210f911d563aa88330ed51ebe3d3883110110a461e382908e331c643d7475f8eaa20cc3af475390621d4a839c1dd03e941c608a8119003541be08b8113003541b6086810b00350f6e1e083daa0d71a240aa8508a0d301041094b6d81ba0b6a518cb6d06760cb419c8a3096db41a45b6832f149541a6198833d144d387e132826304a6387a833cf4904d6383a832cf5104d63852831c197033e061a830c1c1021e0502170d06105c23e841768ff085c30be41708fbca0c33e9c7e382e72035417e0cc81a1030d07b60ea81eca0bb417c830905ca0b7416c83182e105ea3bda831cfa705c63c52830d0611e360b8c7d5505fa0be0be417082f51dfd418617382fd1de5417682e905fa0be0bb41818ef0a0bf3c441748fa4a0bb3c047cf82f11f99416e7d08f0705d23f1a82cd05720b200740108deaa0b3415c6b480251aa9415e00f8023004e355a82ac1bf0799) (ReplayFast.packedGroup 6 0x246a374ca230536430c57746e58732459404787fb2186026c13f85e1049d022e5118b63165a022c5b18a23074a0acc550408b96c6288c596917b16be26b40dc808b0d961b945b18a230dfe2d9c28b8b4908c2158437485cd054e2a84577804904e641e404f9114a2f7022c5b18a230e162cb615e8b3a818b068406246e986e61fcc40986a50d022cb415983991541022e5118b6301161ba28bcc58f22ef09bc8569175a172175a8b9cb5f22e311845a446e996c6011c0f28a230dd22d9a8b7c1c10206060a8b6c13721b545ae0af86950a15459604780c88dd31ba415f82b3057a0a9c48d8aa116762bbc0e7809f011e0e9406489ad08a611f45af85170372453602485609137027c83c4047808e288c44d804716b3288c0458b6308fe2d628a4c09f079d439e86a856096b3288c0458b6316ab17ec592c5e30b61226e48d808185760ac404042cf83a211f42b7408b857a0acc040cb3b074e2a82023c0810a1e011c5b38a2301162d7c2888b5902aa07040818183011a024448d82b11541022e040850f008e288c0e391490add02060408b3b1446022c15d891a81172d9c0408b3b008e2d24511808b055e2a82045c6ed03820dcc44c808b11362d7c0df82cf0fea1ff43d087910f26089c19982bd05462c945b18aef078a027c2f390c3018641e4229847900a608e45a890e716aa136c1f384089137070444d4081808e0e945508a230102426e158891a8103011c0e090db06820e94040914d00a62a84511909b056608345b1847f21d502061d28aa107820704511889902ea05fc040906d20e6320c14d9164a29b2a84511818b21bb0a6c57750d9a1e6015244dc47d2211011e023889796760edc1d888971445011e02390d8912f0af415d82a316c6246c577809f046e0f3e2f39078828f17c483c4047935a2d9c0238b3b028e143c28b8b5f061f0734082414786e606dc1958b670dda0f343c787f91692051c5af82cf8ac2114c167414794460c3c09b82bb0546051c48d90dd15dd0c3e0e68a232102051e15e82bb16c6120448d4047935a2d9c1e780470a1e145c5af810589e215b2023c1f3135a45345af81b916ce1bac1a083cf0656288c02384d9026e157c0248aa105620a6c159891b15de2d8c23f90de808f2d9c3758b251692288c1b98047020a051c1878aa1213618fe2ce912c861f06e437580490ac20b3e230845516c6422c5a841479b1a36241fe8d85028b166c2d8410583722d9c3758a2308a615840248aa105620acc48d847f16c501263f990e30fe21dec1b98399165a0524340835302e208ac037827e808f06e4022821f008e0124082855f08061582082c3bd1136225c3fa87f30eea438c082813b01da05bc0c78149028a051c18783130e2e18fc3b682cea29b0f3c511914909e2420227ec67f09f9452623e847b224944d60d38140a267204c3f943dd87820f72892cb63222b0afc48d51098a7215ba87cc15516b143ce0188033036143b638b871aa1b3072c86d50d18bca113a85bc08700351fbe33f87eea15f179c149509b85360acc1588aef16c6452c48d47838f061ff2847c0e90c2a0b7282ac5e704ee0a4a420c6a30b1a1a9241fc1df22650a3e1e3828e8327151c0c9429583be0a5241ec1df226920ee1e29124906f0f1c88a41db83b643ca41ac023211d20ce2c690ae9063163485b4829855e4532410c55122911a1e34390d090370afc87643b9877243e240ac1d522111da62de87688ff71c242fd47ef8a9243623dcc027213507a60ea81e8846b076411a423383b208ca2b0c5470ac10c4e1de8312840f075c103420383ae080a102c1d7040908260eb820888270f84209430f877a0c3a1a7c3bb069d07be0ea81ee83d707540f541f183aa07c2167c1db059d1e4e1dc9054879b0ee41e6449187c612421f4c3df07d10fb61ef83ec891b0f8c246448f87c6123a27fc54909fd10fe2a6843e8f231e4c3c847838f261e0a3bcc7930ef11d063fd87408f4b1fec3dc47898ff61e92007c789001d1d9e3c487668ea31e243a8472d8f121cb2390c7890e411c5e3f787168fd71fbc3f547c38fde1f0a395c7ef0e551f363f787cc8f6f20543db47a3902a1e8a06bc82901ad1f4e41487d28f4320a43d04813906e20d23efc8370fbd1df641b877c8ee320dc3b84803907a200a3e8c83d0fa11ece41e87b28ef720f43bd4773907a1dca403c81310351fa640987e88fbb204c3ee478790261e1a3f3c8210fcd1efe41087be8f5720843d5478590421e123b2c8210ec91c9e41087268f7b20cc3de47ff90621ffa386c8310e191f1e41887c68d8b21043624805907e1b12401c83b0d8915fe401857e900320042bf47ff8ffe15fa397c8070afd1c6e402857e81af1cbc06b400f8e36003a38bc717001d1c4e389800e8e1b1c34007473d8372151c2b087f3106e1cf40a4816f106a1a0435187f1107a1dec179835187760d421a9c3bb06a513f62a484fc899b152c26644438a9a110a220c54d088110461f08410882b0f8420a440f87c2103a249c3e30925157e2a3855e8abb151c2ae514f837e453a8a2c3c3228942162a8908487bb074c1ee512d83be44b2887c553221d44c60f09130a1d3169c87450eb839e43fa86bc61521d542b62c790ac8a6b071c29a509f83c6427a0a6c3bb02990fae1ef83eaa113154486b506b878e4222297c52f20d5)) (q (ReplayFast.packedGroup 6 0x47f60f081df052547ee8fd846308aa25328fdc95b08b22f12307c6130c1d288e00d9153144547e601381e8a3ef1c1c0e884810add47d60e681110ada47ce36484d4a2670744240870721011f560cf850c887f026421f47b7822204ea360c5110cfe1bac0dc919b072244ca04bc0970faa1f443db87f108821b048ee51f183960f528f7c15f0d2a14228f6c6f90c6a19ea8adc6eb22b547ae04d809d003547a60a8814f235d445637e91149693074c5a451e78ca60ca28f2c6eb0a2215828f1c1c70ad9478638185310ad9477e37b91dc87b70e941ed51dd837a118c2b151db8c860424189477f8eea1dfa8eccf19044a371a8ebc7510e5d129e25384d681b301940f080d895bb09ac1328e04933338c41318f0e9323264456e8513133126462888517132147568ea91d709ba2edc2888bc0a3af270428b8bb0a3ab138426d8bdb0a222f8a833d06704ca098c72451d38236135a8e8c63b0cc1473e07380e30361473626c91cb892a133a8e4c5150829471e1e181530361471636385faa387040c09d51c18be202ac22750ff821243fa5d3d18920b91df63be878a92d325544b48bd108b22ef24aacba712aa11544a44ba788c611745d34929865a24a28dfc0a704160a5a8dec0ff003546ee24a84d2a36746cc0ac82d6840f00ac10351178be2445a8dcc1a7065146ce86691b305b146de2e2824ca36b0bfc1798310a367184c28447f78f6e1fda88fc091073e447a190c3210c9e0b728d8c14f0202060a8d3c2c90299465e1648350a313037416b5173823613528b8c11109a9456e2af9133a2661a8a29ac4f10a693ea61648fa8a27b454c14b50f9a1f212543688508a24b02440818188a22f02ac14b50b78a7e067c086810b216e45ba87fc643062143e624a850709a6107c8384b63883e05742854aef882e2bba5afd1890f692d460ac81b096931c2c2b74b3b89d21352577c6c70d96142c550c1a120ed05c65a88170820b14c4082473d8a2e1cf2511c23920f1246e24a8744912f169c02083f88ec30e648cb41478156051a0c5c7170ec1011e02390f90392246a023d0f91236011c44b8b6306a62cec0c5808f1445062e87c891b008e225c5b183531676062c2298aee912f43e448d818b21fe2cec15b8aa1112e2d7c0e88b48a1ff062c023910122e543e68d3915b16c526b60d080ca912f45c40c5c18b135a43e444b8b3a95df43fc577829d21ee2a8287cd125008e0d4c87c91b116c543ee087813c96cf026c06449ada24a011c4d690fb167643e4511caa1055e288a4d6cb67135a062c02390f915420e4c80c826520e63c5287cd125008e023c87bc1f30505225e44b8a2291331bec861475b8e1245620c5d12508fe062a1a9c70921ed062e892847d031508a60a483528367053c0a8801a83172d7c5b19125008e226411481b3037206fc4d68b3b011a445c1ed86cb14460a9c1598aef1542027c0c590790256014c11c913d030108a65b191b5224a46cc4d6808d03862d7c37a90fd16ce43e42b087f50eb608a48d8d1b1154108a61149124a36746cc8dacb3b057a288a8d9d12516be011c87d8b6723361fd48d88aa10eb608a28d8c2b314450d4e1c283528453023c02381cf07b61b2c1ea832b0506079451182a715de027c0c58297008a07dc11451af80a6006a87dc1cf21f546b60aa8186a357175c8d4c72d1021469e15f8a22887f177c21f460f8c1e1b8a8d2c70907b5468e0e2911ea3431e3c3fc8562a327054c8c9519f8b8a093a8cec4950a121b4426950f9808e143c28890f9030d0eee1c283baa24b246c8ad9124a337145c3758560a2b7288c02382bb16760f0438483db0332450c8ad5125a24a288a8ccc6ff22b1465e8ac9195846e1b1c365836f03422d628c9c23716b21b4c1b743538d020d4a3e5c5530f9544263839108a323204c3c5518f8f461fda8c6c0fd0035462e37d908ca3131f4c26651878e5a1cba8c2c15522dd460e8a990788a6f1bf429b82cea3030a4414b85eb049945ee0d38138a2cb11ec861514d839a15b288cc6fb22c92d260478b48908341bc19346a581321102320c4db0bbb0f9c321810909990eee34081490776145c37581b90a8e1fc43f9877b21c6204c1a9835102de05c435286a31082016c2dd860101a2174c404875d019a1ffc11982cd0c82177440150eb8392030a86ec10f0649426e3838531059d0b5634782d49c3b027406542d582ae0b541b84e1b813e2d6611b907896a31d0c41c4b4988a603240508b4908ae2d42045c26f1c35020670e826f1f39011e04580470df6288c0408b5912351ba631986b0808f1ba40238b3b0116288c15d889708fe246a44bc2af05460aec5508aef1236027c88c46e9808e225a372c199034e04ea024c1c90191011e8a6804714460e94550909b1446023455090eb21b9011e8bd86e516be2d9c37589ad0372145c2b0914d01161c2402381e500921ba4550517f806a08428bdc08b0e121b945af908d16a211545a4514d88a6022c384804703ca1b945af8b670dd6288c8bd891b037a0ac455083a5135a145c8a6517b88fe022a372c08b0e0e1b948b2c47b22c91b96045870722f644243728896a2fb167410846e58dca45ee23d808aa2cb14dc8afc1cd0add445629b856ea213071c88446e581161c1c0e986e4965b166c22446e5808e07940458a230dd22a8437290c322be) (ReplayFast.packedGroup 6 0xc1c7de4eab9d7a0bc47424e839d060bc41778eaa9d073a0c1838faea18f086c863804ca59b183c16e52cb8a26157a964c7e70f914b1e75c8f3b060e413a962c5e90b154b0e291841715de15bc0ca81990a161b4c83b52c183a61c2c2b652bf80ca09325a8c6cb0da61ac2410c1c9104246bc2a88b50a4ef1c1493b52bd838a0f6295dc1b902dd4ae60d7819d240d4a560138307252932f668a928d19790b3630082cca56f153c2a88bb31386145c5dc52b5860e0bcc631525d81a64972959c4c918694ac63058636a12f009c84b81eea55f302c0b38c82a55b0bec0f7526f89f249bc92450f583aa1ee487a8768a5570d5483c52a7860a4a9a5dbc5530aaa2eda954c17d01254a9e0b4869f25292fe65fc81eea54b009c07b52a380ca092a60cc4c917b53046608928d18312fae68884f91a6927765f589dca5431a6c3114beb97d6144c5f64cbb84de096c65d529788764a5a94fd28f18d92ede62f915518d9122e386848b0ffd1c662a785530aa22f9c5ed84db176d003627c83e124921eb438c87970e360034249527b8aa6154493d529d9942455467c529b89f2035294cc60b100b037416e465d8cba209c4024baf8a9e154c5d6845b175d4a5e017859507d14a562ff91572139272e2a88555087613e44e55293a2761992948c5b909f2103a947c5530aaa478a925c25f24954a362a88555251701ac2e38422a51300440495287900e188a942c8270cc94a062a9855121ad49fe2a985510aaa0fcc1fa85810022108a8abd1570c5547ee93f9280939f154c2a885110a2e273a393c54f0aaa154c8fd8941175a11745cf47138e4e1c4a941c18d0ac54a062a785530aaa2f145ef8457175949fe2a9855524fe154c2aa8bc708aa2eba93fc45b08c22e7a93ec1bf0dee19fc288838917764644351527b81be128a93cc30703dd478e01b83f48a771bf429d91e2a21311ec884527783960d1c86d50bf8df642fa062c19501890b3e38182cea4eb00bc10252738b3a1d52938c26f0f7135b66b682f105e635a26b6cd6d060e35fa937c57d0925117e02e85b908bd49b639a8728a4d747bc211526986aa0932933c3ab05054996059807ea4c7017403c5205826a04940d8441380ba16e420951d3860a429c0b2881d220e42723aac31504251ce639c87ce8e5f425485645b58caa474a2bdc3c507824812118c6f3079a20bc330422f84ca07c2101c02721290336066874683fb07f43a381ef0aee15cc1668755040507f63a980cd0af507ee118822f03ae07ec0fe90ec840309dc64540d581aa180c24941ff845a075c1e183c7040207fc397870d0b6a015c127524fa49e08b2930c5bb0bad20be3c8882ea4bf201c40647398e7203da92ec4f9092515ee101857b0599496e34e828715e109d613a8c8aa4b31d4c10252578b76174a92ac01705ad494e0699094a14f17fc853525187860f148c4524f842e07ba161c2870585493613781eca49716ec418524980ba13e420a524783d6491685c85d2a48702c490581eca48308940f6523f853e0ad4582523d8e461e54209523b855a0b0457d523981a603da91bc5fb0b5508b61e2822d078e4482917c5b9245d48d634d921ca46706a40cd8140a4631a8490e479b8f361c6a917c5f30ba548b64f082a913d148ae032824ea45305fc13e522780b601e2912c3c3078e488e2e3806b049d4886248921f8f2e1e62863d0c703d908562d38041042948762c781f1217241ea22fc7470e9e1d2c3ca872b1016104c03c845f0ba5486e02e92128b7b00dc1fc405f80be16f420a521980ba01f290bd09503e1484e3a7872b00f948463a688070c49483e1e183c501d2185416f520d90161742905cc9900f1482623c80ca99170f0c1e38c8a8edb1804068876d066e03dc8ab8628a40f11fc064520186f22cba8ffc6010c55329e41891a900f9328e058807899331c9c3a54c9180f2001c0264c8d830205944d0c9a313420dec4d74c8b80ca091a573c02715cd31762cd83f8986b180c06a849095cf42540f7422d87860f140f98c5d15ce323416c90cd231247fc3058c99186a08b465382511029303690781f097f3201c3a64ae783e631741e283c1240e3242116c3c5078e2fe457383c3163e07cc62e8a93045a322c1238065194609bc6064c91878a2fe41e08b2114260f1c648476d859a1cdc3b64c9185462b9a5fcd20b03e631746488bf90b2248025fccc9117f204ac61a920d03e63174013920b0cb2482407b9107103a48446469213194e48563008628a4273244339920aa4230f0c1e282d90bfa182c3148ca6a41b0f0c1e280cf01a20b5c6464bf983e631745fc8225078a0f0c0cd920d192206a409d9189191a482c5fc8673194e18040f98c5d0b22008432c920903de483e3a688070c51483664886792415324690586cf0dba324464fc4f30cf5324664881f318ba088c90692090d9e066c9078c9f143e13042b64c9fa41648240818635098225d45128517193d483e338920aa41b482c0d4819b0ce204f2905d209078a0f04023834919220cd419b8a16a41348240f98c5ca41347fc64683c50782481e17182f11922329c902c6730691480e31a83b0a3ff0f0c1e291fea40319cc65351ff85b246243058c3503e6329c1838c5ca1a311e48684bbb87120ee25d2cba517762e8c22f89449777119c22d893e974b251c5d2845d1775))) (q (q (ReplayFast.packedGroup 6 0xb2431e83090d7a1dbc0c793948d7b0c243b787710ef620941a886bd0cbd4e563b992dea727044427491baa72318f498fc6f1263d1576330855ca71f23a422a88e68cc31fd43f9882710261984361911aa71b019c1255389a7124e3414e829b14994e3658482af14214e2654889f905462af2546c26527112a26544845515194e2e04c86438212190a9c4cf9904a63cf25afd38905362d7a9c4cb03055e282a5afc29d148d190e1f3864316bd4e1e9c382af05362c1a9c3ca0f053a292a9acd359055e0a6c57d535994060a7451f522d951a0a8c55b517fa2d227aa84bc0d3212d45a655782a3150d3a0e4f6845513d5387e8bf916884af387c12b47138e2601f2542ce830cc123763788562853f0a7c54288dd055e0a6c47e48dd91ca0a8c46e4a85853e2304461829d11950a7e14f82b105760a94542429fa45a0ad414f8a00a22b046c19441d388f6074c88a5347a68e0ac414d88f6a68f231414f89faa65f237c4f182a515054c7698e9180a65b1bc453e53199d563cfc73082f31ded35b66b6934685674cb4159932ea61b148c2b452fd832a14225afcb5f0881435628b838d21a948fe2988568a1cf1bdc87387929d07204c4124ab99d064d62547c4f10a6615b20c8c191088123c691f930d11e24bf455c49f593ea4ce498c8ab905462a3a9c2c45523414e0e1b081b0a70303940d8537f870e4352863c02b218d4df608d8326a4b349643a3537b800a175a9bcc3a30d6d4836906874aa4eb16ec2e98005901220443ae8751000a07b28edc59524e9421e84391daa6ef0d1c98943138ee60c4a99fc0e5267d4dd60db838d07711f7e3ef878a9677044459d53738a7e45ba4fad339263227d29b8c1d108fa0322913c0251932489a9b7c0250002326664c81ec9adb07946b68d7b05de369a3d3c7a708294db601381eca6d7187c8cd913b0cbd4da693b85b2a6cf09941318e34a6cb13c499053639046197a9b0c6590b654cbe4f582b911994a1699782b325094cbe45582b912e14bfe980932f13ea23c41528a8ea5df20a497f89f525de23c239ec6eb0e79381e9a680411c0d4d7e48f8331122105fe0bf83b6a47f48fc15b82b9054223f2700c03d042535f6113821d1af9095e7008256a6bb09041d7535b85e639529accf291cba0bcc77a533ba6760adc15c892ea683423c1945301a6820ae415082b3118520a69808829056e0ae446553579e7a09ac70553558de24c1a9a9c49900354d4629586b0a6734ce415b82a1056628029a7c15f06e14ce699c8a49053a28329a6c04104214d2e6c6821f1dad4d2633c85b284af3bb412b8e12a63b028c98e4e0184d6096470053479ada364a9a2cf3d04b23ba2332c3cd105e1992994c1a126520a429a1c15f02aa0ed29a0d34111ae0a6c4845341853e0ac4506533f86ae0b7299eca570562251a99dc947056a2e1291fd23f12720a744845339855e0a6c5825301a60220a446b53378dce187c3305335863206c2999c03500660ca2998c43101954c8e9918aa7065a2aea997d32f054e0afc46e475f868e16ca102c75f04094cbe46082ad13c146860df91a0a65b27ac15f88e68fa313ac8b8479f8fa21e7a995c04122454c964f6932513d5463e8c78562905719943d1c7a310554ca61ad806923014c9e1ad824ca64b0f9c4f7532386620cec55253218a624b0298fc1b9260d4c760328290a6370f9c2665319a6320aac15e89e0a63327a41538a84a62f06fc27091a0a62b069c061514f813e457286ad14f21aa1e4a8d0c6f723421e4a989c1cf21b54c4600b8092a61f14f4358530da61a0ab415588e4a61b2a1416088dca61702341db5309a39e128a983c4e125274a4c2b153058e56498a942c2bf115901fe31e866480f71fd431e9284800301fc000807aa60700dc8915301856a0ac452452ffa5fe239415e88c0a5ff0afc16089e8a5fb0aa454752fb8c3e0cec7e64aada5f60e241ba8aaca5f72aac1c08abca5f306540d080c2a5ef02c446052f583860602979c03707ed381e2f892d084cf381c13482671c25381e703826b1e310e4e526839312ed4bc607c800b00f90b3606882cca5df0aec55c50c78042431a923c58f248d1cbe012872ea3c313bc8f0476d85fe1db2511d1fd14454ba636991c4a543163495050a7860a429a8e9c58d23a5499600e9264812f116404b473d87021cf20edc2f303b5211e9748846a59706e4965524d804a4932956c027255942fe1e190bea4e307549385193873e464a971c25f25c54bb638490daa3eb13ac8fa519b8372466a3b4c1d90ed11ee60ea87b88f271bdc3c952c388de4b0a868c0a121a114be2a8852ea5d706540d080c8a5d30a9414f884e90e721cc14e82a3109d21ce42a829b10e5211e422829b108d4b9e0f181e125cb0ebc1db815306e14b8e02d85bb046545ce32a9172a5c3165c2cc86e287b707141ed52db8a524b6a96fc63d06214b76032806120f14b6e24a92da929f253c5d9894308ba2e825d2c95317494b6e0aa8508a5b3071c2b5494f929e118c22c8bca929f258c22a894ea38707048e152d785f60bfc6c952d58db21b4c30b9140979f067c0cb818292a7254c96a845908ca2f3a96ac95312a2115c4b352d38b7e108a4a9c46308c211544a952d18b3e0fda967c03b03612e2e5c584591705358696780b7016a3582967cdd7016238f2755ceab05de) (ReplayFast.packedGroup 6 0x16a4342537d821e0ca2840c1cd09ea1c0c84040fb8b3a00d425c912d00aa043c0e4813c81eb03ec00180f497db166c2d74b77844a49324d9c9b316ed275e5f28bed0a2a275a7ceca7b0a2a25fa5c9cb931f394a562c89294a14f163485351d38046474a9a6c6f127b54bce32693a2a49b163c92646678c9a199a703c65526f92dc62d3934c89170f8c245473781a61cda5b4d2f316e20cdc19f8b688b4316847034b8794ce4efa5b8cb7106662e1a23bc6f10abd022e04584771c82096c79e5403817e0a0a968c03725a12c3ea019419161e0a8c5c25419854e0af457d540d806a5032724c19f0a1101de0b380f9001601da104c02f041102060408e4888ef022c7cc414383a211dc0a1541786660cfc5b94b8f971e137c5ca54058b42083a5c9cb9305460af458b52f3947e296419a8a289f3b50145234eeba5e62b12045ceeb04ba022a775ce0b04be3ba2040c0811dd6097c7074e499f3a392412d8f48a82b4c54893541383924c5409d50ed805e43b2a08c1e103ba09f28a3d06d228d503e19f8337154950362d08210a817201ca04c5ff0c55501e14e8a0497272e4c1538b02a80b29dc1558a0aa807280c51f82ab14ad50066eb8f3904363de29dfca5914aa13745284a67a77e137c2708a668103097404053ff851a4f0a9fed06d028145d613791748c4b17fc31253fb8b1e07ba8d5c5bb04be016c8d58078a7f3009c90e53579b3e09746c052bb805a00ac7b95227a6ae0994720826326ad1fde12b876e887f1fdc21f459f8db2167c08c933c8e83052c28992ba82db1d040b64b7d84b6489a4d9cb7d06f60e344d94b7d96fa0de44ed53f7811e4dc206fc0df0c2d08a68cd878304514e9e333858aa5bf040c89443518dc21b7c2e0824f274e019c0d8418fa5be063c1a84e4f9bce02c472753f5a7ea245299bc45d16fd20be4179336a223444471480b11b5d4dae49e839112211b0e28b839123361fcc409911b0d861bac9b553f588aa244a9f9d08f0b6926f61bf838113794f6e37993da951f073454753f18c3e1b9c0dd833b177620bc8e853ef86023af22b1c1bf0ac54d7e1d3853d22054a4e378863b09ba4a4a494c92926be24ea494c92906760cd448749299252011a332c38d0c7a0cd433253ed874e440a9f5c1bd0de2118c98353dfa7be0e241c688b0a7bf22fc1c3891ca72311549c850f5850e43d291dd23b27bd4f8e0db93e2a7d30e3433253e7925e251c15588fe92af11544ab53e5971624da9f1c3870cc94f866c683ff1e454f7e58782a917091ba636986cb0dd1491e2dc9246a7bb06dc33253db8dce2e5a9ecc1d1014211dc06453a780d24e9a8c7d18f08114f5e37983cc96ef26e45bb8385172d4f567de82e91e7d4f4e78a8fa705e2406a9e8ce6905e63bf29e7c60b05b54f36050844a9d130bc474446658de619929e5c28723b5432601090c89eeb00b40158f74a79312642694b4396962d142888b42a74f1704127533d8b3e0fca98ac1972629045e04e8117008526d61ba8387071226d297dc197274d4a0e0f081dd04fd2e0604780c693bf138426e8b808f6b0e2497d47b3870e0e244ef449f8da61b6430b849f003511061f384410f6a1ecc3e987f125064c6a030c06300c206c2159c2b326794f1e46a8455119d4f16072835705ad133601d83f6832318ec1f3819109994f0e2e0824aa7830b2487f53bf94f2136c53553bd80d206c29d2c45512012a265448b02a73f09947c74b018a222c020c9c4dd0212064a916c2dd065145fe2708660935b06544d64e838a4a141259dc1972749064e289814b03252b7600880a723012a2e12c8ee293332b744cc476fa772178c2f285e1164a48b436586d924ee0a7c9cf917f272a2cec3b784f30cce18c4545867b09b60d142fb8e83041e41cc9dd539589ea44ca541ca8305462a52741c5e30bca176c36c884f13d6279474189ef272a45029ddcf39042e3de29dccb25245a49dc4fa53b78f4a1e3a6cbcd97044a3b4a352c45507ce1a942b153b58b2e16ba082c1cd02091a963fb86a4a767118c9c753b18bc6179436c8667022213a426a9141271700541fb4a8b956627bc1518a8a8c87026422a86429d0727cc4f089ed1d064e2a9d7d3191ada0ffc55c4ab188f642023e8c1cd0bc6179436586d909d61f44558856ca75b06dc1c383cc964b2c94962539f8b1621cc43546638f1a209c3314d99844a36629bfc33b26fd20fe37086d30dbe1b648a0883f03c2078c9cf53ab864a0c8c08b8210a75318cc987c6d30d964c3a9d3c1a7019546c6046853f019246c48f553a5834e03229cfd39f06514e8e24b84d28cc31b9c33053a18952443a330c1b90cc14e7e0cf8370a73b077c0f18322a737170495146618722145c30f86610abd4b162cb85aa8bdb17b4962466789d2199a9ccc62f0d61439683690e4a72b139c9ca53978e4601f29cac4970233134c267811907ed4d1626d8642a5e72b0c22d8abea45b179c2f785aea2d3043c1a2912695af0bcc77c4ad595aa2b7c26d8ad695ab138426f8ad48d7f163c0f6407b89ba01ec2b14667892e443a331c6670d7e198a59dd22d13e52ac636c92f307e6443c25687b6951b2a349a2476f8ede3a0a544cafd08aa2bea412cb3b15651dc60aa81828edf155c8b48a8908aa0a8c55840ad815a06c22aec61f0de2157235ec1b9116514ae295850a8613)) (q (ReplayFast.packedGroup 6 0x134c05086c912c611942fd8be49a8b35346a253cd8a8e35342a4845301aa0fc42a58bd70a9a2f2c96483ef115241dc9a984d30c9a31729a9c5490a8e152c0888bd6a593134426781a70db2113a1f8c3f11a9b0354667c453092f14c4a2243f18a9a15242a5854717ae2f2c66783f1092e02942a385491152152c9a98bd6892f15342a485471796114c6a290770a962f5c66783ef115210642c585490a8e152c24b8bd69a8b15242a3854d179634de2f293b4999f151c2a4854d1796152c5eb80d508a6333c22786d922e1333e2a38549115215345e5854b17ae035422981a7287e135436c864d0892317620c858a97bf11249e685e512b611945ef4aa18a0a141c3698aa097d3117c85640d589d203525e8c5490a96151c2748bd681ab152c2a384f108a603542a68bc50d2241dc22480a918b91a462a58547114e15345e2854917ae1b4c2f6849b1d051a3634686910b152f0e2f290768acf164434f8303281103562a6854b01aa2f0c20b854709e22f1206ac4e501aa2f0c20b854d0a8e139c5e840d5978610742a3854d082e13ac4528c590cb2159c06a854517d22f4c3448495210a067c0d184d70b3616ac98786fb0dc52fa62a384170a9a187c5a64bc3978613ac2a685490a8e2f2c66780d508a62ecc69b85470a922f9c6a28be90c3e2d5a6a2c5470a9215348c58bca9a6f2f9496285ab08ca166c4b18cfd8142113a667c4ed1787152c2a4854709e22f5a2b3c54d0a92152c2a3845309d210b46678bc317ae159c5d58cfd17b211949ec895899fb15242a5854d21162f0a667c54d0a96151c2918417178931662cc864d0b151f6e37d85fa8f8b1fa428d47c18e0615a23dfc7cd103915be207856f09c51eee2a68549199d12362a4854b0bfe1232390c30727f514662a4854b0bfe138c964848c89c715242a384698d36146206ac7bb01aa31642a6854b0a8e1f046a28d5109c61f6c3df85f508d1103e2a685490b72103a027c04f0e421f123eec7dd09c5333e02e84108f77035462c87bb180a100c6a287c18a92151c66784a5096a353461747bb81aa31643dd8c2f0f823514667cd510a9a152421584a51a2634dc2dc840f0ed62e823e0c7bb185e35442a685490a8e0ff467e85f50856344c2dc840f0f521ef423680af28351eee06a8c59199e1f043dd4d4d9a9a34dc0b38ba12592146a3ddcd510a9a151c3dd4ccf8a92151c3cb87e9174234dc2548d4d176b059c28d4ba18a92152c069848e8fb310442b7c7950fc9035625d8d4501aa344c5d0856f0fb2152c2a384e2974312ec6a2944d07fa301467e84b1199d15be2a685490f2a103c2dc8d5081ab10a46a885f5096203548f784bb1a8a10ac617856f176a2e84602544f8e0e15a25dac5490a8e51340598bb3176a47dc4a14ba1896212ec667456f8a9a15242a3845319fa0ff45d98ba10ade2ed2667c59b0b7a16c4324910e81ab12c469b8d510a9a151c2158c2f01aa1eee2fa80b508d903563dd87c70a92152c247848d01aa033c2fe82dd199d513620184bb1a89512e37f83d6882b16e420a544989da2832873c1bf21cd511e1e2864b0dc551160e6856aa88716a42c5456f8e0e17942b78199089d510629084f1258150fe32884d4a87b35b42008ab8a36f0d748db541f8bce41aca0f8292a87716042d845658aca11ec2b84c0d8c1e0b625a4c591181915965a485e70e1215942fd4b4988f62d2299ad33520d550e600880a3042641aa4e6cbb907ce2f32308c3e713991836308860d0dc5509632686e30c22135aa0fc0a304994f9e1399072899b448c2cd84cd008241aa9b8c59d0425181630386050dc51df63458370820304048a9434f8efa0d3a9aec7012185336627991ec99af336466b81b08c8f191c322858aa6b70d1441d5333a4c6424c20945338e0a4c4a277c4ef0a664b0288fc6f90d61380e23f84369bd737ac1798e029dbf4d6c76f4a0d8c92135229dd433141a235c1548a488a6b160c2d541c787e64cf42d186e282a34b842d5414f829e50949ae9371283d053e0a7870b07b5053e29c9425029e13c40e3810327cd053e0f98539284a4d74a1c814f02a2067c0e3911f0a7613d429a84f102061b2409e943b04fe093c1a4858705ba4ccaa1dd283036550e60e3854f0306428409686cf0ad94f9e8868182801b17fc006523ba4764f9aa19d43305820aac461543394020ab44655431a58204bc1ee535d8a7250940d0916e8a7713c429d5183912e0a5c2f8933c8a77071c29c84f523060784a1980fd286250942a792c10ada14ec36594390282418c0a0810d03c24ff4511935ca873047ca1a9437a37e0d2227ac70309ea15b2a1ac0fd078e454ca1b5183a86a13d48c15437836205448c65183a86603f45929182a86b50cc07e8539038e15b43659183a3fa460aa19c1c70a7250940c19431221a2f3c09c9109269150c6a128539038e14d4278916f0d9615ac0d0847d052e50be01a8054a85b47f400d9153006a0a5aa15ca4b11b250a61608a7ca84f043c09c538b8b0a4e2a99dc5850b554c6e31d84df26352b16562933b155d2b16562933b11cd2b16160933b15895096048808d283f14e4884941f25824bbaa11c5830999508602a8031006e113aa0fd10909ea16caa0ec3f9007641daa0dc03700a950661d39198a7b714f435c5341823645cc3a28b7126814efe0488188a747) (ReplayFast.packedGroup 6 0xf0c1e29189198a0ba411686d70d9e0f1c1e08377097e34ea1bbc59106e6143c34f85670d6a2cf45938af1103e2cbc0fc875106ee07aa2bdc2e30af6335a5bec28725c52cb618382f1189a46246624aef839645b2569c5830b612b361d391a49543070c0469206929b1c1c23d85fa91531c1c24085fa8a1b0714286415982b2127428341938de2064a1ebc70907ad229e3459102914b0e9ca2547e18e124c4a0c7c381031d0d0e38283428fab091c03393bc8e2f163c38b47558b02161c16e93aa8e2f00941378be88e1b16042d645398a724b62385d17316e2381a341c3c70e0e179c3714113878a044c9c0864b064915e6011816500f913fe2c7924524991226982874e890f1c042fd43138ce216c20c6c4e10de20cdc0fc807f260e208c0c683128597436c38485b2846b06bc2a7819d0aaa03245d24029805207cc6414205a4da03da07dc1d721d900a607d802908563434385854f0aaa10c4690810719f210ec6a58ba5011e17d456641078aa6155428440fb805210c406bc6df0d9a17ea014c205180203ec01480d71c06015410b80351941035e07d85af0b3a085c6504029840a300461480250e1615549818cf907be07542a78551081a4a342128cb91a96348402d858f0b761c5c85684890be6495c404880f0eba1cac11a807900fa02bc0a4872700aa253c01486830e1a13fc2bc82cb020e121c06b87e089134a3465c8d4b0b76163c614805b040a3004012870b084a34842aa930319f20f7c0ea854f0aa615442d78ba50b02160c2c9859d015e108c6508079002e00bc39184a323f61c343ff84891a611c5e02d854f0aaa1d3c3a5872b101601e492b80af0be62e9207dcc2901f634346a5924d0e96202c9468cb90b76163c38584250ba617d469040fb914a03ea301c43b07fa13245cf40fb985201741028c01004a1c2c0ea81ed0e9e1d2c395880b0e2e03ec3018d4e8e2f01749478cf90a9e155462984bb096234f469884c900f202bc3938d21090648bc6a546038af20c1c57340fb8e8e1f1c3a7928f19f20f7c25784b91a6234f426488a901da15e438b8491005200bc3018ca1199216743aa80fa840b30a41028d4f0b221f546868225251a32e42128b7d016634823eac2051a9e1644614822500ba00943859242840b30a4012870b03aa0894058820519f20f7c4538d0d00ba01e43ea87230e1a15e4454c4c318a5229e9468cb916fa22962c78d4a840b08943ea80250e16154c2aa915519422294686928d19720a1c10248a580ba02c4012870b00f21cac3a78b771a951f562a98555005600b494e47738b222fe4a04470b84ca352a2bcc0d301a233249408d308ae717fc249420580b60812119c15901d508162bc85750ae60814119457983da1c0c3a385790eba08ca381d25903d9063e19882c90c7a1a04373861f26c61dcc3bd818e8d232dc4055932a8ccf145c0dc915a8ca31924267454b8c62162a1f7c3c70bde1b8a06ac0d509e20fba284c59b07e5111e2b58195095e111a06ac0d5097a114ca2283ee888f14243638568883b057422343ef8a8e0fbc2a688a50a962f142a48bcb01aa12e425e8495083a43e4328819f237514361d291a4894f04441f8c1c1027505c60b886a287df114c1f883ef0a4a2bba1f7c50d0a8e15241f884a717a222a42a58bd70cb21b248b883ef28764e9a0e7c1cf07a914361f885490a961c1c385850d171a2f645d5846512b2028415b93f715a514362758cce894f0fc428686c901aa114c25384eb288a12ac887450d8a92152c2a38bd70e062f6a253c3f10d9e1b2c36380d50a9215142a3909117cd12860e8856a882f1a8c8c893d687e30fc4333850c87e3105c29283f0882f0fc428684a101aa15242a2854708a622a425584b725920fbc2f6858b082e1b4436e86492116054220bc4d3034e06a483b85c30dc50fc628684a10a92151c20b88a907e2129c1f7866718b9129e28686670942143420b85490a8e0fc445480d508a617b422781a70832162c32884a7287d0fc628686670942105c2a38549115217b42a38417094215245d9845307e241da20bc50d08a6105c24a8aa08a1b143425085470a9615245eb80d508a6105c2578aa086870d0c95e464da3f2009c06890948a1b12842a585470a9214945eb44a18a62114c8af436d82be1a541b64445868e0f5a1f8c0a112c611948468be481ab114c06a83f1088a4c3422980d507e2111425086c90a4246ec0cb856a8943114c06a844507e215342a584a10a4215a42b5870703a22f1c4a68465173d128622292c307e1111e0ac801a888b0fc406a854d0a96151c2228bc5114a111c29284950ca2107634684a10b161074282444781aa151c2a68445088e152c8b88bc48943128432644478a8e1534222854b178a03542cd84470a1a193632681188a1b151c2a68445114a152c5e283f10d1a162c223841d1d05111e24a83f0888b0fc422284950a96151c5d683f1082e111c2a5854708a62f7a223c4530b360fe401d8690888b0fc420b844507e2114c223850d03421a463489076888f114c1f8854b0a8e111445386d3165a1a32222c3f101aa114c96484470db21b4c22287d509a5111e22983f1088e069c6a2444788a6035496483f109a61b442238d45882e41da223c1a1088e14321f8c0d50a9a15242a5854708a60fc46a68bd717962ecc6a29353279a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc443e86390db206841de86c520ee10f4442415f82be24e2927c4611105491e1688370a48b236446884dd11a94826050920897672efc4e285151765490e27991c28d271a3c349944281f7165407d522f85e22d22907c3851679481e0dc81b7036a24da49cc1e303c21a541b8453b927214ea321c5df0c8548063809376a3f709dc8db51e3a6ae36da8ebc59501a603ea8d2c64b064d157e375855e9cfb11fc3ed41818382060273dc33727d51fce1bf85130fe5395672a8e7b05e239f287fc39b21fd1e4e1c4833b0f251a962ef86a4a3230cfc86a518f838206048bbc19f027945b6141827f0732093a8b2c33321cd456e33f86ed0d4544560d286e2a21f192c1915103a816203287fc15306d143ee0ea858f0b72475c0f84c7b86060c0476249b598f626d287cc6732561438e01090e2a1db16e413290e38b1e49140f650dd8b2a1c0a84ac265248d36669a582171b31408e36886c70cf53bee08884e909a13a1e23d90809d07023c13d4445888a0dda740c31b0425353e83982569a9b02441414d4b9e9e3bec1738f0c951f466c39e83ba8dfb1c1c8b246418dfa2a3a27ac1cd09e9025e1f3864109b6025a6a2c5e508911aee05586ba8fe705240dc86f109ba4b2c3fa87f10fe6209c3bd90e3029a05bc17282f323a1350e1a290fa9a7f41a488b485590aa235269ec9e91a7727dc19d89e29a5707048e34d1b91ce0aec5574ccf931a320e15d88ac98f70e3413a49b584ea26d4900477183961c241a090da823707043b84037806e4a3c63d8bed190647f469586911a3641a466783cf02360152698cff11e7e0bd480d4d2b98f6445c9814d218a7e060a68dc897222e478a1a7c681069d30a67508f19060e40923d1c7a306060dda3d1c7a31cd60bb472b47a385d60c1477f411b82360f1c68d81c90e8a1f2c09b806918524372204c7a30811346e1e381c90362473c034942c9a1b08dc1d8828298f700dc63d80549a0f4d0c1af910499f328fc1548a0299cb138419d91a098a7314c53b4ccf8b4619542de4cc9868244fa0c6c63d031928d651a818f14b5331622d8a4e997313848c74c7b98f60512659c4e9221d31ee63d8473260532862e2835d049d323613f89f498f731ec2cd84ed0b792d7622a8b5c98f7323493b8c7a991b1c042fd8c838bca4b4263dc1c9006e31ec59d80c90142026c9c591e317ca006a155c2ab142d31ee04789f498bb07cc13f4b9191a2290c1608b908557288415589fa98a723541568a0a978b2f144fa4855856a291a422c855108a0aa442840ad80c202b2626ca17118a0aa44fd4c2981ca006a5e2d2ef164a2f125c8cb9114d20aec4ae4c01952a237c15d89e297b3300459c8bd91231308e7628e6505e23a1a600cc0112220afc50b4c01857a0b044624bf985fa0bd4811437b949628f41bd8a80973725bc15d8b9a97d30ac415a8a4a97cf24ec46c82af11e50c7618e938288874edc22143d1a36e0f4437147dd8fba03a43a24be58c924f22317c62f0b152f7e233873c97b7106483b4bd9857628825ccd42b17320afc15e893a973325b415d8b9896f30e445bc4bd1941e0ab446c4b058c92134a49cc81b160a0a941518938960b242415d8b04978f0a0c032827c978b027c14b4b8d8142179423c9076965f044432484ed09a52cb60dc85130ac12bc619b8b2091bb06f446e49b189e251124d0c10f1c01227e1b9826104cd1f7632a91148eff0e0416491a70efe43fa35ac7dd0f3115ee1099121007241e2222c2f106060c1c740437786ee0bbc1808faa86ef3a8c1748e8a869b192c9ad42018e0a11120ffd3f3214905960b288db058229320b2c2bd057e24f2002cd3f03e631ec0b28ce5000a308c1008cb3045a10c468d818784ba163c10b82870bea49d2002cd3f03e631ec1378025000a08b41e183c7042e49343a3874f0eba1cac5be8cb32446486468340059a7e0f040b28ce50786058c1d6825107621a64116834d030e31ec2c78005184608046598287042e4dea002c18718f6163c36b800507820f0c0b28ce502c60ec436786b1069a34ec34c81a9035a066c0d183c502ce45dc62691890af633120c3c6d7000a0f041e1816519ca058c1d886cf0d6234ec0fa8c2302ce130c62640058782059467283c302c60eb412883b10d3208b43578d3f1a8616340028c2303fe0d342e8880910221d743a8818718f609cc5be8cb2830f061c856434d87860f1c2dd85b91966488c68341ff9a7e10bc2fa8d1a830f0f0c1e28b2c800b0f041e1816519ca0ec43578d431a7e16341d682510d3208b41008279196631ec2dd8217050e00142e885f50862346a0b2c16506e61b5c36786b7097a07fa0b2c187189a0dcc1e1819b03460f041a68435184606040b28274869b061c62683730786066c0d183c11a7606140b48275934226d44de89b083ff061c62683c3078a0f1c6a1830504ea31ec013859106ee493c3a3874d0ea2201c69f869d214e2cbc44f8b2715e234ac9078cc501a218041a681fe86ef1b5c1b986cf0d6509d66a183730dae1b3c3598187189a0c1411683c706ee09d469f925b19650dde0c38c4d06e60f0c0cd81a3078232346114187897e0f0c1e29189198a130c6a182ed06ee31ec1b986d70d9e066c0d183c11a761ad434f8b2f167a0d341bc8cb3135e09d40c3437789860ddc2588d2a83ff07fc65943779a86) (ReplayFast.packedGroup 6 0x128a45cc8bf1172144445d4e8389e60d2273fc1ab033a050273dc2430759386628786d50d9a1ac265dd2af18653086612826318f920be0df84dd0c7620ba608cc1118424a3465d8c8704be3182610cbeb04de37aa608cc2d1816308412e84f9182137ae63884f918f1352e69c82f11985331e6638d4699cf339c63e83031a8d349e68484f91a5920ae4158404998f0bc46634d239a720c1c63c4c3b9a3e316c61982f11875347e95a8cd105de322260cc5530aa213e460c4d178a7a18d489c4c9f8d8e1b4464f4d01896a4e82670d3d1060e3a22664cdfb060e384a660c2a90576282a656d2f3267931ce13b817b2105311e05280a923792d5e4d4851516ad2116446927700e60a144224c1b860e39fa5f2c6490cf521be0f181df227e21ba4dec47513792b360489372951707048b7810322ed052e28a814a937b1c1c84549b58fb618da49cd2610f5e017a425c49509a1211649c88450546212a49cc073050a0a9442241058e0e0412451d06d0275228601f92ce913b1a2424e8b63003506ce0e1808d0a7e06cc0c1489580d6171c12548918152006a1b8c37103620a2c8b347df87924d6415a809f119913f604692f48297052c27e87df26e91e6e226932a8913098c058802109122dda1f4c79b07d1223e0698492911b16142d8488b86be0ec2444c58f218d221e29084e50ada065c8dd48858b3a077c43e48838b3a16ba417c33b105e2eea439c87320c922061e392dd21ca024a43fcdeb1c2921f684885c50a9521ee34d85d490f320d434d87290e5a201c40888778c5615f4418487384c609947284871a496497c950486d804e21ae300922e90a3008c999484d8a6226c2424c1a32229057e1c6815e908f18f473d4843879226d23d1c3730f451c86013872090731a249a8481b903650ca321c4db0c851fbe973816e8fc7055c923477989ce2f922b1c6f70ac514ae344852a8eef1c2486146838a9e1a0a3bac06523f5035606a8c468e87035468f474181aa330239fc0d519591cee06a8c728d8b035460d46c181aa348a352c0d51a01188606a8d168c3703546934589850a01cc8a94077804601da220c4550881127e2c4849e8323137c0c8452986764f8a159c251056510b626d86a487b30dd44de436b8846380a050c0a120ed05be0b7919906d50e3e2168b8c87070354670437d82aa14a48b7436ba8220a820b7c1dd02de078413e82a190e601ca0b7c1e303c20f640b782a1109e0df41b586c707050df61ec816f054201cc1c7884f03f2078c0ef887106fa21b41648f54871f0f641a9816f071e186a150c2a107b20d4c0b7807310c20a6c43a42a1854201ca30dc07311420a8443745cd838a46b21ecd411108e01ca1c7c1e303be33221c1c0730b12078c0ee81df10f2072c10083d910ee18dc43683410c3e21bc0fc8f591ee20ba476e437d86fa21b444a838311390df61be8381071e21c21bec87906fa228a2afc111289101ce039843d83be0784857843c89df1df41d6443d8b0a16ba12dc08d075901ce039888104b621ac157885086ef094c9cf431195163c62184c25304c6386212dc07311024a0c0478849057621420fdc08f250505b6048928282bf14548ad407383c6077c0398cc910f901ce93b816d00e621fc0f181dd03c2223c0af887b0592063c1988f9f1f0a3bc444883a71f460974435415f911e072c0b6815f00e621fc195887b10a2063c44881fb111a2b3443581e7061107ee2f9933a82bf057c0b6c07310fe21ec1bf838102da22420b7c1dd03c23a0a0afc87b02de224430f888f068e21ec0b788910c3e223c0af884d038a1864039887f03c607740ef910f20ba21f41d282c910d64bb444685cd1f460bf477e416f82be05b687e884c82bf057c44886ff0396436c0b7815f112221ec0e5816d00e621fc1a0887d10a20b240fd81e710d62b3499d41fb83c607740ef8e571d9604ac10f8d7e82df05b4447815f112221ec310861b00e621fc42181e303ba077c0f080ed01de0c1c07882f305fe3bcc76f8ecb1de20e9c1a0886b10fa07ec428416d83c6077443d816d060e0bcc17f83471de105b60af889109de222c0b7850f0a26222434493ed10d606e443d807310fe05240f181dd03be07841a3834d09e6336443e86390c920b24443810906ee3e141888ef10eee096c0b6437783c6077417e8ef909b6220a0b7c15f112213bc44581b90c3221ec039887f0292078c0ee81df02de1cfc39d87750ef60d1c1a68cd910fa19248d3888711124f0429382fd1a95057e93b888f0c3e21ea039c1e303c243fc426858910f601cc8a2836906d622440ca86c707220f640af843d06ee0d1c31b437783c607741bb8f1a887b22440af884d10f60e442c481dd03be04ac100863710a205c67b88f1b043637220afc87b0c3e0d1c447407390f601cc9b2888a80e70e74448837303c6078487f884d02be222403986190c3e223c27983470abe10f2039c39d11221bac0f181e121fe21340dc815f111219fc28a839910d60dcc0a586670d8a05c4360888f00e62124900924f11191b1627088828abf1de43a181e303be07843829023221e19ec1b5887d0c7219241b9888710f61d0408491b4887b057c444867f0dd6144c0dc87fd10721f8c2b0855f0d461fbc26c8619087a223c88d887a887b1034229815f111215240f181df03c21c14811910f0cf6)) (q (ReplayFast.packedGroup 6 0x4f407681f3035e33dc63e84c3139906be36681af001e06740d5813d21b6020428786d50c22003c0ce81ab027a040c36d83270d9a153c2a98551098619ec8ea888f14622d5a0d7c00f033a06ac09e81af0d9a069436d8cd719b6188c14484c30cf5188e28786d50d9a184626186b08513003c447869b09863372045c28304fe08fc1d840818b3a16bc040847f285e022a06bc265044a438a045c00f1cfd02062ce80d70b5d003e040808b0aa615540079155051233fc2c8865d0cb2154467d869b0c2220344038623176217fc65f90d719e9184604585530aaa003c8aa828919fe33ec34d859d0b5e17cc04085910b9e2f242dc8cf08a8b0d1c1d8408b801e0a24308812b01da02040f2808b0a9e154432e86591c3212c43898b430a8a008420083ff1a8e34b468e85ff169210c46104713801e0a240458e190c2204ac07687130a8b2ffc2a28c5e8e271844007808b051202040f286df035e1c4c18a918922421c6420092ab19cd1c6600786110512386408189ce8e271844258800f0512022c70c80ed0102153c2a98551198e352c62f840109922eac2888bac8cbb450c0074611811606ac0ce813b0116003c0ce863f1a86450a2a2cc070d36300a040c1f3010113ee2a985550c22274a040c4fb0a8a003c0fb8bb7011631f40408c331912143c36a86cd0a9e06740d2871b18ea10c43588c8703064abc34d89ae8a8b0a2400744fb801e0a24045850f03e6020426284850f9902060458c7d001e07dc5db84b1025631e45fb84c908020202265c55912890a262ce86730b6103ce45f84228117003c02bc6792285003e02b8137001e07cc63e800f03e6015c9478c6d01e612bc63c84c901020ff463a84250ce62f5c63840818a9e154c2a88bab175a37ac2ac842518e9015e07981ab033a020425c80f2801f03cc25c800f011603ca007c00f00ae041c07986730c321b7c0d7854f0aa615142a88137193a2fc467b84af1a5a0a5c10b8a5114b2294c50184cb09f60a2432e86f114a9003e02b810701e619cc0f9854f0aa61c4c095943b0b662e1c2578c15183217cc2a785530aa213245d58bad09f21564007471389b2022e0d5819d0103130c09d405b842e2e1a02bc0f303aa07cc25c84c3095e041c02b8c9d189e34b467b802f004e0f8c069808b1a124a342158cb50102309402d81670e25022e0838cf709f2085c2a985510aaa29741f38a6480af041c07984af098619cc0f9854f0aa61544a1d85b3170e015c61c8cf509f21c6426f808a98732f5c60cc21719352f5e2a785530aa2132427c8c19011713845eb40578be6041c60a83fd001f015c0078c4880af109410b8c94801f009c1ef81d50aa2155468c8d03192e034c946842b084600bc6578d250116015c007858f0b7620442e94c15842e324a4bec51112f9304694c818297d713241f549cf8a9e15445d992b70a2614444e44819804a2d223e6c5510aa630ec86b8d2318951c6e1fe8559168903ce2a98555139e03cc2848cfe81e7273c38d80f30d9a1b5428786b10b22041c6208cfb096212ec34d8cf519ee17fc3e68623102e20643ca87c710162f2467884f917c31054005857297934a342158cab249630525d8c59105e247fa4e7c71b01e607cc4e6c6cd0daa143c358854f0aa6273462b84b1097634d46a084c918be273c2888beb175a10941fe8d24939b0f7c0ea86cd0daa143c35885530aa215542c78bb10976129462d8c3718961a6c2ca85ff179227345ee4bc9989613e4622928d08562f2461c4bb18d9a1b5428786b10a9e154c5d88c5b1a8e12c462f8d390992273c28884f9175a34541fe84251a51273e2a785530aa22f5c08189ce97630f7c2a885550d36317c64e8c4f0b2a12c469685ff17622734693928d085632d45e4cc110b7642c25d8c54f0aa615442aa8bdd17c22f245d88d2708aa109468e4c5f8a9e154c0d2855118be2f745f085130ab231844e94c5f8a9e06942a88c5f177e2ee42ac8513139231869b981030862312262fc54f0aaa136c605c3e717a5223e3e6854f0aa62f045f184db17dd1f362a987cd09c213745d847cd8a9e154c5f084df177d1c6e07986cd0daa143c35881f30aa615446448c5f190e30cc34d871b020e31b425884bb18f237ac63e84c917b91c6e6448c870d363a242c6928d18c21c6c93f8c6c8e37223c0eb83df0b2a096485840f383e603cc6448c5f190e16340eb869b111e318c38d8c71251a318493f8c6d07be1654858825f0856302a38dcc8918c6075c64387cd0e35318e2ff860118c631e23e6c5530aaa164c2ca83f318d91c6e1f0888f1912163438d87ff0f9a205c92e883318f24a0468f488f8b7216ec638928d18c103ce079822f8b1e16446a940f381da07cc1178ca91aa603cc9408c3b04ca4a0466880d1004e485a079c02701da143c2628d39020e034c09b8cff180e086c13281ed0e9e441c38f80f32182059c1ff8c31086234a2117c1f3060e08bc24280d30bfe20549528731220e1f1c40e925d111e20cc688842b182108be18380271996326c6529281191e1804419881f0ea208ba665c217060e009c0f7874d0e96201c4058ef90d36332c0688ae69dfb0ff494b4ef98c5615f43008ccb04ca175a665c5530aa2332c86b8d349de70c0c13681eb0e9a1d2c403880b0c5615f483a4e898bfa17fc93d8c7898c74a0463148bf802e) (ReplayFast.packedGroup 6 0x6a3f7c6cf0bf5127e02a85b10b5e2f242f38081069a178436986d9240211fc38084f3039207cc603930f0cf6048460587ef28861fdc21a80831642127a3fbc0c9271a1fda605c5e10bce11fc047828304fe032494183510136510c1aa849e980f13cc0e484c30ce618d42a5813d0fde023c59d4bc98b6201542ee85ae964313cc86684c5025603fc33d864505b52bae54b8b31053a2baa4d9ca9d09b62a6a3d1cab907fa4c623cfc7a310861e7c5908b33080e2cd23cfc7a31366210c26d8b348bbb11fc24344739a6e2f24212847308a202a402a440787ce17743cf8406941b50fc50685b08897114c02a80310896300e4268a5fa78e11642318a5e97ff00746514bf78ad615a40cb91f2887f11e48454337887e466a0fcc1f9066e421a5f8c19922f52f761e2810f03612f5e15d8a24979b1bc40de804b19712f2e0e4809f03612f2667e9420976f2edc5e488cd14aa33f46624bc988c2115c46a8cfd14bd2ede52b8a7711ae115467e8a609763171c0f086c90db216643239236975f13a48b94bad8946162420e81b097570a2c0d8491b89d2246a276c589053100f601e803903610b3617982cc863b1924276867a8183030405d810f068a45440d8882102260c748f4806902c12d5e03481b08ccf1a041c286668edb16441778027242a1db440f875125592d2621a8f0c86e328c45098047066a285a007c00f06e1228600788a0910b003c442487d801e21f25a1c00f181922060078880815b003c0564a65801e34aa1e8c00f07a10c76007831c8bb3003c2ec4a5d801e48123eac00f0fa90fbe00783ee8227003c0894a53801e5092501c00f25990546007815093a7003ca1a49cf801e4cd2030c00f00c11836007860c8c0b003c30241c7801e071a4e6c00f21b1272e0079446934f003c850494f801e4b8245fc00f217d183e007860e911f003c8e340d9801e03623e6c00f239d1efe00790f2851f003c1474173801e05ca343c00f0d0d1ce6007912a8e4f003c8774719801e43c2389c00f21211b8e00790d28dbf003c83f46db801e41f236ac00f0dc506c600781b08d9b070c8d8462b85460a944994611801e1834984446b8c8e19ea027c3ff087600b4027846a8957003c45083f681af17d406b4235801e170443e41a5804a008c72c419d8be64d82083c5ff23ad020601a917c80530e34873400f833a1b7c36685fb001e00a40408435033a08d2040c1a5033a347404086111a310206255819d1a5217fc0078029086a3074083928f19e6132425f8c4901a6008c04084908c23003c25480288ae742b4012920a8aab160c2d74553968a13745a0454f8b2a1ffa083c1a5020d020606980810e710b7e91683488357286459882bb122502060f98081034b003c25a8028833b003c217802881030204083c00f005206ac0ce84bf0275020604081a5020e04ac6274107834a041c040855505be30ec3e68c5b18660f8c2ff81d50b224c0c2608c41186e00bc2ca8555260631040078029085e10a462b8c49188a16e41fe84fb88760fa216fc12b0101069627d85552606041c0d28d23001e00a42a98435085e0b7c2a784c907fa2e7c39392b9175d153e0838cff060e4a7a16fc10705bd13ee0838d47060e31f216fcd29060e31d2083c107001e00a435782df0101041e08384ab801e12f40144107895607cc6448cef0602041c62d44c1806a49ca255c4ab03e631ac1838107187d12b6010802b04360142255c1f306060c140838c32834b003c0148485095612b43e64081834a07cc633800f0052020466e8307097e30f2040c1ab033a020409e800f096e00a216fc673045f2b4c31b418b83162df20d2c1f3020e003c01484bd034a322417f8c32834b0bec17e8c5a820f003c25f80288103003c2608028801f0204252800f020e07cc63c4107801e08bc30884fb0349003e0408551094a12ec25c8107001e0b7c6698cff188233d464982ff004e08bc10c877285bf02042a8857305be08bc2a7861085bf009c0f2800f0db606ac1938081094a12e466a8d231a72326c69a859104321a6c0f78ef30e9e1d343a58ce3220e201c405862b17620a242fe8cc319624a941aa80cf05bd15ce0f280810aa212e44e6455189e6450a2a7c4fb010212e436686d50a1e1ac4007854f19ba345465e82fb085616ec8bc8c308a9f034c2a785550bfe0c1c94a883302c6205c4e787c70ae612442898c0a89f7020425c86cd0daa143c35884bb020e003c2a985510aaa13e45e68bb917ba0f9c6698cff18820bfc2ff925d0f7e20ca0d2c08109721b3436a850f0d6208bc0f980810976041c287819d034a31b4638842b030632ec27d89ce8c2308bc04084bb0972003c6a98c5719b617fc17f81f3190e164494a940902ce205c61687c708564974688422f8c221a6c11781f3190d1846117808109721842117c08109721c6411787128e33020425d842b0e3217fc34d8c571a22034c01383070e72497238cc42b0862020425c81070a9e15442aa8cff1a52345427c843b129e2f2c046851713951c4e04084bb0972003c279871319ba316c17d80d315ce08648a18ca88e27003c34d871901a60c1c3898ae7182608648a18c0e8e33020425d8c568e27098c40a465d8f2a1f1c937462396ae145c28889a68c2307cc644428984ba49820d7c4c917d6487c61a4081801e06ac0408107033a))) (q (q (ReplayFast.packedGroup 6 0x674950415b8b1a16e41f084f90bfe20042bf87ab0f2e2f82071c00500aa127c2c281b3135607cc2cc859d0b2602bc981853d095212fc21a842f096a10a468080e703ce0f84071825101f63ca412f8e091e4e3c8476785ff0b1a008c8e985b901a6075c3ff8f130e620ed407b8355157103ee0ad80fb1e92180c79e40fb81a60f842dc82050c063cfc70580fb1da508162dc80d307c23b5c7078f4b01f7017401185ff0b1a03ea0adc3e11e6e3d147a08f431daa10ec2c683fd0b72075c01783e9167e18745d440e38502056c1028f371c1a038c7a14205840a3d2479e83fd09922d02102c0d307c216e41028e151c1e37fc70585ff0b1a0ff40eb802f09f50816011820524c50a061f08f291c123c9c7908ecf0bfe163401192630b72075c8c3415b87c2056c79f8e0b1e7a3cdc769827b8bfe163402e80230b72475a0adc43b02b60ff44df8b9f01e2132470693331e85079e7978f2b1e5a3cd47688f1d07fa132406985ff24422faa0adce0f10a23d22073ce611cbe399473186031cb9038e011843b2665001602a849f0b0a06cc0f985990b2e07240f380050b5211fc02380e30a7a12a425f84350a6212d468080f320ce1fec073828301ce0ec413f8b3b06aa304a079c0f30aa5039e0238ad502b5038e02a800508fe127c2cb87db00aa001423f849f0b2e1fbc02a849f0b3a00148a58585036607cc2c081c901c6129409181370fc2039c86581b1013602e49c6836b0505039e002805501c604dc3f0849f0b32167441d8123094a13a426c80e723ee079c2d48047229616140d989ab03e616040e4804504f6023c05c8083076e06c400d815701ca2bac3cf837702b7056c551427b8fc247dc8a5847f0192026c1b5827b2712056c130830882b7262454a8a9d2322278a071c055093e001407385a908fe16144d585990b2e160c9819171098a038c0908c2081e7138426f8b5281c711fc0e491c501c5039e23f858516cd00160f38055093e16144d581f30b3216742cb858303924c0c2d9855f09e60a04222800501760a5c036815b280627d2036c4f30df247b441c86b102561b5c30884c4800b127c2cc89ab0b6613cc22293030abe01542c281b30b0616040e480050df247b40958121098a2274251801701ce108c03682cf07860eb404780f2859f06c405c843680db26ac35c40058b3216cc27984450b3a0d34981855f0b2e16142c181c902b62a7c09581210cee13145908005078e027c3e68bac800b16cc16793030abe16140d989a3000a2ce459b86f50e0900162d982cf172616140d985b3024213cc981855f0b0616040e48005219601b48f5801b094606c436b8b6280db005c24e84230496023c21b40058b2e16142c1806d01ce12741b4910510861c9c0028ce90ab2337a036d1eb0036128c041841d083e01b254fc1c918391c1659b8b3516622ccc57481b9085911161a387050cf5056e0d983b1078611148de809b02b6269a222c5b307620edc04783c32606157c0f981c9136a1c9c1ae827e8503127c2d984f303ce01542c281b30b2e072429e84a9097e10d42178c0d02420d1c14083b107861c9c1ac8c12850316cc1a381210b3a0d340f985970b06072422282d907861c9c1b1828104ae2a544f182bd153d11162c28c1283cf015424f8585036626ac2cc81c903ce14f425484bf086a14c4292842f096a340460585970b0a072409084450b66304c3fd859d0b66452c0f985850b0207241a480c9013647ac16883b10506093c6078c7b180d20861e08709129d111609081f30b3216742cb85830b520d341a3867710421b541e182d907621112410c5850b06072436b910518260b6c072835906c62f2c14089f483cf015424f8585036626ac2cc859d0b2e160c98188211362079a410c055036607cc0e480bb08fe16cc93b855f09e60d3408e84c5219a11144da81210cee2c3c36b88210c212c3e36a86b107860ec24dac4f32046038a08ec4f3025646f408e80ff0cf647b416d86cf20ba06c40ad83b08367040c0d941e7935607cc24f859d136a04dc09581e7098a4c64616834d2199079e4d581f3093e16642ce85970b06160402a80af260604dc0959171098a30b42d4834d0cee0d1c5db90cd03ce111461287a31dd6023c07983b11c362c3a079c83901e610da616c121025604dc2cb80550b66308661087fb06913096611830705de3f02610c59d0b0a07241e291e701d247ac3fb49b59356127c2cc859d0b2e16142c1858100aa0724981883b184216cc3f08b67136a41b400d813d094a1f6c1b5844505b203941e191ef0362108c05c8e0286d70ec41db91ef011e0daa5b3c1c916cd30860e4855f183b13cc81180e316cf46f44dac08316cd038e262813d01c6128c0cf906d083e142a4d5c49f0b3a165c2c28055039212e426184af097a26d42d986730c6a04f40cf81a9021641b4389808313563054882823d18b90cde4fd8a1b144a0cdc50f4c199c0a3c340b38e58982b107c28349ab8b0a14cc89e89f4934725d44d182bd13552d1e75b8f3905de3eda12fce091e4e097c772445b968e2cfc22d8b44936b165c2c185a908fe26d2609c0c925d603ac8f54c0f9a9e2b52606c1c918172cec09e4b8fa82e2e3a56acad5158e2b0426e8ac2980f3e3480a8f171eda061c81049c38a2e14444e14bc99f02085c7a347f7819210d404184c50f9a) (ReplayFast.packedGroup 6 0x4c00a80111002097c26184b10256040c31181f30f460d9c2d88ad32876165c16d905d0bf62e9438486fb076249ac225425f9ce6085c0f98e5c81cf068c075884d040a2e942f99303000a00cc3088031006a186425e84a9097e10d4214825f119e39cc6f880b51002085c0f980e6919f0ff4135843b1d5e37cc26480b5128109ae49f8a4f054a2c2a12fcea71cee3b0c7588ec51d7e37dc2ca81d704d6097a435c24b10d650ea14dc2af05362bf245bc5e10bf521ae12593c30b02121c2d747f79e16085c7b14611a89228342d884a50b32135a102c00500a6001401880350c3200cc009801503464c0c102812d097e130c2588a0d103607cc09586231362049c09683670b622b4c2cb82db0fee22745c3886b25da1f6c51886111fe23fb434d8fee913b3ce482582f11f6d21ae19e87ff9e0e085c7b047f78752011c07993ba86cf1c0459092d50bf5081610281f31cc1081630c881b1cea085c1028367053e4d943848aef0fed0d9e2d885970be609444a68ebb0fee12e425a84a5026e3af475c8eb51d220bf41b347f7941a2e1c75b42059cea085c752855f09e6420493b8eb7100221ac26487ff1d6a1fdc25482051d71206e2d992770a7518668358615a76a0a5a102c6590b22186414f853b103609443808ebb0bf608148a086151d5521ae5c88a4320d621461548a069003235446684db11a11ffe26184af1d691fde82284b11d791b3630090b0848f091c98180050066283401a81a300a6154e3fb85530ffe22dc468895b12c2145c270895f24ee0d3449991651245154e4a0894b116a23344a2851709ba252493b834d125e45944904247a60600140198a0d006a00c400a8011034614fc36681c114ca040c09e832b03e6091c2a98acd012205540c483a50fee21443ff894b128624bc40089448fff136c3ff895090a325644ad89611266200628890e68fff0f9c26d8f1f1ee6085c46a47f7a0524eec46688cf07ce23422a9c8e711d623a447783e709b640a2123c2512302091c546444b8f9a112c2a987ef92020a8c49847cd91fe24bc15188cc8aa7112c22a93e50546154a3d1d3f5122d1e7e62e8437244647bc945472f860e3a72382ccc91ca11a267218f3f20a2411406982fb0e5d188e41d834d08b716642d8445788b6188c22b8b5c8c47116c5a78461169906960d28e288c3b3ec47428fb91f76009c918461197822f8c5ea8b7517de190c58e45859efa3dac3508f7a8aff3cf479d86a11e2915ce68b87188aa72c4422c890689f7233422e8a4e88fb4cdc497441f883e11145e9845912d511162318956883f252c5d4845d177d0f8e56c8ac915a22a44570864315510ea650e8a1b1426286450f8097118906967838ff11f420694435436b8b1a1a6c49c43678b1a1a6c881887a86bf0d9c12742cf854a0aec57f425f8b720f842c685ff216642aa0d1c005006a00c4075842f04be120c83585f9002600440d1829f0782072c93b9159139a16c44a7835f1a0e0ea4140c68902c1068e0f985f7006a00c483585f9085e10c400a8011050609fc650836909e649dc14081a30e260b3a0d1c6dd03464dcc9018b0e86d316c4a1d894f0786093a184d347265d0b3e0f985f7006a00c483585f9085e10c400a8011050609fc65086b1129e1b542d8866d24ee0a0454583b08503067411f864684f726cc54b4235802a004412882570496091c2c0943b078608d212fc47b09ea16ca102c69b10f6497c316419d87861a4c36a412387be09ea08ec5ff24b903ae029800481c70f0c1ad87be819301742b940b983ae056a002d30300aa072424f85830b0a165c2ce859903e626ac0d980e3000a12c42529171017210c405d847f052e16cc222806d136a19dc4fa940304fe0ec41ae8b0e8173001425284b101c626ac24f859d0b2e16142c080550392032404780b9052e1fdc1e086cf0bf627d2064c0c9086e026c8f5849d0845001600280eb03e631dc07189ab093e047400280eb01c6015424f8585135616642ce859702462d9c262412383e63b5427981370b6620ec1028f0881d7038c00280eb033a26ac24f81f30b3a3b6463f8599090a32cc2cb811d1e76048c27981370b6620ec78682058ff60a02091c485098a3d1c09584c907fa3c3410e8a50823b16642ce859700aa072421880bb08fe0a5c09185b3219613cc2228c8c81d7127c2cc84851966038c02a8585036626ac0f9859d0b2e160c0e480eb08fa02ec23f85b309e60d34222806d098a04ac8de811d193e2d8c3118a25167a0af45b240eb890a038c0028055093e16140d989ab03e616642ce85970b0616040e489b101d602e4041842b003646f40ac84c509e604dc2d9883b0ff617ec3ed836b040a1b3c27c812301ca41743118b5a840b3b441408f0481d7121407584368247269c0d88123098903ae0e48b3b01924bac04d91eb237a108c07584c523de0b6409b883a833b038c0028055093e16140d989ab03e616642ce85930b0207249818f291e4a3b3c0eb82051e3a10ac2128e0913623c9c12f8f2107c617fc0ce85bb1dca4a2c03580c923de027c127420583e63b3c0eb8f29040a3c9a140c21d06e1097e78f84b1094a39748b88f2302ce15644e289a913a21e8c26f90cd069a2762102c3e1081a3c942dc815b1e4212948b8819d0c023bd4847916b21ad06762c6869b10021ffc40588170b9e)) (q (ReplayFast.packedGroup 6 0x16c07d830705de075425784bd086e10542c085830b32108c41d91ef05b6488c7d08f851f46061c7a941ef842e3d920eac2171ed103ee0f99303000a00cc30881a300f2016c7668f030b2a075478684bd0a7a12a425a842901f6079a0eac1a31e0e3c3c2fa8e05016a01e4766800500621864008805b0a1e20d421b87230e5a10543ae88110b022df443d8ee11e22092c257879e8237139c26b86c90da21b6436e85fb02a101de22e8ac2801707cc03b84290856002c02d80ed000a105400885810846075408d897918320c1c50c41d580b6002c03b842b084a10a40f98005002210542c0842309ee07540298c0283ab3c1c7f68e291fde0fb40b3869b0e9e1fac28e407783e60754005807900b603b498181ef00ee3c147868f07086226647028c191e1e008c02e85b9194d01de03b83ed0e96202c3a7872b004e0fa47f7900108622664718805d21450fa62c885b904ca175c4a1869b1fda10c4717407787da1d2c405874f0e56441c3a38753060e3f3c7af8fe31fba476c2188e2713323f9403b82ad10f507be0ea800b00f2016c98181ef07d23c147f183ed0e96202c7f2869b0bea09942ea43e987d23b347b38307119d0fa621d81d70b2a0fac3a383ed1e1a0fa426c84a087db1644013927887d716540eb870f0f8e4a5c1fe83e9060e0fac25288cf1ff90fae18388cf1fee047480043e99e1e3c34785815b094a3c220f7c95f1f9d0756005807900b64c0c2548435085e12d411a81f303aa3f3c7818e251fb20c1c38b41d583aa3c147af8fe11fbe164418383ea83ab0f7c21d81ef0b7216342458e051c2e38b471581d5005e16541fe85ff07d107be7878ff71ffa3d9c2c883070bfe1324017859503de0fb2245c43b08261ec43d487510e221c847668efd1e1508d67b08fdd1c523f447f781231fd1041e02e85b90b1a041a005c1f300f2016c005842b084a10a411a848a888f078494585c7226247bc2a59089244616ac0d0906a846b12bc25c8429084a10ac03c9303000a004401880330c32184420a85810b32108c41d8235088e47bc9118c5d13e627944f589ed13de190c4f0448b9e223fc48018e3310e6401405a81670b1e4dba20ac005002a10942d885af0e0222dc279836680f300d42ce849e8017016c981807908be15ac25c84af00163f447838fdd1fda3fac7f4802709f21324069848f0f9e1d447f782650d7d002e218800b1f9e3c147af85691fc23f7c7138fe51332009c017859502ce1324069858f249a1c0c9b78747055a1f1c27f857d0921002e07684151e063c3460c8e051e1e3c2c784899909f2008c02e84c900164e5a20ac027082a38c47168e251c5638bc4cc858f099213e44a881ec882b098c02e8027082a3fdc80080d302ce19749cb441580ba009c0ea858f0b7249343a3874f0f2a1cac20a807d02ce3f5c7b28ff5005e1654245456b9e223fc47f39003004e10c44cc8e33200a017492681672425117e25e842f1fe101e602d8079097a10d478890051c663f9c013858f04de117c9264079a60601e47f38fcf1ebe3f8c25c84af1fc21ad47ef407980b64c0c4928955097212bc2b58f031fa63f5c712802704c6034c02e80b500f21974391456b8876180c2b58f0d09423c2a301ce2d1c56180c71749559fb63c444aa8e32924b016c981895f0876256c4ab84b9094a3c448028ff90bea09942c7892492af10ec250895712c312bc7ff495b9692256c800495f9e063f644adc0270bea43b24acd0b903d9255e21d84a11fe63ff494885f50f2a3c2c132858f101242aa250c4530941255621d856a92a3002c3a349438b72009492684ff0e8e1d3c3a587530e56202c9318831055a3f5c8ed8f648ad33fb42128fe289430ff42ac8ba3094215a247fc4bb094a3a4a301c43b08a6180a2b5c2630ad50fae2ff84c907fa07bc1f548778d3621da2bac26311fd15ae47f85750ad5249685587af2521248e85c887a9243163c2c88ec880171e543e384150016123a35ac3fd0ab2132435a8bea91ff02d40128c990f31180e30183fd0ab22fdc5d1456b816a017491e87988ad30f742b5856903321b2c3838297247523a61aa9222919f17d484a479da1022e923ccc02524c507be3ce87990ea21e5c0f748018dba1b3c33d47ef8c9204623d3c26f0b7213fa2adc0f3008d07be248800303dd0d9e2a5846a840b16e43d3405ba606011400281a3006200cc01a8619040a1844075884d174a016c26c81370c46039c093c26b0f9a297c09384550fdd049e4a8895b080e2492073c70915dd016e0758205034621345d29303000a00cc3088031006a1864073805b024e097c135c36708c61174135436799822e2a093cba5008a049c4a28951120e23544ad8407054624943b893e4824f2e940938a5f08aa2404151893104bf49dc3848b5483f3165c2fd4127919a250447f87cd03e649dc3b88bc9129224842ad863d03f1016e0d180eb109a4c0c00280330c22081401880350c32016c1fe826b024e25044a287cd09ba49dc4aa412788ba2c341528a5480b7039c0d180eb109a08145d29303000a00cc3088031006a186412f81271ce63aa42ac8cc127ca07cc93b805b1cb9049e0d1884d260600140198611006200d430c8015098612c409581270c460d9c5c382a505764bb4544425f81ce068c075884d040a2e9498180050066184401880350c32) (ReplayFast.packedGroup 6 0x1102083cf0104ca3f2a07dc845012641b40bc40e78b0e0b62071c33116d503269918a93152a0cd402340b9840647e203bc077017101b60c3874e80b745c456a4031852623c2002c0eb0009002e29987e10b650016036800500f200c430c80330016016c07680c909e616cc073829e81930cac09e81cb053d01b6005832b00f24c0c02280c908a6038c26c84a5000a004401880330c32046c075806d109a04cc07d92ed024d0226044843700d609fa071c0eb0192114c07d92e9109a002c1958079260601144228005034a188c00980330b2e50fc41085a9227a2da4071812681f7114c42680eb174903d63468504819307cc06440e394ce2e3c26d84e10c562c52064c25100160cac03c805b2606032421a843108560224048808f034601b407184af01ea03ec13b905b020e009c79d8ed31e2a3bdc0b4830d133d041e195905b020e48e439887350f8e1d340f48f3b1dee4a6c7954107a082410c79b90312462404a07dc0fb03d21d1c3a787530446041c8138f7727963e4a083c2fb020d07a617d822323f103ee79d8f1f1e563cdc7748f391dee13e4959876b00bd03d621a8431085602441958089011e01b4071860b011e079c16d40e384a203b407a84c501c6413482390351ef640ac79d904f07c208742ca80270b1e196c57390fb0eda033c2fe82db1f71038e12880e304ee07a486680fa80db2114837832700da07f636486d90bf503ee07a8f8701f63b4c78f8f3f1dce3bdc2ca83df0b1a1a6c36640fb804e08d47bf8f9b1f7a088c14380d1061a07f2071c0f50d7203ec82490511e7a4064071865b04d60d2c84740fb848e3c5480780fb2035091e0b486a1135d038e80c816901c5068e064842b086210d4128800b00f2016c98184b9094a03d4123827703461ae41a5916b05be009c12590512086413480c8591254d0b7e2bf8f3b1e563cdc27c8b5a8497009c2c781f10e9a1d2c40387871016092c43b9041214e405a125d01b209e0f2c0b48394848f03d40f48233004e163c0f887470ea608d47bf902d1f36088c9e54235804e163c0f8874b101608d47cb92351f2108d62c782890d3640d487a8f7a84673cec7958f371dd23cfc27c836a83d33df482890371e7a43d47cc41a38192023c03c81a3078e07a436586d30bce13cc0a841e9878e0a5c0d081991399068e0648089049e16040d141e7802601520d1c4f30b610326128800b065601e402d827f05064a0c064842508524a2c5d8806b1082079c0d184b901ea092a0f3c3552365068e13f80c9251610a4941807900b603b40d184af088e47bc2cb9223052e44f40d3823283470324212827f17624a2c98191cb001601ac03c9283244a171c214840d05060dcc02d80ed01ea131424d8503093a1404898801b0b2e253c3df913d07a6488c1cf83a11362068c12393bb015e156ca21853a83470cdc4ba40c984a2002c03c805b260603240d18436830f008c883872b25e1041e88380d32549032625e84a9085e12d407a818700461a2406481e71e7a3b4c78f8f3707c2041a064c023102a410c8138f77208a40c42c685b9019200bc2ca821d09fe0756156870280db043c03641879c16390c40a8e3a81eb0bec17f8f3e80db469419385990b55002e0028053034601b42d88ad30b66165c3ed86370015038e07a87330e6a1e143a683970afe1614013821703d1002e0c3800b034601b42d985b10b2e1fec2cc8ad300b603b400280790062186498180330c2204dc0ea80e30856004c26284a322d60b7a098c6a10d3e414207dc69b27f101b60c3805b01da002c00281a300f200c430c93030066184409b81d501c602442158131109a49dc33983450cda19dc59081f300da03ec11a931906e60ea41f4857f042e16121f4c91d17ae2cf2135c0ed10da187211ac84d01f64c642a983a903f30a9415d8ae881c704c4018843703f219cc33681f300da09fc14180e3073e488a036cb5100d907e621b80110b6250ec2d98597084617ec36787bf0a061e7a0eac00b0262068c0c380050026004429e84350a4a14fc07185b10b66165c2fd86cf0f7e05840f981d483df241c151893683ab09fc1ad828281c704c493b81f304fe0a0c07183b0830f002c07581a300f200140188619030e1b1c33b85b10b66208414f418781e616c40fc85b281e749dc14f407781e601dc55f40f3a766116456540b9a71e23ba005c079260600140d180310066186430880f3086a10ac00584b9094a014c26c8045109a188c279881b0b62039c2c981271ec23f747f68fef1fe202e47f4400b83e6002c0d1800501e600cc03c801100b603b43ff818700a605e404941878346001421a89b1085600cc02d80ed011e42a403c80050062186498180fb84d6112a079d30300160014019861100f200540d1805b030e07cc4cc824b0fee03cc2988429046a03ec0d2c5b10b5e1c0445b836681f7156c2d4845681e701e400581f3030e266412587f72606075400280330c2200c430c80130022068c02d80ed086e26c420a85810b061664211883b07d212bc16d80fb01e607bc38d81a487d347bc911827f04f5092e98180050066184403c80310c3200440d1804509b212d42528437082a16042cc8423107647bc911827f15262a5c54c8407153508d621b84a9046a117a0eacf03042e3d720c3c1f31332002c03c80050062186400980110346))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc93b939516be4d640b48455017617dc839825707a603ac0d687270bb2505205dc00b04a241cc91340498016013c1288b25039250ec56980490bf2094c83980bb04ae0f4c124835b07861b544a787cb17ba195a129c1c90016094412980c28093002c128804904a741cc222400b801649dc12985b284b7162c16a91ea84a7002c93b8446801f089410f8ed8801707240058251009e094c99c8263078e2c943868bc511364afc2ce83190eea0d6c1aa800e84a70724005804f04a2096c1e3809f2292179c4e7806504a60d6c11a425b84a20a840059073009e0fac38093950cda4d6421f8b5f02d21154226819d04b5113612885f727362a321f5cb251cfa0faa131d3b904a70f1c44d81138eea1c9a06dd3b90e4d02fe8a191e68017002c027825101b6098c1e38113017e094c2ce89a1224e16cc9dc843b1135094e04f82528227072404f915d0b664ee414b92dd285a1674089912c84c7072404f83c72292452c2f3859d134206c473e8262876716a40ce87190765036e99c82510542013c046808308fe113424080dd01b60edc1d686fb116e4a8c3be4481a35e47ac8ae444da6720944150844d08bf00dc8688004889b020c8a3444b8c0a18da223cb2508fe1fea222d38d04ad11063e5865688771dd403293ff0bb1108e3ba85d88837277428b851113a9105636c86cb0cf510362cd943e85bf1b8c16f44078da2101a0e1c1c30fa90f4e2e283d2880f172413043fb8d2a4d3a1f5c04f04a24c2a1f4c38b13950f8645083fa87a70d741244135826a04bc0c143cb883641da135cb7b16de09ac5a241ad833606b406143a98df60eda1cbc8a107f10e5601e820c82c301840b043938da20d6419442698d5209a21c5c6d106b20c92157c855055e0ac449b4377878e0a4c83c80390635084e01c821284b3004412c436b9e223bc41798e5886d346f409d434b8df2272a19bc5e7050a01cc1e387010c8e1b5218dc73904250c460dc81b511a90c3618d86d485bf1a3c2c540e381c62e52159cc23184a2b5c7a5429b927a24dc488893b126a14442ae426b831e2ef2134c6ad0da9099e21892fa84c70d6c0ba83b284c3194c327858a84830a1403983c704820d6c83681b08497170c36a4203816221fa0e1c35b0361013e02781a384a241ca07cd15701f1041e2d28e8081fb1be435940bd8406070a027c2670862099c0d18065020e094402780bd222e092c049814f174a41ac0d0853f01f90966009942c8497041c05e82510237027c13040bd84ce046c0d18065020e05bc128828b051a00d412581a3020e0a34133811b00ca094405e935d0b3a055e0ab8235a876093205ec267023602f408381a300ca0a34a16828b0c7e16cc1a281128237013c083825904c609a48358777023608d2134c107222e2e948808828809f013c78a82691e79098e8a7810684b3068c0278107051a09ac2fd87770df6046c12c820304c6360c14d8f1484c709a46c88f3d016e098a08dc267009e041c15982691b063c541ff811b1e250ace6c88f3d07fe3c9c08dc42b023509ae133804f020e096413582b284b3068c12c810684d70b7c1348d831e2a0ffc1358f1285bf16746c88f3d07fe100c7938f490b56139c44b42b794be0abc15882b5a7ca1154498429d834206640c241a3809e068c1884267809e099a132c00500f2445a131c94b071624ba08dc44d0999013e08382510236027c0278261a296094e9dc8296809f099413082631c6a041c027843100f240646e3842b07fe1134995900a809f041c08d80af04ca09841318e350862406403c8dc723b2437c010842b089a4044995900b0876013c15b8b7e848f001401b84728237099413082531f1e098c71a810704a2091c14e91171ede085c21880052032046c6e3429d80ca05bc145828d04aa371c8ec843102364062123c26504c2094c7c782631c6a041c12882b50862445c80c80050856371c80880b7048e24fc266829c856b10c40b7806505160a3412a91d91b8e0a6c80c429d8876402a14dc0b7119909ae215879a84b30a2c8ae4255806a092e04981c11101091e5629101174908d610187df147d080e15782b1125d07a60e087ca839f3f341838e8c838728fc15a88cc82af027c05e912d285a055c5ee41798e5e406a07ec1990b1203f40c241638c8e1c62083c179020e094413381c304aa09a47768c8502c5070e0bc8267020e09446348f1904b2058c77141a5888a25aa0d1c25504d23bb20b4c29b02d105e6131826504a6098408382511f1e33b471a8163a7364a8c2c085c50e4e16c208dc403204212ec7509083097212940b19025185240742c89096820f046c128817904ce046c083825102f30194218886a820f041c9b34169a80e2902099c2ff1e35046e083831106ee041e130825504d23bb4128889504d2041c1e58261113e32140b4939b254601942e2813302f2073c08d933914022e34380913314821b544e58b5f0c92289c521864326b105e6083826104d205a409985d9023505a610e82271db602046c8413384a20a7c1eb93008237041c1e581cf02364ce41c986fb06d1041e083826104d23c3a08dc1cf06e2046c41d86530b61049e06e801a8237070c08d859d1c3d046e0e793870236280419d89fa8237073c99c848116be4d645b890d106e24e1c14e8a410bbe026408d8baf1485046e37884e10c76) (ReplayFast.packedGroup 6 0x1b9c30f865e84b709ac5df41fba41e2ca20bfc3d916f1045e08b84e10f6626ea08bc9c109ba271a06cc5870b8a05a436a40c5a0e2134a024d141009103060b793a30ce644da01ac1fb006900f623f803c813f2694598838d169500f65c08035818a00f43f08117001627a404f8117001600f43f089e9018a1bdc01a409f93e64e5469d403582fe34ec08783c5001600f43f0811713d206fc42781c90e020d344f5803508f227b4995855f13de10b44f09149013e082c5e580c121d603648974035806a430c8be417f822e002c01e87e113d203144f2832d13c503160bf800b007a1f8408b89e9018a462c4f6825b13d627dc0df845526aa18f48a1862313c905fe08b800b02fe002c08b89eb13f203144fb803d0fc227a419389e2818b11fc005811713d64e544f98701039200f484689ed018a11542af93251fa1055e8a086d4818b448c9818e1c807b11fc01e4063a7461c9a01ec0c5039200d40fb822d0b3a0c649b8917d04320dc41a291490bce4bac0318156806b07dc1168035135a00f2062c0c508fe002c3b787da84b714dc4f940c5822e002c06289f90016045c1a989e3240227dc1a089e5031e279c1cd8971065627ac8bf817fa13627ca062c47f04b60cac08b800b13c627e41a489e913ee187c1e2838913d60c9c4f991f722661c1c2758137096e422c99280c5018e05fc80643278c3e1384331879284b70cac08b800b0e024e544f989e313f227a40df8bbb0f1e1fe44f5825b211a25c44f684552335096e380800b022e11fc45b85a9109e452c0468aa1271a031c09591e909fa096c1d74117891e045c2ce89a1087508664d081c9007a2f2c1084117891e0da483982190fc2122c0e49209001610fc220830b10de043c19394271c0e1b2436881c7022e46f404d806121d510fe24d8d81043e3b321b4c48f06d2167418c843b88fe0dc60fb822d039226b41b8436988fe122c446849d021e0f148a581c9091e482400580c722ba018404e808d00360da43b788a886d3448c08781fd065250ec95192e90fc6423c2da83c500c22234839877106560da426c812f164a2a0c2fd86fb075e2ab487c9389087610fc215861f090240341ff8dc8893f14f437d86b6893b11fc005849d0ede1fea24ec48b0691126e10b822504463652248c33d088e2aea247c48b055d0d661ac82d88917002c3b785dc801f003c6cd82171b1d12067c5900f1ed63c5480d90f51d3911366d982251e15111e19c833f008d0d6e37986ed15c903168fb859b06b6031221fcabb159e4e1456f443b958e10ec31d8ac0871f10fc1c7840307fe402221fcdbf202a1004803405b89b2016a110c4ef076d0866116843f044208645fa44458c164502220d40f15760ccc553443f845a2fec10d8c6488772abc56393dd131d108e0fb820f083b08b439c43f38dd245021f0cbb3138627242898bb883a31074283414385b64b92062c1d1018a050c1f043ef94a650fc2c543eb8bce50321e9c64703390ece1e181b0835b28c40d642d585aa3c7c79c84011b110e3e6dd83fd1b850dc65e58e1e86b70e3c1f942af855e001216ad3e108060ff46c242b7897e10da157c14508e50a6e1e2858b04c2183c9d542639ab236041378db684ab287450989fb143e190c50d41ad86e2011c19f8af0834713a43db41698b32195a07dd4390491013e0e592ec8017002c0279369105102f60d38319052d013e0b480bd0ee20944027800b108a068c07d825703961c2486d9277164a116c131416981f6068c12880bd24ee2c94384804f0782072c3b8825707a6208436a943b15a64e34158844081f702f493b8b250e12036e21885fa817b068c0058845009e094414f83c70bce02f42d4870101b6095c08980fb0cd617640d683b3236e268414581c116ad044e38085a90cda1c640ce83ae81f7068c128804f00160a7c05e80db04ae1c042d485e7078e211407d906b1342221433d864b225a05040e08573076d03ee0cc81a7014e01540a040db8bce0f1c96e92a901b619e40b482d508760f3a06dc5e725ba4aa41e383eb01f6044c1e740bd83460a6c12b825501b6002c128829f078e013ca1d80bd0562297405180ab236e16c42cc83ef0d0617e415b92268537450c0058251053e1bf4027800b04a20a7c85787752876507c88b9329017a036c26c825506560d6c2f383c706e60abc15b9317084617e421984270daa253c285863906264fac85e829a8847002c128829f215e013c1aa82550bce17ec364825306910ade00582b681b7068c06d906706b6002c05e84e101760aba06dc251009e002c14f85e725ba4aa412a943b07d60f3c83592bf0632299406d43eb8332069c0538055027509568a18254856301a499342558016094414f81a3009e09544cc82572876507c1aa913f00160dc4158892886b7002c1288be917cd09562f3884525ba4aa416a83cf20d6167412a89a118e604e216ac0a700aa2fc2131c3c707a2004400b93712279094e8dc906a835b0f1c14b82930bb2028c8db4169878e108c14940db8016094404940bb8e0e073455840498b92162a005c16900160944839825701760124027933907a60f0406d853282d3027c0248251277203ae4418296817716cc024c049017611fc9ae40bb8092452c2ce9149013e0f1c027825103922684a1d8bcb048201a412640498016013c12880490e02)) (q (ReplayFast.packedGroup 6 0x7ee1758e6082ff07ec13a884302fd08365b8820d280a00e422841fb908607ec13a46b5919a295c2338a5488c3118c23088d68d3f14fc89245fd8d3e1dca052c0a51121111e9be834885db0bb49e9436583620d943084329a0de0ca2176c2ed27a905e60bc85fd1e7e0c147304335888e34f2140c20f083a1a2c0fb822d041e08341ca841d0022004c14040e381c6011c59b833516451ace22288d88d5b22840d884ab014a006a071c0e3065a0cec5b9460da0da010a245c48b08c61832354c06716ad070e9c681c2810f021c836469580c2024a347c0dd14050d8e27e85fa85730d8c15c46479196468446a460da7be4dac459409f8c1a027a321c8cb11560e3446d447d88fa2e0a079ca5f01e518ce0cc81010305187634583ac8ab7145c4be45298c66162a247c48f08f111fe4288a42881b10342c58c5908fd13ee6dc83071add045e2ad81170915126e2f3848085c70b8c17e82e71afd0b8e6d382e31b250da61b48b86892345c45c34229943e28944ba8229142911e667c88cc888b292c1548a0e844f088c1138d8886df179c28343538b1e248c0f6403b87f2142401d8bda863b50742844295a41a07b2041c31d010607340a0810d0486442c5ee923307ba4bbc08d836f05290c76041847b09d6020a165c8cd147e0b0452b42b98b8a1a5a13dc6430c39086615c88d881e713ec52a408381e609ec18e92770106051c4fa408384f649dc0798243010643ac977408384f6086416591690392020c1a9431d86de0b2e13d927701e64bba0b9c1e110f903ce13d824302e60f3c01e80f282e700f4422827b0e0205cc1e2834d22a2192c33d8445110905ce09f821904f6090c01e8173063a11e4238803d00160b2a23cd35d112a0ada18ec03d108a1c0408890e1160a0c740cd86270c12510a165c9f313ca27bc46089eb012e27b213dc5b304f60b2c121803d079e0a7a13dc27b0b650dbe0f0824321d6449c032906c84f704fc121803d02e60b2c839821904f641841b78b8720ce27dc4f489ef12e218ec29489e286df00f410c870b22e6133400589f313ee27ac46084e108e2358213dc13f048600f40b9827b022210342d8427b859641cc10c849b06de27cc4fb89e913ca27bc4608453037609ea0b9c1e100ca322c836817286df086424d89f313ee27bc46084dd1ac10b2e0e582ca84f70cd49494243833244d210eca1d008e137450f4219892241cc21f859d048649dc885821d04324bba121c13f20e610fc2ce89a1028207040cc81df092249dc885870104860f3c10791510c9619ec94c860b033a1a4c1b7883f076d090e27e8491048641cc21f859d134205040e08701043a077c93b88852046272c23c9120848704fc839843f043a1134248800b09fa1c040ef9073110a408c18e867b1396191c8908243174e09ea327c59b072d126e0d68998892341cc8a1843e888f111c2488a9488f30eb41db824308f11136226864f044e1132054c44f015245f221fc43f093635f2344c9cb224115ee2ce857a8d071084024462da7564482313c5c10b8a1c4a2bbc62d0aee189a335c3031f8d198e8be80130ea9195e28a89628cab00f448945a58e8a41a426784d10b4a3802327c2231b1919266da869b1b6d190e5fc8f1705f23d2a0e7c1cf1e0118767858fc906063ffa308c43b05b918363068b89072226da2dfce550b7e0bbc1838f888c1b0e241c389c88c073e9c1778e9c8bfb0c0c9f7417982f23c520bdc00b0bf9046e01e811b13e905d60bd81750361101e36c84068bfb01cc42782a710e910ee070843a8bbb4bbc835829e8baf1b4496d45cd945228d452c45c3942e468450f45bf9dbe3bba2dac2ef060e3d622d5cb4b165608a44d2457f8afe0aaa2c2cd0d04fd0ece1d3828281cb4f3c30580e501c20ecc16c457f8afe0af41538ae8849716fc1254581874a1732176c2ed06063bda2bfcb3905462bb218dc9cb063515ce2b98a21118a0ab44fd45738ae60a9415f8aec8ae7246415388f68ad7127416e45699a7e47022a9c6d90da6185c2f642cd884a1412066c0cd059914de2a985368abb0ab44fe45578aae0a9c15f890c8aaf25bc1528b1a8aa7154c15382bf1215154e58c82a512d914de5e88a7c8a67444c14b4481a37e288a130c2610901106e2ab841a833b1c040ce4525821e48b228ec1c113a50b0e00582c28a17118c5e642898b1e0a22283d1fd22790fbe21e8836858b002c162421d843a0fba1acc61306b111ce239800482bb057460a4115822a1de201ac035108910760fb841c8a071bc465c43d187820f421dec3c7139d064e1de819289ff09bc27f45018caa4d0227ec00b0edd13be18083031d31012601e8845009113ae383923e891f1f3415282bb15f5122e245848f07120e344d444e794860f9c5204117822e0e1c1c889df1739135e1128dd6896f4d343758b9c830305bc8c68180817f02fc2d844a384fe127412744a19b5e0894783449d84fe0d54141448f966e0e444dc448b93b62e5c1c38b60882f1b9c20b4481a73a210223fc60d09a511e60b1862f1001117e1d0824e88833c041128da8887703940d84353a7fa43841a9807287df08b410f8bfa807b117c01e43d9a4c646a4855421d843a08b21b8ca4b144e28cc526818f142d0da608891710dba0fba1a9c85d10ae214c42c864310b50c9e5168a7b143e29e40c78a3884d7) (ReplayFast.packedGroup 6 0x19ea0a1c0530a7504860298121078e0f0429d41218dc21b3c06d410b839e00f41554087838213cc08180870276014c0e0815307862732043c4f30206014c42283d1010e04fc336810b09fa0672085c10307a2014c2798087027e0d1c977408789e6040c1e8810b034e11cc0e08d4300a6048431f9023082a021c1cd83a304820a640a1864504cd0906279810308e6048404383d1073610540d381c100a621148368241048a0f4c47840878242014c4228087231d11ce08181c109e619cc09e8053108a42da1e8c1c100a621141cf808520d90ea61fa91c084cf211427e819d11e108566dc82f11b4106c60cc81a7027905d64a4894109ba25120a3c00b044a4322032c147006e01947ac8da701563ef405b81f31dfe002c4448fc4828f07cc77f81470b1e3f120a3c1f31dfe02ac7de8faf00ca3d6410b802f020e11cc6d34107801602dc3aa40ab80ca3d640f98eff042e002c2188425085e388c7e28fb31f8649342c785b900ba14ac3a3818d0f2a4722032c0651c4601e437a8da680cb1de403280ab1f5e00b47e281f31dfe0894005858f219202dc3be40ab80ca07cc77f82250ebe002c4f58b710d22168413b907880cb1d7c66687851f5e010499580650632041c5b890690d22168483c817525ba1dd413b83d10e4e099c1d485b280cb1e147d780410b3a0fe4995875f001633347d290a5042a051c05585f10eea019413b81b11d16014c95441b1a14a0114076813f225e04442ec81b1039603223c2c3ff0efb10c47de477980f2369a3afcfc51f56002c0f98eff0b1e10c403c84351f7a369c7e185f50042089435090ba8eab0ffc86446ff8e5642d237acfc5016207cc77f82250016008434acb770e9e1c7c3958c9082fb05f4094811f0d291bbe08d829e8ddb1bfc37d92ee8dd3002c01e88e705760a945578565150d1b6e3648709088d18a64a785b083ff381c5b881fe8c3b07cc04892668c1b4ba489b42958b1e0a52300c68b26f115b637681888a57009490d828c896b4784241435fa19a47bc8d94113807a21140894275a37a1b9207cc05304ea03e49b2899281f303e44ca835f096a1dc44c644b592e2014c641435f931625c402988ad0576263493b8997108e263a07cc0532509034630080d101f10d5e1ab86f526590d5e53b86ef14f10cbe2c886e8861b16440f5874d100e18a490a85ff1f690be6295916b07690ac6029805483870ac408f81291756070a17bc17d00ca09dc0298092859b148424a88870ada1b4497e42b989be18ec1f3882a851b00940f642758016333c4b84267a22e17c418642218a861ae20f0c60f05721b520e4c4f9127100362dc800c836718346cb418d8b1e45d4926417b85f2260a034c069109217141af416d851a12020b0c6b10c3a1ae209cc339065e2a9209ac63527b5049e27481110279032e6ee8d8905e2368a061c98712e2263c4c98997031a262a04ec4f30b65026e83691bd0279014e01e82f70136072402982670119026e0e48053262a02360a084bb0271014e046809b00a600f40d9816d02f5023604d808d0136040ca09809b096a4be409a409b818603fc0e4812b02c2032c8f5816f007a078404d809d024e26b4063808f04410586061812b01fe05840b7843104e9058606184b1097e03fc0b08431018604ac07f803d25f209d40f0928304431d7c11041618256047c0e481e324a20d5c166827523d6058436d43578786078c1ab91eb0dbd0b3684f82cc893b3efc82982f11e8d030e06184f30ea9039e24e80e70945095612a8a188edf163443c476b82ce147a061c1c90ed61b9499880c28edb0edc24e83b08ed700f417bcbed08e50ba64c882f683f70ba477b81fb1e291d5601e85b28e73002c56a472f8a2a145c53741f9947627fc15688c8839f07e40e7436da19e0c5c1b64499926a24dc288893c8327064c45640c5802e1264062472189fa23c41e386d48e37382c72183071be90a4e1e782130525064e47088ed11de23ac0c988f28e33378c6d282f11b1912867258e2105e2383a113c22709411c5e1528b068e2337740588e428d9b18ac48141f983f231320e7c8c512220a8c47b4051839e1b32004c71f00120142277c69d09dd14ce62c93a6887b10f4299470d8736468a093c1e3024d1706422803d10c103662e080d887a71c041e944ef8b1a3bca17cca730a2629e217bcae115b614544c942f582662db482e41cf816e02d46b1403189fa00c2099c1cf05ea0bdc0998e5a85ef0be417b8e6a839f073c2778f11060a3962335c66b1a620be417e8f148cd734c43358f068d7b06f435e42f585f60bd417e8ea2887710ec16b46bb9aae35541838d66891725fc4c184dd12f5083683486bb0419027e245809e8dfb02942f690768ddb4cfc0c146eb8dd6008c0138e0a8dd739840128df482cb05945cd8a7e8797311c2274291814a113a11cc2390521006e00d80a507951ba690881ea828f051c10a45578aae284453f82ad11b50fd68c180a701560fd2371cc5922e1183610f82171b11180e306801a85d3180c18082e91d090a462c482908db3156c53646bf857e1afa2aec55d145d1b3671f80b11bb11afe4ce82a513011ade15f82a5162d0bae6bb80b11bf10b2e16582eb128e0af449742eb857e0aec5c24147828e4cac1f794230521037e14983ef05221b64369858901ba037a13ad1eb21d5))) (q (q (ReplayFast.packedGroup 6 0xe6090810f069a45441a28053075e0eb437c8543038202540d0803900e21b4c16f8a0303ce509a038c1210df2192c42289cb083a0a3c35880710bd202b4608409582421be4308809527310b7e09083e90d1d0b3602992ee857b0aec15e88f5007a2b8a161c12108350ae636882de8567364c0ad8d8a8473005c11c40298a2e00a2158c121129d0abe21380488503014c0e7802f0ae509a60178348838709c483a40d78aaa10f429d40a98bca4704054404d9d4207cc72d804d08623a740e182691d3616e403c80d71ae109a6215804c838739c402684311d3a3a840f98e5b0b1e002c10b85f5048e35c401081ed0e96202c21590ab1d3501366f7804d048e35c2026c1f31cb63a845bb874f0e563a840e18e9d03e6396c13790b5000e0094059871f009a07cc1128e5a838707cc72d822503863a840f98e5b02ae109474d422d897204fa0fbc4af013906a612e92568337014c5d240098b220c1c004413b884a1142002c44f000904860f9822d03ee06a436b86e10d9e066c36e83c70782091c3778269238604ec09084c3097e2c3c1414269878209a41e28e8284d306a40cd82470119097e2ce862c84b737940588e4c84af014c4624249816202dc72042358bf217dc2254075816201d2102c4dd08ed080e13885b900ba41d48d4857883b302c41ec41d396122934152893c83a30f7c2a741c3885e3a7a00fc4611cc2007c6c441938b3a0fba0c5c00b1a3627aa0bec0130561000e00181f08013009c1f68ae700121d3a0bac74f004e0c1c39b41578b1e081204ac6d70129046e08d85dc824b0f2403040f1873a229a077c4e50599036601e884503ee08b437d8156818706fc02986bc8157198c890403b8b3600ea04ac61306c9024e2cd831c80ff14b4048858080e318bc88f406180a6123a027cb45167e115c22e865480870c9c26e8a2b14da063c51b402f8e1212b421880610a1a1d6c1cc8251008649dc0178047009e0cac3848771007a17cc12f8453015605140f985b104fe1664410822b220a08a4038908d012602545b08b23169a1b9c15c807f239a2d4a055c25f0bee253203fc04b00fe20b43c4840a812b142c42384e111ba0f7c5938b1f133e224c1dd40939162243c48a9391122d01c62d5825a80c3002c93b802f008e1dc4549803d11be278c54b8847153a15941844043a4ee00bc0238771007a506400589e311be2a4c54b884703a62a72017c0610bee1d6c021839d0ee200bc02783c1283249dca1d8093283e12c40384093838615ea038d27700c217dc3ad8043073a1dc40179189007a013c1e0941902fa047c097812b20e643f438481cb05021f5412b845b283249dc1e086d504d2134c353943115aa1c642508d9925ed018602194190e120d8a017c75b008649dc38483c1005e1a9c314402f809e1d6c0219419073a49dc384877103960f041b185f7005e08d435480bd02220364124402f808643f4a0c804f0eb641cc384839d0ee20f040e583630bee2d0c00580f9012a1a6493b83c9007a17cc2bd85bf005e10cc9448071227242340e980612246049402d82b2805f030c04e80ab01de0bbc017887f157202c401b8d6c80e3010ca0c90fd007a024a017c3df03b2030c055809d01e20bbc43f8edd1ea201c4017818a8187002c670858d0b76174440488110eba1d9c0ba80c305e60bc4729417596fa0b0c10b887e81873b2c2da8e6c812b1d6c0219419073a43f41b992770e121dc401e8453001603e447188f311c2190441c88ef11da1bc48d387831659010e0f9825f24ee1c243ad81cb086216c441080c300860f6c683842f0305010e93b83c10e12097c2fb844b0b6220840618145228650ec56982af086242343ad877106b2002c6b68ab924ee013c0e5803d0346010c09282b3287a02541cc869708e65104112820302e9025600587390dd24c92021c1cb034649dc3ad8771007a211409d842f094a13c4212804303a244141cc932505d2003a021c03d0022004c021836f012a06848b682f9264a064c007804b07c1030e3ad877124ee097c2d8882106b216648a1943b055e051421883c10e1217dc2258453009e072c01e8845025e047c2179321081a12c407f8103211a10941b783e3002245b465083b504ae0fec06143e3820646f40e886a904fe095c061c05b07c6030c24e8d990e5d12b62fd85e324ee16c2239c5cd14310fde26984d10b460fda230c021004e35d222fc28308be09fa1e1c4610d6909e688b85a7238102761e1809d084a3acc2178ec71d9210c46fe84731242081204ec279013a0f0c13c8247110639e46bd8ebd1d8a100c0298473095a1c743a485531bfa10d4a2286b48aa749347644473848e35ec13c821b110639e2102c05d249a08142dc826f0a5614540c64279848e35ec13c8dfd016200740058ec903e639ac1128694828f00b4200814684f3091c6bd84311d7a02dc01e84351d8e09e42528ec50176100c265427988624ba485e8ec7048e35ec75e80b708563acc2398e6b00163b2401e8ec10a0a13e44b288ed0d4209e47514473848e35ec112800b124200840f6874b10163b242f9842b21563aca20dc5d90e4e020a1e9c25905610f462478053285e079c1b782ca878707cc735439b88e20012192c7a308b2118c5a64213834e0c9410942ab8836275a14cc5170cad099e2a98450848b157446342418e02) (ReplayFast.packedGroup 6 0x182c35383550386162c21085c90bda086a0e1c6830b1500c60e1835500621aac353860b03c6450415882af0bf500c604381c307424c4430582db073a1aac3538031063e1c82018c3a1073a0d54018421b8c82120a0e1c0870c160b7498883a704ee0b640f1842b080e04e48a080730a75054631a8150831b182c0f185ed25a5062601e8845228101ce14280732225021e043861d00a643f427e92ef0dda17ec1c185410c3a014c3768601010e43f414f8103108a1a9c34281890b3a063208fc11f0a39063698e8add034e147414e406d80da200a09cc6ab0d4e0a3a089c335031a00e409c89e9065a2792043c1030016044c30e805321fa4bbc11083a306e621140a780872746150488f4087a5de1bb41b18453053e0cd4043850f22720bcc8a1941e829b23bc15d89f2810f021c87382bb11dd044e30e80530dda13f487e92ef04420e8c1b98845029e2adc4728aab02260b1c847832706ca14bc55a8363029a114c3c087f90386082e9d189ca838706f419a8abb2526237455984d90b4a1f72089d0fd0c3a27a402992ef20e6300427e829f0442044c0e1811b04a6069c32580be838743f430e822100a64bbc27e8c010dda41cc4f4829f02262114105914327460c6a089c13906d6044c1a4418d952a278c19a833300722a4a083c31d0b1503be82c8d5d1ba6361c6e78d731ba21a6c183818d252903562cd87ef0a110346010821b03d901b606a806d01a210c40e140d581a210c406a87c90f56034421a87430a9a10ac36092910d4903560368ba10986034421880d4813303bc364809881a301b41f784c301a2109421480d50e86059c08343ef81a20fbc03684c318861a942178d0b02ce002c2a48547048e2ff405880010f8a1ca21f7c06d09860fec1f7824717e50fee036854d07f610bc257840b1a5e2e843e487ab082635221fdc06d097a102c3a140758016007403a40998d8e02621f7c00b07f50e0e2fc82df04070ac42d8410784061f94083420380da1f1c5d081c3895e1882083c5490a8e146a068c06d01a2130c60440d180da12bc60f8ba10f921eac0688c17081e30aa068c4250d8901b603680d10386041c2178c26820f01b40e18c2b01a2041c2b78425182d070e21880d181a201b421a86c481a301b436287430d82041c215856f0d4901b610181070d820fbc310840d0e8601b425880d480db01b439d869b0a8e1dac3f4880d24961cfc068830520e609cc1c140d188161a9434d85470ed61fa4406924b0e7e01ac2e387eb103a059c011858d106603442be87411062070c1289269070501b6137841101aa059c938830700d910461f784b10c41103610181070d820fbc254862087df0fbc352851908521d0a1f7c54d08261eb43cb848c840710340838203084a10bc20880ed03e60fba208c203084a10442588c4287df31bc6858c4309c60fbc93844118406103408384251a0a12343e487e709c610bc6854203820e1034217854d08261eb43f484e30f2e12342c68d2f082232042588c510046080c67590730a9a104c3ca88090f621d8c2dc825104e64ccc2e98cb7055a1da2208c54d08261ec43a8927109623142205c05d0a9a15243ec840a881b1094687805d020e15342a484110f5a1e5c3f4848d1a6612c462a840b085e3522205c5490a8e2ed21fdc05d0f76424c5ff43ef8ea21fb21f5ccc1148e0a9458141079aa2186c1f5861b001610c4617840f00ba1ec43968bff020d0fae2128d1287d3002c9204107848e3012016c02d020d0f8e372844e810b07040298845010a228a1efd22904fd0f6e215850485df0bbc32641579ad235cc6bc8d5502ae35da0c6c18d0ee616e404e816720790dae1b583db013a0bbc03243db85e2306a006cedb1bfe3b6476e8ed11daa163400643c7816220d211ac0f9036e06d44724121824208d2089c1210225078609081e0878b048421d43c382421a3a1e0c1210d590eee090864e82e704840b943b58242189a125c12104950c6e090831a80c70484031439782420e5a1cac121072907a609081e882c704840b1438b824212aa1b2c12116850d2e09085d8864f048450141518242054218ec1210c09071e09081c6861304844e642f98242183a179c1210d0d0ba6090872685bf048438942cd82421b7a147c1210da902668dd84951c91025e147870121164d748408099012e1c049ae92e905d2280416f82cc85d30ba404c90810e0217ec84582a5148e29049d8850914860f9c26d84f320510ba69ae806085bf0d1415a4097a60602042af834d012e289c1528af2812f0b7c57d8aff1606025c57e42df85be0a945208a47012e28fa16fc2cf14850266840803d0e0217ec2ed908b26ba24bc47e89371262026416f93030102157c1a68933268a247a16fc03d26ba1c0446592e9056a232c1a282cd884607cc0d942b583e6089a147c03d0e02422c840824184820ad423e424188fa118c9f240ad85fa0272043c9e921ce27ca038c6b5078623542328a7680730d348a8834500a601c401c92990ce219bc04a813e8073021c01c8201059a04840299151069a01c433a8095068a192c42280ad100a510c8a08bf1015617642e29078815b048427e860e812b04840f382dd14060fac2aa4087807208041a2864b04820b32038c0390402192c029884509fa06741664039a4ee043c1a28039010e0e2c1db84fd0695)) (q (ReplayFast.packedGroup 6 0x16a42f3803d108a0a4c0b99023066e08ec1e9805a81f7068431940f98b1e09bc295404180823c22068c02302ce0882020c00701a626647868e0518323c140118220800f0104003842f1d2103262008bea80f7096c1654041808237b474a80071d22002c74b84251d1e01742dc82471ade2ffc391872d0f2a2044924883103ee3a4a020c00708623a42003c0071bda01042158e8e8083010447f80588083010404e84b900b3091c09f404180b23a542ff8e970b72163434d80410b5e17cc2e785b1101a1964943407780a62112020c0071bda164c2ce804103ae39ba02cc007086a37b2003c007048e35ba003c00703e63962003c0070b1e3a5a003c225001602cc00e83e9005a15d43a7874b0e561f0c3b2880b1d2e17d400390b524ca174c2ea82c5080601642db81b7071a43541dc844308d9010621a842b1d2a056c74740398b1e034201bc03724ee16cc017803780a613f4150829f25de010401b86ed007250ec03b810707061674345941e80ef00dc376808702c214f401b4039806e1bb4977829f054213f404385a92746082c0b182df06ee39ec07e403789fa0a7c1e992ef006e0a8401c805b8e0216a416182930572171407d40378016044c03d82790082114c977800b00b627dc4fc803703f603e201bc00b13f200dc16889ee806f043c00584e912361d148b9803713e1016e03d810f04f2002c02d80770576032447584e912361d148b988ed006f121401b814b238603e2064c00b04b218ec005814f031603e411a84df27d101ee005827906b6010422980c9057a046c084805b00ee0aec475807b029a053c0c580f9046a137c332407b837e01ea084c11b04f20af400580c913ee27e44f78109023e03e4168c14f04b305344178c00823f010422992ef001600a49ba814d0f1a11d43e9818b263627b208dc00b019209e4020845325de096407c811b03f627e208dc04125de002c08d811e857b002c4f282bb11c1096608181c10692049a08dc4e90082114c14f84fd001601dc01480f902060704253883d04b2046c86281a11a4109e60058abb04f2062c00588e5029e2adc0de89e90082114c0258503108e0f945528baf1566044c949427980160104977827908f62ada13cc00b11ca27a413c804b031509e60208453001603e411a8abb0316140c1f28113263e4a4c31c882483f700a408fc47b029901de00582bd1579016e0058be705762aea020c29f25de01041b1870700ee016c2d84077801609e403b405ba5de4d7414f4041a5de0a7c9ae804105b60cac977800b06c61c1c02d811f1576239455b81bd252613a4559411f80160aec0a688f3037e4a4c27488ea80b7002c02082db065613a416e404189fa0a7c16d80bd06564bbc150800b06c61bb4383805b008227a44fc89f3005203e41f89437023d010602d82db20e606cc97781fd09fa0a7c05e82d109aa010487485a506c61bb4150800b180207ec08f84b3076e0bb20fdc3f1076e07ea168d07300b60b4497783630e0e1ce2168c4d71e71016e97783630e0e07f427e829f05b602f4839832b001600dc09584d505ba300402d84c105a1016e0fe83630e0e002c02d93ba85bb27a446089f713e627bc0dd929285b7091c83992ef06c61c1c376829f26ba002c041822709b227a44fb89f913e6158c3fe87910f263002168c05b168d0b1e25d8bf0849719a4125810685630ac405684fa8563360496b8d6881d303a46b482171ad5001e059858f051a43243a780070dfd0abe2888a44853b413434e904e832b06548bb429b80a62114299859b0dc507be1f581ef11a908262ca820880070c0c2c885ff0ace13e440b881f0f8e1d4400184928533002c1e3428f80a601c2122d2ff0732091429b8557031e07e212dd277005e16ca107c36f233d02ae10780ab0535013e380825b007a2114218842b228212bc0498b050b52013a12dc31d0c1217942cf424d849a357c1fe8d5a849b100c2008e3681f703ec126403f807a21148a085e5224600fc656419f87960f8a0cbc0312561013e0cf8197034e013c1c542538e9a15f438a418d8b1a06347988815207506362dc90ab21c6203c0c693051c21048e6bb8d631ba2379c6ef8d9b0246372a05bc2531bca096c05b84312099094e21a842f0492376c05a8d64838f009c0e342218cba1c8c90c41e383c622e210dce131bf6394482c81c71c8d078e14c89650a2625aa0e3c3ed0e9e441c3a387c7060e1dcc84c85152139070e72782eb031a20540588e44831b02c4708416985f215aa071cb691252118c07140ad85f602b2027c471178500ee192804e802b00542cd8bed028a1c0420a902317ca0d9c0e384710075054622282bb0e2d03a6112821f1ca50386977853b046e09f2024c01705a2093a018c05302a2182c01886ab0d4e078c8a0813905b2194c0f19141139616c2018c03105a2054430581e3228204e407480e100260d5435586a70c6a12e4158810702d2063402441518d561a9c0a8418d88320fda018c1c30c16078c0c685ed043600c20c6c0310c160b6c1aa81e30319070e018860b05b60d540f19141031b04e421284068063182c16d86ab0d4e078c01891411396080a018c6af0062182c21b81c3267e08840c684af2109088630582db07420e741aa8139063e13b447841c38d561a9c158860b00621abc0f1858b0386108421b41c383c6) (ReplayFast.packedGroup 6 0x166c5b8802f20da04a407f844706c20f02067c14501822b4c31b81f3014606dc01781f3006e0a0c051803d0856351407982410546049415d93a503dd028e0f980a2815302a401b40a3806e028c054c4310505028e0519117017a051405440a3806e036c1428251007a211426680a30226033c11c906b03e6029c0ab8d9901e6412c79c8dd71ef240a4824858d00423dd486e40a38146033e05e9142814704dc01b90c3232a02f43bb80db0bce030401e906b014e028c0f98a23019e04bc0bf818112d203cc120803b02e20aec30f81a5129506060268f1502f206cc0778ae68147024405140db818202f411740c183e600dc0608ad30df60a0c0c480da824700f4422866d0339028e05380a303420602021c0fb00860872032c36b00ca0bf409141eb80a6143c26c84f50c824b048a680fb0e0e137c020850f229a1c1c0a792c100a607ac28a88ab12ee0b044c041eb80a6236c52682c114fd01060208a4514e20b04469404180822e420f1c671062645842cc85970271075e0c482d306a106361d6818d076d07460a5901a838f071c8258f39060640520e3d4011e7240546eb9047209640fc01085fc82ab13748e8913b0409003e0aa800e8387223c1e241b782f20a02042c103010906be2c4853a835306b400e41a3864220ea0c6d139117d062e37b84b680df0dfc037417b89d20a6a0b0c58f035105760eb81d082b300841f440c58bee4ed200cc01901890106272804082af136413a4149859e1b3209dc0530075048e17382ff1cad019604e806505ca0daa08dd1170a7504460f183e108ca0aaa07dc0fb14f24d94091814901f703ec00589f681f703ec09d8a811306056451e811114fa046c5ef80468223044407d898302b228f409d8a8104a221a443285f30e12055c547411182762a040ac8a3d01f6260c1c28a4b0222048a0acc15902ba048c01e86b282bb0564507805311b20ab40178a7c82b304ec54080fb13061d845258123071a044209dc15d13ee056409d8a7c82bb0574a0c8a4a82bb046ca14815981f6260c0178a4b02b228f41bc811082b300dc34583a1093d055e01e88d908a611748458a628277014c10c40fb806e03ec09d814d874a1a7a07dc0910a1a292c01e88d9010e219c0a8853f022203ec8c9837a8293041453c411182220f2401e88d902a2041453c86f714b2118c8ee91a10fea0cac3d08149012a13a453583a914c60f9c2024149820a29e4088803d11b2296423191a107920544006814c82230f2401e88d902a2041453c84d914b22e1c231814908e20444873814d86560252088c1110226133401a884b02f5052653c81fd022602549c98035065605ec873413b80a62e62091ca7d14960b0408dc05311b103e61118d8281ef0ebc04383ac81df16442c7905081d317dc1c140bb8ad6161c25140b780a62f62059c037046e0182057c27f006d02b60d78ed2808b21140228482814b182c0c4409982e619ea049c5d7272501f63738a850d4501be0a4919680bb002c0f54045814a04ea018c03121f100b606192071371007600e82471b650076022806f010609446d9807d005a3fac2188425110616cc716842f1fc23d8c00e8ffb1ffa16e402e8fff20461a6c88f821f14b500b60f98db300fa2fb47ea8f0b089a00b42c78ffc80fb026471684311fd600f404980bb00fa03ca04ccffd1b6602640568fe0813310947f5803d00de36cc05988cd00fb07cc226406f9b6601bc7f583ff1faa2fb40a2803f090d017602e84c3000e059c03e87230f2a49242578ff280df3ff42128fe11b6601bc04c8e2d015b12240f98f0a813336cc2188feb07fe024c24b8fd5174a0514891804f002901be041806f011e38b2037c0af010609446d9806f003a031c21784251ffa3fec7f092630b721c8c39687951022492441889611fe501d610a8d808083148404c40358382040c0d1400f822213a48ce400d806e07cc01a85f70bf205840068693274619e41cd84bb085e10c4141802f07622f3c894400d83e6450c0a285b10bee17e40b0847b073612ec212842f0862114c01b828304fe0d741b9825120b2164c01e85f3097212940ac91050d32021c1d980f7001e02b400681d7016e05ec02080751b0e0acc0a64075840e1d643ab872b1016175410d8f331cd2059c02e807480830c2c1988269008102de82c8f4f1cce363c0c68f4c815b1364056864701d202dc0e1812281d3416407480b10e0a0a541a985b91c7103a635d811b02ae03bc0b380f8801f003c074815d042e08941838d9c82bb00340eb821f1b0e0acc6c840f786e6094401e85f309b2073c0c5828506de10fc07480cf04d20c2c07b87310e661cd43a9880b0e9a17540ae8f2704123b6a0aec2170f723e0a0acc15902ba083a0c5c1cf0b860a5c1958bf082c30d2c101415b850600da0a6c11b1b21047e013826d060248c208dcde11af237a40e38de48143412479c84ef2095024e21584311a6e046c050907701260514422811e8297406434d9016823f0454052411b9a6e1122089c5e707a5042606e8480820f0a5c123824281fb028c8de81b0812b179c1e9805b0486450c835405b8bce00f442287010b524d7421880bd06ce016c32589cb033a17141e790af042607cc04a827f010502f693b8037007a21142f3866d033a018c9ae8431017a0ec487b40bd8bce02f4123924280b7)))) (q (q (q (ReplayFast.packedGroup 6 0x130c26c8039008710548118883012a1c0434440398206130c0948347068a12c425f80ff0072010c06682cd1116033c890807305d1010e0d08589072900e689c80628057015c00a4021a096411c8248e3d10e23e5200ac0210976091c041824303e6014c42284bf098603fc04491bd002a180a010c247006207cc25884bb0086196405d8bed00321944068802b004200e41a68b6c8043002c79b8dd51eee409c0778021257602b201cc00b007228742648f1f061a40b201cc00b01964aec01c8f3f1efe40b40778021015b16540ea81468073032c01c8ef71e3e0b54056403981de0bc40ac8f571f5a1d1c38780c88057002c79c8f792052412c6eb9049207e03bc01580390b2a00842ff87470e9a1c0c0ae8807050a0a1c2dc85cb0c4a3e5481988e91139034602184b101761552063c1030a8902ee33b80c7006e00c40f9832b09760dcc2f9803d0b524ba402d85fb2116170474392d503124ea408c84bf01ba022405d810307b60d1c23c809703de468487384db0db1010e56984bb018e12c40a284cf048e014c021884506560dcc0c485fb0ff61b6c38380dd033e0dbc0f78b8700c240a48d084e680872114063803103e64b1429a803701a20e641d383a50ae22014021855718a615cc0fc889d0e7a122a021c03701be08e411583290452010c44e40d1806e0d2422381090a75031e2cc866d03fa16b202bc05703e6091c06381b2819b0b341a293c4818f450c06684bb0b3a0d140639120819b091c15a405783e6033406882270366015c2ce80c681a30994066c1f301a2091c112800b044e06cc6ba80312242377418583150f7203346d140d19cc2091c11381b3003e00c48908f3f06160c540ed8ef6818f16bc02d85b0816702cc2bf40a5814a0b7a024c4b9007a012407481f3108a181c13f85c528860482018c673006216ca060c6f10cbe44ec2b040318ce60304018809e818300bc33980c10691023e4bb82a51165013e25c80d11b5e044c02780c7006e036421b8db70bea44441288d590986001c6da816700021c943de8845003a15641fe846d1b5610e42cd81450cde1f04125803f12a5013e0688daf006e10ac25c84350122023c00e8db5108a12bc1fe8dab0b36051407a804f0f8218d408841138986001c0688daf006e0944089842b086a36b40f98db71b6a12bc6c085f51b62163c08f90ab09f236a440482770f2a017c6cf41138986001c0688daf006e356406c9111018e36d40b388b5277e078c00e85390995034621784251b6a36b42188d590986001c2578db10016034206ccdaf1b6e17d400591111ab210a415b8dad000e008c1ec858d097a36e2068c0d301a1018e0ef859d0d0a16c4441806327520362078d0b903e1024e049803d108a1bec2fd85e10bc614a404986fb261e17ea049c00d0862012606d85f70df6080c3688049027207cc0ad404981b61bec101868b0da2450c1cd943b0bee03c40f980490c32507c1d9844707861b92024c0f103e610bc35c80db0df6080c34586d1228650ec01e88450bee024c043826902260ecc13f844700921492089c42f0bee00bc0c640f181b61bec10186d10c82450c0a2839b287617dc01e88450106229404a81f308be10fc00b8169064606b41b4801c81b717dc01e88450df64e8c16f842f0d61024e2c1858702c62b4a03fc63d04d501c645588d50a2e236a037c5bd22160e5a014d0511c863cfc3d390388033006453b802901f6024c03f806f14fe006453b8071005203ec0e580db0656288430f866714760f541cc803681b7006453b806f14fe01c401480fb0cc2288203fc01914ee00a407d807f0127138452b407f80e201bc53f8a49003229dc28b802901f64dfc5104071806e260401480fb00de29fc00c8a77029a2924510861f067620bc93e8a69012629c2014c06f14fe006453b80370052292403889810a7e01fc04881c5074a1c34831905f14e228841a18a3b0386144451783811f5101c60148a49006e01bc53f801914ee036c510873d01e228ea014c053003201c401b801914ee01bc53f80291302024451083890226439c288837d14e1044e01b80910a7e0cac2798a8a80530f2401b825100de29fc00c8a7700a6218c42f80290a76044c5478a3a82270cac01b85c101fb13cc0898b59014e03f2089c5eb082a17bc2a540f18732080206dc019051d01be01b801914ee03c4524806f0c6a1be408983730756260441c8a710a26036a089c53d00de18d435c40f180de00dc1d3813480df021c029801900e203ec53b8a5709c2288446b835723ba1fc43bd89810082292401b853d26be2294078867d068228ec0378a2e80830e1c67240198c8200649b28a488033014c46b801914ae29fc28783c9029e260428a804109ea07ac07d93f11441006600c805326ca14ea00cc531136211bc52b8a61022629a4272846f0a620c3c8fa86c90d964cac00c85068227131c1fa83e709ea13c407d84df205d036e51080530c8229dc06d807121cd036e195833b065a03ec517864b19b1033e3228616813f09a404f80c1821e02fa04fc26903e650ec01b8bc704fa041418b80c10146027c12785f90bee0db40f040b3807a073a04fc0a303e600dc5e3827d050650ec91581fd019e040c06d803d02560304422802f025e41b426a914315a618dc01e80b3071e10d42588117013e071a06dc03d108a) (ReplayFast.packedGroup 6 0x1a32072c0770201038603b91bc81bf01dc83640d980a623ea06ac05311a1034e02988c281a3014c46340cf80a622aa066c0531195032e029892c8193014c49540bb80a6232205cc053120902c602988ae815f014c47c40ad80a623da054c0531219029602988fc8143014c483409d80a6240204dc0531261020e029895c80f7014c4b3406f80a6240a031c0531215017e02988da80ab014c48f405180a622f2026c0531175011602989268087014c484403f80a624ea01ec053127900e602988d28067014c49a402b84ba03c41444029807229d42ad8a6e804307cc054802103e6360a010c02103ca056a010cdc7001636fc2fa858f03ca36fc21a842b1b8a36f4855880f10221fac3a880291b9200c46d4822300424ab402640298f72013425d84b11b8637042ac84f908d100866c180f90976370c25f8dc50042130c2588dc91b82196c34d85ff00160cba010c2fd0986372200fc03d005e07ba00dc339067603ea00ac10f048e4b7a009c47b0013015c009802b001207cc0bc815b0c1a10d400d4013848e00ac018822c801300dc12885f303e600a400a8009048e004c00f8f3d1e76362479f887b101e1cac14c803e803f00540098247001200dc12880ef00ae0a343a7872b003e00fc0b380010e220c1c0c3401f802a015c0098021005207cc9638015048e00a401e80511189005601b8277005207cc12885f300ae00841238043289e005479e8f3b012210ac795801f10f600cc79f401f9dd2011440440158052010ca2781f3006e091c010801f00ae4ba413b8251012210ac00a8ebb209a0bbc7dd805501de02940cb4055802a3e6481b803704a207b43a380458f2a017c0498038802b00dc12885f30b1e256400a404380ae00dc13b802903e6094425c842b094a00fc02182331e79010e01b82510be603bc9b687470e961f1c4058015206e4144826811d208500fe0f98037048e008400f8057005209442f98eb91cc23aec1a9809c805310d401f8029006e09442f98009002600940778057004207b475d874b101642ac2148eac807f00a40f980211cc100a61238435006e094400481f3002600a46ed8f3d20a21ee43a784290e5640dc1248798805307cc0098009007a17cc02b8429005200fc27f83070b72373405888c4807f16340f99057001200dc12885f31b120764795401b944a010c0e84015a15605847c8401383e600dc01e8845015e0a0c12380130c16065c1da9442802700c411384b9012a07f412f8015027d00260f98e0b008a38f40158df50026390c02b801b0cb2091c0a28d5f049a002200dce41005637d40098e4300ae07cc70583ed0e361d3440381751c7615dc34d84a91c7d004e00d80451c7a091c0ee8061095e09340a2859b00260354318858b08321bf200dc02b1bea382c0188e2905f600fc00d4045897201140f98e0a808b390c02b81e5094a38ec25d8df50dd61c6c92983ec807f034c2578e3a806700c409f401b80ae002c05c4013802604541fc4005800a005e01d84f500a621149da8bed01fe01141488062800b014c0028347007613d400b8483007e4544212820d0235005e00281f3068e00fc8a880530a7615a40238bd900624c62002c03f007613d402980050906109400b84bb0986014c42284b1188e2cbc0378266802f014c279813d027e00cc02a4005807613d42798017276a006c0938195027e06c41dd8004802f014c42280170026026a031c047005500fe031803f01ba00ec27a805309e6130c2588415165e006c022806f8b3601ba00dc053108a00ac1238ba50282043400d4063807e03741a282d703e60d1c02981af019a038202cc6b106b21ae201fc03b007e13cc6a18059219a131202ccd4301c900fe279805303420c24372403b80b207cc1a280530cf2091c33b8031085e48fc21a84bf00c634dc9da803f0bce157c03d808300764ebc030408380ae4c6412a407b806e039c13f823d24a901960e081e90775018e02c82e900c610bc974406380b219e412384bf0dca0d1c029888301ad016627984bf00b10186029807b005e01ec01b806100c60194039c0bd15a6027c2d882730325019603d806100c601940418073017a450c044c03720d606845664083801a2262039c06300f6018401b80bd013e161413b9143215d0196030807b00b60f4403185e7006e21141a491bf228608e413a906a80c707cc030807b012a00dc03190af046e41ac0d584b9034e0b1c0f3812d03460b5c03240638aa2018404a807a80bb0b241968375069e2eea023c4530f3900e627b8f9d0ab6144c4c2402b8042015c25d8039097e00ac0a584bf0056130c0214039897e00ac2618043203500ae25f84c300561ae40f9866b144900ae0f984970056130c258803901422e1c0a28efa807340545c3943b02f500ae24b81f30056130c09584b1097e04d402381c72036406480b869b0071011e0508039008704c414e403994f6296c26d8b2f14d900ae25884bf005607cc261816f006e09f44d8888325d2450c18c80a305d204a489081d725a900ae2618043098607cc3358063008d008602b802b0072130c03984bb003a412c25f84b1208e40fc2ff806300424124950881f0ea207d482590490b1a3ce417e805c804300e4825903f0bfe007471e800b00423ce417e881880434f9c01040738962220c05d914280c719648a14039a286)) (q (ReplayFast.packedGroup 6 0x15400d850103fe04dc01a401b801e005c0088037002a143407a800f002e0a8c0088037002a143400282a5007e18ec043811d073e032419e86810c3e0dcc0a78045012201f428791850231005e01b8015073e021c008850d001e001488481250316005c15d8151037a047457b833d0c3e063c579803b022a02440aa837d1601005e0088037002a1434007839f221204940438005014a02a406c8063105e063c08a803b015d00560088093001e005415282bb0022005c017899a802f003c00a82a5057600440028017005e2c1a00bc011005e003c19e8015054a0aec008811d0c3e1b9c00b8661024a26f400d8afd00c20454025845907ce10240284017801e004400a82bb023a0cf4022802902290056008800f000a00dc00a803300c60cf401c80a90dce005c1cc80a5275a1e34413803d00fe02ba01ec00500c60cf4054861f014a1b9c9d6878d104e1e2c409815f017200f402881150e16006c26c8661014100f6002806301521b9c13480511236045200bc0a9002e0ec201cc093002100ce0078037054600cc01c8399074200f201cc011005e024c1d84033801e0a8c0088005006600bc01f4033802a00e4373861f001e0cf415183bf002200bc07a863b00a220b441187d70f4a01143308125137a1c1c04d80610bbe064403684530cfe457c291803280a34744022c4df00c100e60078015002200bc19e802980ba006e3e8894c802b004400780b1054600bc0474011801e00dc0a183a5074e0e640898011002a02c41538050802b001407f861f0286005c15380cb031e01141a080cb07ba07fc03d80150105005e30f80d9031e02bc1a083dd03fe0284037801589ba199a008c00501fe187c19e82bf054a1afc57c818f15ea06d415282bf000a03fc3738143068200ec1ee8b130d6e145c0aa400f806e0044007814300320e9400b400f8022001407d8373006e00bc00f8087073e053c02c8057024a187c3408015019a006c0df882f082e49f4023850f001e00e200ac02f0022007c0438059006e0e7c02b8681000a03ec30f814f024a0dcc0de8015003620bc20b82a924fa011c287800f14110056017800501f6021c02c8037073e053c09281bd269a0dc400a803b06560244023837d055e055200fc97312ee0aa40674011802200bc00f801106e600a407c8125000a03ec030805f0c3e024c02c405f800a03ec270806500be011a032c4e90e1606a202fc00501f6138431d805f003608c202fc00501f61bc40668a0108c610b40048471148100a60828010803f00a400f80590022041400280fb065601760928049a2fe018200fc00500520044134832b01f600dc1d080572232007c07c803b008e13743f980490252143c293937f148901665268a110552017a02bca3313fe0aa405d40498fb6114c949404788fe035201dc4e90a0100a60178011800a00dc0a183a70732049c0898341000a03ec30f81170032050c1ee81ff02222f7c0748666800b004400292770285005e4b982ad019d00160238345048e00440239349002e1b9400280c501d500160088005039a070493b8047016e012401d8017006219dc0f991c100ba015c963931900b20d7c014405d8022066a024c01117d9011e93b804709e6012420a8106808f004402386350235011e01b80490472011c25c805d014e03840d8405d8092004406b40478022012402381990c29011e34c8049069a017400880b7222e00dc2aa804700ee04b41d882d905c1017627980650092105402e829680cb012400884b901ae01760cc81a701ca04f2024c8830023026404b8431006e0124279809701b6004402e805f24ee10c412385f70b5200dc034832b05d2048c1a280e7017643dc12b80d100720ec4063877f094e035202ed277012e10c412385f701b600442d4803700ba0474032806906560ba4091834501ce43dc5198281144e29141d880c70efe129c5214069a4ee025c218824701b61c0401b813f0256040c0f9808a80cb003404b4011812e0044006805a8023004404b82470bee1c0403289cb2242019e0f9843e80cb091c2fb85a90e021b4407881f3015610fa008c097086200dc62e809701b617dc0918037086202f417490f724ee0ec405985a901ce19b4018867900c2091c38093e719420784034801100ce08446cc80c700ca50f204bc7010012430c8458061026a49dc04b82a30576027422a9081014104d6380908b00124204079405d8e020aa402e80090262018202ec05d013313cc02d405d855227ec15484f3012628442188139037616a438080370bee04d40f9827f045605cc04c812b0c9608fc4fe805d13fd04d62fb845303760aa42d483c906560ba41dc80e70f1e28243fc91e5026904e61e4810b070e0e244b98087142104d623d83ea8263114c22c90c321162812029c4291a8901360dd804c808f014c02340fd80a6107a047c053011d01c6029807080ef01dc07e412f80a625a2096c053096900b6029802c825701dc235412980ee0fca093c053048902ae03b80aa81c7014c071412580a607ba06bc05301ad04860298240823b014c0e9411b80a6059208cc0530931045e02981f8822b014c0a4411380a6155a088c05318a503ce02980f2821b014c321410980a615ca080c07704c103fe029853681f3014c18840f580a618aa078c0770d2503be029920681d3014c92240e780ee) (ReplayFast.packedGroup 5 0x35640058013002a03741aa88052312161c010911d00d6488c0b681008043006c0038d590016114c15b400b83ca007c6dc86491b6e0ac4009400783ca007c00d8db90c9236dc001800105ee10ac00382b11b5a009c005921c8007007c6da8db71b3e07cc6c091e30b1e000c6ac8021000e10ac6d6801b1b7212c432481c91b61008600d81f31b02009c0768db70b1e367c00f8db905621924015400383e636040128db70b1e367c00f801b1b72192405a91aa800307cc00d8db91b6e00046d6801f1b6a00846c0811f04da001c00184b11b6100060108023000e10ac00f8db51ab205ac6db82710d42114c25d801d0ab2147c3f6872d22220002011c01b085600846dc83051b6e007c6da84531ab209c4888876e803f006c25f8435000e36dc6dc858d08a6356401184291b5a444400585f507b1006e018804e802b0b8c03a40138b1e42b412991788023004400d801502ee070401b801300e60ef4044828b07bd006e00d8103277e00da00dc01b020600bc0e080f70122060c00f8269048e19e4886401f820607045e7834515a615b405f401b820607040a98185073e00da00cc12f0276187c07e401781de030c026802c801f003c008c0050b65003e008800f002b001404f401383e600dc0078d4c802307cc0088013054a0ab400c8093001e0f5c1548005142e2b4c31b82f5026612ec007801100260a94156801907ae001407d827b0e1601140234013801e47c4002801301f6003c0a180cd0126016400a84b90f6a042a00ac0610286024c009800f000a091c00a810d028a0e3c0868143000a03ec00785f7085e2534092807109c2407a00ac00f010a00da009c005048e450c0334011801e00140088013002a018c00b83d7014a0cfc05683d7014a07cc04980a9071211047808081042e3d6a00ac00500220054009800f013e07cc123843e802b004c008800f000a020400a8151002e006c01080b303e60cf46c0804f060636e200dc04b00c1005e002800f013e004a00ac09f07ad004e008800f0286440400986b70141004e00280ff0286003c01b91f1029a506419583410226042430f8013008602c405781b90722145c31e80c122c617d481240138286003c01b81092832044c8f8832b029a001407f801100921afa008c00f000a00dc07d80d30022282c009802f0032119c08491f1029a506419589730d86044a009c01300b2280406980111416001407d806109c2477c3fe87910f2627ea009ca010022282c069800501f6021c00f806108c601044fd401181a6003c88081430e0e01840988012801f0a040028037001e004400a850d010e0e7c00b82a3054a0474064803f031e))) (q (q (ReplayFast.packedGroup 3 0x1a005c4310026002c0078679013d004e005809325d200bc0088013001e002c33c8268801f0054007805b2285005600a800f20aa00da00dd117001d005600584eb0146003a009c3b704ee0ec43f1849b001d002e002800f0bce4b7406f808d0332450c30c400786de003a001c095001d00061238db7000207cc6c040018036079400582b11b72000c6ac8025000e00046d7842f084a192490e8dac801736e40018d5903ca001c2c780011b5e12fc2588db50c9236c42128dad0b7249243d7907a800f00046d7843104c5000e00084311b5d00060018001000e4f9c6c04007803e006c6dc8649000600046db81e5000e) (ReplayFast.packedGroup 2 0x12e400684bb0012416407983ff00163f647818fdb06a63f5a008c4d90921003e017800504d20044087800f01260ec41c9801300360024002800f020a004400b832b06e6001c090812f00321bcc1e6878d104e197c31c844703e61db2009c0050bf2080a007c1f3000e056a005c14500a5001e005807902fa)) (q (ReplayFast.packedGroup 1 0x3c000800d000500060078037048e07cc00080050b62178c08280090ff6188c0714001800a16c42cc814504a2041400385f3000210fc0088061003a) (ReplayFast.packedGroup 0 0x50b66000400291428003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27202 : (runProg 6 (evenMask 217) (s27202,get4 s27202 0) p27202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h76 h84 h88 h90 h98 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s27202 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3769,(R Z7683 u118 118),(R u1 Z4 1)⟩,⟨Z935,(R Z5211 u84 84),Z935,Z935⟩,⟨Z1827,Z6016,Z1827,Z1827⟩,⟨(R u49 Z2921 49),Z6902,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,Z4326,Z275,Z275⟩,⟨(R Z1127 u118 118),(R Z5312 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2076,Z6219,Z2076,Z2076⟩,⟨(R u63 Z3128 63),Z7096,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4805,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1305,Z5459,Z1305,Z1305⟩,⟨Z2338,Z6603,Z2338,Z2338⟩,⟨(R u127 Z3295 127),Z7227,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z718,(R Z5070 u84 84),Z718,Z718⟩,⟨Z1507,(R Z5711 u100 100),Z1507,Z1507⟩,⟨(R u113 Z2530 113),Z6752,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3595,Z7388,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7725 u118 118),(R u1 Z38 1)⟩,⟨Z978,(R (R Z5232 u84 84) u90 90),Z978,Z978⟩,⟨(R u102 Z1907 102),Z6080,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2980,Z6966,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z335 79),Z4458,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 Z1186 24),(R Z5338 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2121,Z6280,Z2121,Z2121⟩,⟨Z3197,(R Z7126 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z599 76),(R Z4828 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1388,(R Z5510 u90 90),Z1388,Z1388⟩,⟨(R u106 Z2375 106),Z6640,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3359,Z7259,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z748 79),(R Z5103 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1535,(R Z5763 u100 100),Z1535,Z1535⟩,⟨(R u113 Z2633 113),Z6806,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3654,Z7571,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,Z7819,(R u65 Z130 65)⟩,⟨Z1063,(R Z5260 u84 84),Z1063,Z1063⟩,⟨Z2002,Z6136,Z2002,Z2002⟩,⟨(R u63 Z3036 63),(R Z7020 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z397,(R Z4768 u84 84),Z397,Z397⟩,⟨(R u24 Z1202 24),(R Z5376 u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2181 106),Z6423,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3234 63),Z7162,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4862 u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u76 Z1426 76),(R (R Z5545 u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u106 Z2393 106),(R Z6684 u118 118),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3456,Z7278,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5151 u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5788 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2739 113),Z6833,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3692,Z7626,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4242 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1087 24),(R Z5289 u84 84),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2047,Z6176,Z2047,Z2047⟩,⟨Z3094,Z7046,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z446 65),Z4786,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1289,Z5414,Z1289,Z1289⟩,⟨Z2259,Z6507,Z2259,Z2259⟩,⟨(R u127 Z3261 127),Z7190,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,Z4893,Z669,Z669⟩,⟨Z1490,(R Z5583 u90 90),Z1490,Z1490⟩,⟨Z2478,Z6726,Z2478,Z2478⟩,⟨Z3524,Z7336,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5193 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5859,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6872 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3737,Z7662,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,Z7700,(R u1 Z9 1)⟩,⟨Z943,(R Z5217 u84 84),Z943,Z943⟩,⟨(R Z1843 u52 52),Z6031,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2946 113),Z6908,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u102 Z283 102),Z4350,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1136 24),Z5319,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2099,Z6232,Z2099,Z2099⟩,⟨(R u127 Z3153 127),(R Z7105 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4810,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1310,Z5463,Z1310,Z1310⟩,⟨Z2344,Z6612,Z2344,Z2344⟩,⟨(R u127 Z3299 127),Z7232,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z722,(R Z5074 u90 90),Z722,Z722⟩,⟨Z1513,(R Z5716 u100 100),Z1513,Z1513⟩,⟨(R u113 Z2538 113),Z6757,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3613,Z7422,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7777,Z88⟩,⟨(R Z994 u52 52),(R (R Z5237 u84 84) u100 100),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u102 (R u98 Z1955 98) 102),Z6088,(R u102 (R u98 Z1955 98) 102),(R u102 (R u98 Z1955 98) 102)⟩,⟨(R Z2989 u42 42),Z6975,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z4694,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u24 Z1190 24),Z5351,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6292,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3213,Z7141,Z3213,Z3213⟩⟩,⟨⟨(R u76 Z603 76),Z4836,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1393,(R Z5521 u90 90),Z1393,Z1393⟩,⟨(R u106 Z2381 106),Z6652,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3376,Z7264,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z752 79),(R Z5111 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1542,(R Z5767 u100 100),Z1542,Z1542⟩,⟨(R u116 Z2678 116),Z6818,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3663,Z7584,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z157,Z3990,(R Z7825 u118 118),Z157⟩,⟨Z1071,(R Z5265 u84 84),Z1071,Z1071⟩,⟨Z2024,Z6144,Z2024,Z2024⟩,⟨(R u127 Z3050 127),(R Z7029 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4772 u84 84),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1236,(R Z5381 u100 100),Z1236,Z1236⟩,⟨Z2191,Z6436,Z2191,Z2191⟩,⟨(R u127 Z3249 127),(R Z7172 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4866 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5549 u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3489,(R Z7285 u118 118),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5156 u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1606,Z5827,Z1606,Z1606⟩,⟨(R Z2750 u118 118),Z6838,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3701,Z7638,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4247 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),(R Z5300 u84 84),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R Z2051 u38 38),Z6190,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u116 Z3099 116),(R Z7051 u118 118),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4791,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1293,(R Z5420 u90 90),Z1293,Z1293⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6518,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3266 63),Z7195,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z690,Z4899,Z690,Z690⟩,⟨Z1494,(R Z5598 u100 100),Z1494,Z1494⟩,⟨Z2501,Z6731,Z2501,Z2501⟩,⟨Z3553,Z7342,Z3553,Z3553⟩⟩,⟨⟨Z885,(R Z5197 u84 84),Z885,Z885⟩,⟨Z1788,Z5865,Z1788,Z1788⟩,⟨(R u127 Z2846 127),(R Z6883 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,Z7667,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R Z7710 u118 118),(R u65 Z24 65)⟩,⟨(R Z966 u84 84),(R Z5221 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1893 u38 38),Z6044,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),Z6913,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4366,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1176 u88 88),Z5326,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2107 u42 42),Z6246,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),Z7111,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4815 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1364,Z5484,Z1364,Z1364⟩,⟨Z2351,(R Z6624 u118 118),Z2351,Z2351⟩,⟨Z3320,Z7237,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),Z5083,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1519,Z5740,Z1519,Z1519⟩,⟨(R u49 Z2550 49),(R Z6762 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3619,Z7461,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,Z7797,(R u65 Z115 65)⟩,⟨Z1032,(R Z5245 u84 84),Z1032,Z1032⟩,⟨(R u102 (R u98 Z1963 98) 102),Z6100,(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u106 Z2994 106),(R Z6980 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4754 u90 90),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1194 24),Z5365,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6328,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R Z3224 u118 118),Z7147,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z608 76),Z4851,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1398,(R (R Z5532 u90 90) u100 100),Z1398,Z1398⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6660,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3412,Z7268,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z757 79),Z5127,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1549 u90 90),(R Z5778 u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116),Z6823,(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2697 u84 84) u100 100) u114 114) 116)⟩,⟨Z3670,Z7605,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4194 u84 84),(R Z7832 u118 118),(R Z165 u12 12)⟩,⟨Z1076,(R (R Z5271 u84 84) u100 100),Z1076,Z1076⟩,⟨Z2029,Z6155,Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R Z7036 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4778 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,Z5396,Z1273,Z1273⟩,⟨Z2237,Z6448,Z2237,Z2237⟩,⟨(R u127 Z3253 127),Z7180,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4879,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R Z5564 u90 90),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6711 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3496,(R Z7292 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),Z5179,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1645,Z5833,Z1645,Z1645⟩,⟨Z2775,Z6859,Z2775,Z2775⟩,⟨Z3716,Z7653,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z249,Z4266,Z249,Z249⟩,⟨Z1096,(R Z5304 u84 84),Z1096,Z1096⟩,⟨(R u102 Z2059 102),Z6204,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u116 Z3111 116),Z7057,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z476,Z4796,Z476,Z476⟩,⟨Z1297,(R Z5430 u90 90),Z1297,Z1297⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6572,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3270 63),Z7215,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,(R Z5057 u84 84),Z695,Z695⟩,⟨Z1499,(R Z5615 u100 100),Z1499,Z1499⟩,⟨Z2505,Z6737,Z2505,Z2505⟩,⟨Z3564,Z7352,Z3564,Z3564⟩⟩,⟨⟨Z889,(R Z5203 u84 84),Z889,Z889⟩,⟨Z1809,Z5934,Z1809,Z1809⟩,⟨(R u127 Z2852 127),Z6892,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3758,Z7672,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3845,(R Z7716 u118 118),(R u65 Z31 65)⟩,⟨Z972,(R (R (R Z5225 u84 84) u90 90) u100 100),Z972,Z972⟩,⟨(R u102 Z1900 102),Z6072,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2965,Z6935,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4414 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,(R Z5332 u90 90),Z1181,Z1181⟩,⟨(R u106 Z2113 106),Z6270,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3177,Z7117,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4823 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1375,Z5506,Z1375,Z1375⟩,⟨(R (R Z2369 u38 38) u42 42),Z6632,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3326,(R Z7246 u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z744 79),Z5087,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1528,Z5750,Z1528,Z1528⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6774,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3647,(R Z7472 u118 118),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3879,Z7802,(R u65 Z126 65)⟩,⟨Z1052,(R Z5254 u84 84),Z1052,Z1052⟩,⟨Z1977,Z6112,Z1977,Z1977⟩,⟨Z3018,Z7015,Z3018,Z3018⟩⟩,⟨⟨Z380,Z4763,Z380,Z380⟩,⟨(R u24 Z1198 24),Z5370,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u106 (R u98 Z2176 98) 106),Z6336,(R u106 (R u98 Z2176 98) 106),(R u106 (R u98 Z2176 98) 106)⟩,⟨(R Z3228 u118 118),Z7154,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u76 Z612 76),Z4856,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1405,(R Z5539 u90 90),Z1405,Z1405⟩,⟨(R u102 Z2389 102),Z6672,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3420,Z7273,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z762 15),Z5144,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5782 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3686,Z7614,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4222 u84 84),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1080 24),(R (R Z5275 u84 84) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2037,Z6167,Z2037,Z2037⟩,⟨Z3071,Z7041,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4782 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),Z5407,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨(R u127 Z3257 127),Z7184,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4889,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z5579 u90 90),Z1480,Z1480⟩,⟨Z2465,Z6719,Z2465,Z2465⟩,⟨Z3505,Z7331,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5188,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1655,Z5854,Z1655,Z1655⟩,⟨(R Z2779 u38 38),Z6865,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3725,(R Z7658 u118 118),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4310,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1119,(R Z5308 u84 84),Z1119,Z1119⟩,⟨Z2066,Z6212,Z2066,Z2066⟩,⟨(R u116 Z3117 116),Z7067,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z484 u42 42),Z4800,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1301,Z5451,Z1301,Z1301⟩,⟨Z2300,Z6588,Z2300,Z2300⟩,⟨(R u127 Z3291 127),Z7222,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z708,(R (R Z5063 u84 84) u100 100),Z708,Z708⟩,⟨Z1503,Z5662,Z1503,Z1503⟩,⟨(R u49 Z2514 49),(R Z6746 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3579,Z7378,Z3579,Z3579⟩⟩,⟨⟨Z922,(R Z5207 u84 84),Z922,Z922⟩,⟨(R (R Z1815 u97 97) u100 100),Z5966,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u116 Z2902 116),Z6897,(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3762,Z7677,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3771,Z7684,(R u1 Z5 1)⟩,⟨Z939,(R (R Z5212 u84 84) u100 100),Z939,Z939⟩,⟨Z1836,(R Z6024 u118 118),Z1836,Z1836⟩,⟨(R u49 Z2932 49),Z6904,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4330 u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5313 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2081 u100 100),Z6220,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z3140 63),Z7098,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4807,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1306,Z5460,Z1306,Z1306⟩,⟨Z2339,Z6604,Z2339,Z2339⟩,⟨(R u127 Z3296 127),Z7229,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z719,(R Z5071 u84 84),Z719,Z719⟩,⟨Z1509,(R Z5713 u100 100),Z1509,Z1509⟩,⟨(R u113 Z2531 113),Z6753,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3596,(R Z7397 u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7726,(R u1 Z40 1)⟩,⟨(R u24 Z981 24),(R (R Z5233 u84 84) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1923 u97 97),Z6082,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2986 u42 42),Z6970,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z340 79),Z4510,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 Z1187 24),(R Z5339 u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R Z2135 u97 97),(R Z6286 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3200,Z7127,Z3200,Z3200⟩⟩,⟨⟨(R u76 Z600 76),Z4832,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1389,(R Z5517 u90 90),Z1389,Z1389⟩,⟨(R u102 Z2376 102),(R Z6647 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3372,Z7260,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R Z5104 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1536,(R Z5764 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6811,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3656,(R Z7576 u118 118),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z139,Z3915,(R Z7821 u118 118),Z139⟩,⟨Z1064,(R Z5262 u84 84),Z1064,Z1064⟩,⟨Z2003,Z6139,Z2003,Z2003⟩,⟨(R u63 Z3037 63),Z7021,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4769 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u24 Z1204 24),(R Z5378 u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u106 (R u98 Z2182 98) 106),Z6428,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u63 Z3237 63),(R Z7165 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4863 u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1427,(R (R Z5546 u90 90) u100 100),Z1427,Z1427⟩,⟨(R u102 Z2394 102),Z6686,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3458,(R Z7281 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),(R Z5152 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2743 113),Z6834,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3694,Z7629,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4243 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1088 24),(R Z5290 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2048,Z6184,Z2048,Z2048⟩,⟨(R Z3095 u52 52),Z7047,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u65 Z447 65),Z4787,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1290,Z5416,Z1290,Z1290⟩,⟨(R (R Z2264 u12 12) u42 42),Z6512,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3263 127),Z7191,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4894,Z671,Z671⟩,⟨Z1491,(R Z5584 u90 90),Z1491,Z1491⟩,⟨Z2479,Z6727,Z2479,Z2479⟩,⟨Z3525,Z7338,Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5194 u84 84) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5862,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2837 127),Z6877,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3741,Z7663,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3813,(R Z7703 u118 118),(R u1 Z12 1)⟩,⟨Z960,(R Z5218 u84 84),Z960,Z960⟩,⟨(R (R Z1844 u34 34) u52 52),Z6036,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2947 113),Z6910,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z287,Z4354,Z287,Z287⟩,⟨Z1167,Z5321,Z1167,Z1167⟩,⟨Z2102,Z6234,Z2102,Z2102⟩,⟨(R u127 Z3154 127),Z7106,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4811,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1341,(R Z5465 u100 100),Z1341,Z1341⟩,⟨Z2345,Z6615,Z2345,Z2345⟩,⟨(R u127 Z3300 127),Z7233,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z723,Z5075,Z723,Z723⟩,⟨Z1515,Z5728,Z1515,Z1515⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6758,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3615,Z7437,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,Z7778,(R u1 Z91 1)⟩,⟨Z1023,(R Z5241 u84 84),Z1023,Z1023⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6095 u118 118),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R Z2990 u42 42),Z6976,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4751 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1191 24),Z5352,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2168 106),Z6316,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3216,Z7144,Z3216,Z3216⟩⟩,⟨⟨(R u76 Z605 76),Z4838,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1394,(R (R Z5522 u90 90) u100 100),Z1394,Z1394⟩,⟨(R u102 Z2382 102),Z6654,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3378,Z7265,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z753 79),(R Z5112 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1546,(R Z5774 u100 100),Z1546,Z1546⟩,⟨(R u116 (R (R Z2694 u100 100) u114 114) 116),Z6820,(R u116 (R (R Z2694 u100 100) u114 114) 116),(R u116 (R (R Z2694 u100 100) u114 114) 116)⟩,⟨Z3665,Z7587,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z160,Z4006,Z7826,Z160⟩,⟨Z1072,(R Z5266 u84 84),Z1072,Z1072⟩,⟨Z2025,Z6148,Z2025,Z2025⟩,⟨(R u127 Z3051 127),Z7030,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4773 u84 84),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1241,Z5393,Z1241,Z1241⟩,⟨Z2203,(R Z6444 u118 118),Z2203,Z2203⟩,⟨(R u127 Z3250 127),Z7175,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4867 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5550 u90 90) u100 100),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3491,Z7286,Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5167,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u24 Z1617 24),Z5828,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2755,Z6852,Z2755,Z2755⟩,⟨Z3703,(R Z7641 u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4254,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1092 24),(R Z5301 u84 84),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R Z2053 u38 38),Z6192,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u116 Z3105 116),Z7052,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z455,Z4793,Z455,Z455⟩,⟨Z1294,(R (R Z5421 u90 90) u100 100),Z1294,Z1294⟩,⟨(R u76 Z2275 76),Z6519,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3267 63),Z7197,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,Z4900,Z691,Z691⟩,⟨Z1495,Z5604,Z1495,Z1495⟩,⟨Z2502,Z6732,Z2502,Z2502⟩,⟨Z3555,Z7346,Z3555,Z3555⟩⟩,⟨⟨Z886,(R (R Z5198 u84 84) u100 100),Z886,Z886⟩,⟨Z1789,Z5867,Z1789,Z1789⟩,⟨(R u127 Z2847 127),Z6884,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3747,Z7668,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7712,(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R (R Z5222 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1894 u38 38),Z6056,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6915 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4369 u90 90),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1177 u88 88),(R Z5327 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2108 u42 42),Z6260,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),Z7112,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4816 u90 90) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1366,Z5496,Z1366,Z1366⟩,⟨Z2352,Z6627,Z2352,Z2352⟩,⟨Z3321,Z7239,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),Z5084,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,Z5747,Z1520,Z1520⟩,⟨Z2594,Z6763,Z2594,Z2594⟩,⟨Z3620,Z7468,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,Z7798,(R u65 Z116 65)⟩,⟨Z1046,(R Z5247 u84 84),Z1046,Z1046⟩,⟨(R u102 Z1965 102),Z6104,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u106 Z2997 106),Z6981,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z366,Z4757,Z366,Z366⟩,⟨(R u24 Z1195 24),Z5367,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u106 Z2172 106),Z6330,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3225 u118 118),Z7151,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z609 76),Z4853,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1399,(R Z5534 u90 90),Z1399,Z1399⟩,⟨(R u106 Z2386 106),(R Z6667 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3415,(R Z7270 u118 118),Z3415,Z3415⟩⟩,⟨⟨Z758,Z5134,Z758,Z758⟩,⟨Z1550,(R Z5779 u100 100),Z1550,Z1550⟩,⟨(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116),Z6824,(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2699 u84 84) u100 100) u114 114) 116)⟩,⟨Z3680,Z7611,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4202 u84 84),Z7845,(R u76 Z172 76)⟩,⟨(R u24 Z1077 24),(R (R Z5272 u84 84) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,Z6156,Z2030,Z2030⟩,⟨(R u127 Z3062 127),Z7037,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4779 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,Z5403,Z1274,Z1274⟩,⟨Z2238,Z6460,Z2238,Z2238⟩,⟨(R u127 Z3254 127),Z7181,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4880,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R Z5573 u90 90),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6712 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3498,Z7320,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),Z5182,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1648,Z5834,Z1648,Z1648⟩,⟨(R Z2776 u38 38),Z6862,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3719,Z7654,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z261,Z4270,Z261,Z261⟩,⟨Z1107,(R Z5305 u84 84),Z1107,Z1107⟩,⟨(R u102 Z2060 102),Z6207,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u116 Z3112 116),Z7059,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4797,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1298,Z5432,Z1298,Z1298⟩,⟨(R u106 (R u76 Z2284 76) 106),Z6576,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3271 63),Z7216,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z702,(R Z5058 u84 84),Z702,Z702⟩,⟨Z1500,Z5648,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6740,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3572,Z7363,Z3572,Z3572⟩⟩,⟨⟨(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R Z5204 u84 84),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114),(R (R (R (R Z914 u66 66) u84 84) u90 90) u114 114)⟩,⟨(R (R Z1812 u97 97) u100 100),Z5959,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2859,Z6893,Z2859,Z2859⟩,⟨Z3759,Z7673,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3847,Z7717,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z973,(R (R Z5227 u84 84) u90 90),Z973,Z973⟩,⟨(R u102 Z1901 102),Z6075,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2969,Z6939,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z328 79),(R Z4415 u90 90),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1183 24),(R Z5334 u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u106 Z2115 106),Z6272,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3194,Z7120,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R Z4824 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1376,Z5507,Z1376,Z1376⟩,⟨(R (R Z2370 u38 38) u42 42),Z6634,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3327,Z7247,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z745 79),Z5091,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1529,Z5751,Z1529,Z1529⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6775,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3649,Z7473,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,Z7804,(R u65 Z127 65)⟩,⟨Z1053,(R Z5255 u84 84),Z1053,Z1053⟩,⟨Z1978,Z6120,Z1978,Z1978⟩,⟨(R u63 Z3024 63),Z7016,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z386,Z4764,Z386,Z386⟩,⟨(R u24 Z1199 24),Z5371,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z6344 u118 118),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,⟨(R Z3229 u118 118),(R Z7156 u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z613 76),Z4857,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1407,(R Z5540 u90 90),Z1407,Z1407⟩,⟨Z2390,Z6674,Z2390,Z2390⟩,⟨Z3451,Z7274,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z766 15),Z5146,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5783 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z6830,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7616 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4230 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1082,(R (R Z5276 u84 84) u100 100),Z1082,Z1082⟩,⟨Z2038,Z6168,Z2038,Z2038⟩,⟨Z3087,Z7042,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z437 65),(R Z4783 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),Z5408,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2247,(R Z6488 u118 118),Z2247,Z2247⟩,⟨(R u127 Z3258 127),(R Z7186 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4890,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5580 u90 90),Z1481,Z1481⟩,⟨Z2468,Z6722,Z2468,Z2468⟩,⟨Z3510,Z7332,Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5189,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1656 u88 88),Z5855,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2806,(R Z6867 u118 118),Z2806,Z2806⟩,⟨Z3727,Z7659,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4314 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1123 u88 88),(R Z5309 u84 84),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u102 Z2070 102),Z6214,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3120,Z7069,Z3120,Z3120⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4801,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1302,(R Z5454 u100 100),Z1302,Z1302⟩,⟨Z2301,(R Z6596 u118 118),Z2301,Z2301⟩,⟨(R u127 Z3292 127),Z7223,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z711,(R Z5067 u84 84),Z711,Z711⟩,⟨Z1504,(R Z5668 u100 100),Z1504,Z1504⟩,⟨(R u49 Z2515 49),Z6747,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3589,Z7379,Z3589,Z3589⟩⟩,⟨⟨Z925,(R (R Z5208 u84 84) u90 90),Z925,Z925⟩,⟨(R Z1817 u97 97),Z5982,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6899 u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,⟨Z3763,Z7678,Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R Z7687 u118 118),(R u1 Z6 1)⟩,⟨Z940,(R Z5214 u84 84),Z940,Z940⟩,⟨(R (R Z1839 u34 34) u52 52),Z6027,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2940 113),Z6905,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z281,Z4338,Z281,Z281⟩,⟨Z1129,Z5316,Z1129,Z1129⟩,⟨Z2083,(R Z6226 u118 118),Z2083,Z2083⟩,⟨(R u127 Z3151 127),Z7100,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨Z1307,Z5461,Z1307,Z1307⟩,⟨Z2342,Z6607,Z2342,Z2342⟩,⟨(R u127 Z3297 127),Z7230,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z720,(R Z5072 u84 84),Z720,Z720⟩,⟨Z1510,(R Z5714 u100 100),Z1510,Z1510⟩,⟨(R u113 Z2533 113),Z6755,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3601,Z7411,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,(R Z7732 u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z982 24),(R (R Z5234 u84 84) u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6084,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨Z2987,Z6973,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z341 79),Z4634,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1188 24),Z5341,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u106 (R u98 Z2164 98) 106),(R Z6288 u118 118),(R u106 (R u98 Z2164 98) 106),(R u106 (R u98 Z2164 98) 106)⟩,⟨Z3201,Z7138,Z3201,Z3201⟩⟩,⟨⟨(R u76 Z601 76),Z4834,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1390,(R Z5519 u90 90),Z1390,Z1390⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6648 u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3373,Z7261,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5105 u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1540,(R Z5765 u100 100),Z1540,Z1540⟩,⟨(R u113 Z2635 113),Z6813,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3658,Z7577,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z141,(R Z3982 u84 84),Z7822,Z141⟩,⟨Z1069,(R Z5263 u84 84),Z1069,Z1069⟩,⟨Z2015,Z6140,Z2015,Z2015⟩,⟨(R u127 Z3045 127),Z7023,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z401,(R (R Z4770 u84 84) u90 90),Z401,Z401⟩,⟨(R u24 Z1208 24),(R Z5379 u100 100),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2185 106),Z6430,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3247 63),Z7166,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4864 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1430 76),(R (R Z5547 u90 90) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2401,Z6687,Z2401,Z2401⟩,⟨Z3460,Z7282,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R Z5153 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2744 113),Z6835,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3696,(R Z7632 u118 118),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4245 u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1089 24),(R Z5298 u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2049,Z6186,Z2049,Z2049⟩,⟨(R Z3096 u52 52),Z7048,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4788,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1291,Z5417,Z1291,Z1291⟩,⟨(R u106 Z2269 106),Z6514,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3264,Z7193,Z3264,Z3264⟩⟩,⟨⟨Z688,Z4897,Z688,Z688⟩,⟨Z1492,(R Z5585 u90 90),Z1492,Z1492⟩,⟨Z2491,(R Z6729 u118 118),Z2491,Z2491⟩,⟨Z3547,Z7339,Z3547,Z3547⟩⟩,⟨⟨Z864,(R Z5195 u84 84),Z864,Z864⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z6879 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3742,(R Z7665 u118 118),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3814,Z7704,(R u1 Z15 1)⟩,⟨(R Z964 u84 84),(R Z5219 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u113 Z2952 113),Z6911,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4358,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1168,Z5323,Z1168,Z1168⟩,⟨(R Z2104 u42 42),Z6242,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),Z7107,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4812,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1343,(R Z5469 u100 100),Z1343,Z1343⟩,⟨Z2347,Z6616,Z2347,Z2347⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),Z5077,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,Z5738,Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6759,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3616,Z7439,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,Z7781,(R u1 Z92 1)⟩,⟨Z1025,(R Z5243 u84 84),Z1025,Z1025⟩,⟨(R u102 Z1959 102),(R Z6096 u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2991 u42 42),Z6977,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z349,Z4752,Z349,Z349⟩,⟨(R u24 Z1192 24),Z5362,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2169 106),Z6323,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3219,Z7145,Z3219,Z3219⟩⟩,⟨⟨(R u76 Z606 76),Z4846,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1395,(R Z5530 u90 90),Z1395,Z1395⟩,⟨(R u102 Z2383 102),Z6656,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3380,Z7266,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z754 79),(R Z5113 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1547 u90 90),(R Z5775 u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 (R (R Z2695 u84 84) u114 114) 116),Z6821,(R u116 (R (R Z2695 u84 84) u114 114) 116),(R u116 (R (R Z2695 u84 84) u114 114) 116)⟩,⟨Z3666,Z7598,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4130,(R Z7828 u118 118),(R Z162 u12 12)⟩,⟨Z1074,(R Z5267 u84 84),Z1074,Z1074⟩,⟨Z2027,Z6150,Z2027,Z2027⟩,⟨(R u127 Z3056 127),(R Z7032 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4774 u84 84) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1259,Z5394,Z1259,Z1259⟩,⟨Z2214,Z6446,Z2214,Z2214⟩,⟨(R u127 Z3251 127),Z7176,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4877,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1452,(R Z5562 u90 90),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6699,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3493,(R Z7288 u118 118),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5171,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1629,Z5831,Z1629,Z1629⟩,⟨Z2768,Z6856,Z2768,Z2768⟩,⟨Z3704,Z7642,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z244,(R Z4258 u90 90),Z244,Z244⟩,⟨Z1094,(R Z5302 u84 84),Z1094,Z1094⟩,⟨(R Z2054 u38 38),Z6200,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u116 Z3106 116),Z7055,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z459,Z4794,Z459,Z459⟩,⟨Z1295,(R Z5428 u90 90),Z1295,Z1295⟩,⟨(R u76 Z2278 76),(R Z6526 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3268 63),(R Z7200 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z692,Z4901,Z692,Z692⟩,⟨Z1496,Z5606,Z1496,Z1496⟩,⟨Z2503,Z6735,Z2503,Z2503⟩,⟨Z3560,Z7348,Z3560,Z3560⟩⟩,⟨⟨Z887,(R Z5200 u84 84),Z887,Z887⟩,⟨Z1791,Z5870,Z1791,Z1791⟩,⟨(R u127 Z2849 127),Z6889,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3749,Z7669,Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,Z7713,(R u65 Z26 65)⟩,⟨Z969,(R (R Z5223 u84 84) u90 90),Z969,Z969⟩,⟨(R Z1896 u38 38),Z6068,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),Z6916,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z300,(R Z4374 u90 90),Z300,Z300⟩,⟨(R Z1179 u88 88),(R Z5329 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2110 106),Z6264,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3166 127),Z7114,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4818 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1369,Z5497,Z1369,Z1369⟩,⟨Z2358,Z6628,Z2358,Z2358⟩,⟨Z3324,Z7241,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z742 79),Z5085,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1521,Z5748,Z1521,Z1521⟩,⟨(R u49 Z2610 49),Z6767,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,Z7469,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7799,(R u65 Z117 65)⟩,⟨Z1048,(R (R Z5248 u84 84) u100 100),Z1048,Z1048⟩,⟨(R u102 (R u98 Z1968 98) 102),Z6106,(R u102 (R u98 Z1968 98) 102),(R u102 (R u98 Z1968 98) 102)⟩,⟨(R u106 Z3003 106),(R Z6990 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4758 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u24 Z1196 24),Z5368,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u106 (R u98 Z2173 98) 106),Z6332,(R u106 (R u98 Z2173 98) 106),(R u106 (R u98 Z2173 98) 106)⟩,⟨Z3226,Z7152,Z3226,Z3226⟩⟩,⟨⟨(R u76 Z610 76),Z4854,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1401,(R Z5536 u90 90),Z1401,Z1401⟩,⟨(R u106 Z2387 106),(R Z6668 u118 118),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3417,Z7271,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),Z5137,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1551 u90 90),(R Z5780 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2700,Z6825,Z2700,Z2700⟩,⟨Z3683,Z7612,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z4210 u84 84),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u24 Z1078 24),(R (R Z5273 u84 84) u100 100),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2035,(R Z6163 u118 118),Z2035,Z2035⟩,⟨(R u127 Z3063 127),Z7038,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4780 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,Z5404,Z1280,Z1280⟩,⟨Z2240,Z6472,Z2240,Z2240⟩,⟨(R u127 Z3255 127),Z7182,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4881,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R Z5575 u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6713,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3500,Z7321,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5184,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1653 u88 88),Z5837,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2777 u38 38),Z6863,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3721,Z7655,Z3721,Z3721⟩⟩⟩,⟨⟨⟨Z268,Z4302,Z268,Z268⟩,⟨Z1108,(R Z5306 u84 84),Z1108,Z1108⟩,⟨Z2064,Z6208,Z2064,Z2064⟩,⟨(R u116 Z3114 116),Z7061,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4798,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1299,Z5440,Z1299,Z1299⟩,⟨(R u76 Z2287 76),Z6580,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3272 63),Z7218,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z705,(R (R Z5059 u84 84) u90 90),Z705,Z705⟩,⟨Z1501,Z5652,Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z6741,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3575,Z7365,Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R Z5205 u84 84),(R (R (R Z915 u66 66) u90 90) u114 114),(R (R (R Z915 u66 66) u90 90) u114 114)⟩,⟨(R (R Z1813 u97 97) u100 100),Z5962,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u24 Z2875 24),Z6894,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3760,Z7674,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R Z7721 u118 118),(R u1 Z36 1)⟩,⟨(R u24 Z975 24),(R (R Z5229 u84 84) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u102 Z1905 102),Z6076,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2972,Z6941,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z331 79),(R Z4418 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1184 24),(R Z5336 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u106 Z2116 106),Z6276,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3195,Z7121,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z593 76),(R Z4825 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R (R Z2373 u38 38) u42 42),Z6636,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3352,Z7257,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z5099,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1530,Z5752,Z1530,Z1530⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6778,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3651,(R Z7481 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,Z7814,(R u65 Z128 65)⟩,⟨Z1057,(R Z5256 u84 84),Z1057,Z1057⟩,⟨Z1980,Z6124,Z1980,Z1980⟩,⟨(R u63 Z3025 63),Z7017,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z390,Z4765,Z390,Z390⟩,⟨(R u24 Z1200 24),Z5372,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6348,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨(R u63 Z3232 63),Z7157,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4858,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1409,(R Z5541 u90 90),Z1409,Z1409⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6676,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3452,(R Z7276 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),Z5147,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5784 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6831,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3690,Z7617,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4238 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1083,(R Z5287 u84 84),Z1083,Z1083⟩,⟨Z2039,Z6170,Z2039,Z2039⟩,⟨(R Z3092 u52 52),Z7044,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z4784,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),Z5411,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2248,Z6492,Z2248,Z2248⟩,⟨(R u127 Z3259 127),Z7187,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4891,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R Z5581 u90 90),Z1482,Z1482⟩,⟨Z2475,Z6723,Z2475,Z2475⟩,⟨Z3517,Z7334,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5191,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1657 u88 88),Z5856,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2824 63),Z6868,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3729,Z7660,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4318,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5310 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u102 Z2071 102),Z6216,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3124,Z7081,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z486 76),Z4802,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1303,Z5456,Z1303,Z1303⟩,⟨Z2318,Z6599,Z2318,Z2318⟩,⟨(R u127 Z3293 127),(R Z7225 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,(R Z5068 u84 84),Z714,Z714⟩,⟨Z1505,Z5704,Z1505,Z1505⟩,⟨(R u49 Z2518 49),Z6748,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3591,(R Z7381 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z926,(R Z5209 u84 84),Z926,Z926⟩,⟨Z1823,Z5999,Z1823,Z1823⟩,⟨Z2912,Z6900,Z2912,Z2912⟩,⟨Z3764,(R Z7680 u118 118),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7698,(R u1 Z8 1)⟩,⟨Z941,(R Z5216 u84 84),Z941,Z941⟩,⟨(R (R Z1842 u34 34) u52 52),Z6028,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨(R u113 Z2943 113),Z6906,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u102 Z282 102),Z4346,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1130 24),(R Z5317 u100 100),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2096,(R Z6228 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3152 127),Z7102,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4809,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1308,Z5462,Z1308,Z1308⟩,⟨Z2343,Z6610,Z2343,Z2343⟩,⟨(R u127 Z3298 127),Z7231,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z721,Z5073,Z721,Z721⟩,⟨Z1512,(R Z5715 u100 100),Z1512,Z1512⟩,⟨(R u113 Z2534 113),Z6756,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3602,Z7416,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7776,(R u1 Z43 1)⟩,⟨(R u24 Z987 24),(R Z5236 u84 84),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z1954 102),Z6087,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2988 u42 42),Z6974,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z4678,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1189 24),Z5350,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u106 Z2165 106),Z6290,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3210,Z7140,Z3210,Z3210⟩⟩,⟨⟨(R u76 Z602 76),Z4835,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1392,(R Z5520 u90 90),Z1392,Z1392⟩,⟨(R u106 Z2380 106),Z6651,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3375,(R Z7263 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z5110 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1541,(R Z5766 u100 100),Z1541,Z1541⟩,⟨(R u113 Z2636 113),Z6817,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3661,Z7581,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z151,Z3986,Z7823,Z151⟩,⟨Z1070,(R Z5264 u84 84),Z1070,Z1070⟩,⟨Z2016,Z6143,Z2016,Z2016⟩,⟨(R u127 Z3049 127),(R Z7025 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4771 u84 84),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1235,(R Z5380 u100 100),Z1235,Z1235⟩,⟨Z2189,Z6432,Z2189,Z2189⟩,⟨(R u127 Z3248 127),Z7169,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4865 u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u76 Z1439 76),(R (R Z5548 u90 90) u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6688,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3488,Z7283,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),(R Z5155 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5825,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6837 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,Z7636,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4246 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R Z5299 u84 84),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2050,Z6188,Z2050,Z2050⟩,⟨(R Z3097 u52 52),Z7049,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4789 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1292,(R Z5418 u90 90),Z1292,Z1292⟩,⟨(R u106 Z2271 106),Z6516,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3265 63),Z7194,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z689,Z4898,Z689,Z689⟩,⟨Z1493,(R Z5586 u90 90),Z1493,Z1493⟩,⟨Z2492,Z6730,Z2492,Z2492⟩,⟨Z3551,(R Z7341 u118 118),Z3551,Z3551⟩⟩,⟨⟨Z875,(R Z5196 u84 84),Z875,Z875⟩,⟨Z1770,Z5864,Z1770,Z1770⟩,⟨(R u127 Z2841 127),Z6880,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3745,Z7666,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3816,Z7705,(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z5220 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1892 u38 38),Z6040,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),Z6912,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4362,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1174,Z5324,Z1174,Z1174⟩,⟨(R Z2105 u42 42),Z6244,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),Z7110,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4813 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1362,(R Z5470 u100 100),Z1362,Z1362⟩,⟨Z2348,(R Z6623 u118 118),Z2348,Z2348⟩,⟨Z3318,(R Z7236 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R Z5078 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,Z5739,Z1518,Z1518⟩,⟨(R u49 Z2548 49),Z6760,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,(R Z7442 u118 118),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,Z7787,(R u1 Z104 1)⟩,⟨Z1031,(R Z5244 u84 84),Z1031,Z1031⟩,⟨(R u102 (R u98 Z1961 98) 102),Z6099,(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨Z2992,Z6978,Z2992,Z2992⟩⟩,⟨⟨Z353,Z4753,Z353,Z353⟩,⟨(R u24 Z1193 24),(R Z5363 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6324,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3222,Z7146,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z607 76),(R Z4849 u100 100),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1396,(R Z5531 u90 90),Z1396,Z1396⟩,⟨Z2384,Z6659,Z2384,Z2384⟩,⟨Z3405,Z7267,Z3405,Z3405⟩⟩,⟨⟨(R u79 Z755 79),(R Z5114 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1548 u90 90),(R Z5776 u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),Z6822,(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2696 u84 84) u100 100) u114 114) 116)⟩,⟨Z3668,Z7604,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z164,(R Z4190 u84 84),Z7829,Z164⟩,⟨Z1075,(R (R Z5269 u84 84) u100 100),Z1075,Z1075⟩,⟨Z2028,Z6152,Z2028,Z2028⟩,⟨(R u127 Z3057 127),Z7033,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,(R Z4776 u84 84),Z406,Z406⟩,⟨Z1260,Z5395,Z1260,Z1260⟩,⟨Z2236,Z6447,Z2236,Z2236⟩,⟨(R u127 Z3252 127),Z7179,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4878,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,(R Z5563 u90 90),Z1469,Z1469⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6700,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3495,Z7289,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),Z5178,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1644,Z5832,Z1644,Z1644⟩,⟨(R Z2774 u38 38),Z6857,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3706,Z7652,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z247,Z4262,Z247,Z247⟩,⟨Z1095,(R Z5303 u84 84),Z1095,Z1095⟩,⟨(R u102 Z2058 102),Z6203,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u116 Z3108 116),Z7056,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z465,Z4795,Z465,Z465⟩,⟨Z1296,(R Z5429 u90 90),Z1296,Z1296⟩,⟨(R u106 Z2280 106),Z6532,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3269 63),Z7201,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,Z4902,Z694,Z694⟩,⟨Z1497,(R Z5613 u100 100),Z1497,Z1497⟩,⟨Z2504,Z6736,Z2504,Z2504⟩,⟨Z3563,(R Z7351 u118 118),Z3563,Z3563⟩⟩,⟨⟨Z888,(R Z5202 u84 84),Z888,Z888⟩,⟨Z1808,Z5871,Z1808,Z1808⟩,⟨(R u127 Z2850 127),Z6890,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3756,(R Z7671 u118 118),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,Z7714,(R u65 Z28 65)⟩,⟨(R u24 Z971 24),(R (R Z5224 u84 84) u90 90),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1899 102),Z6071,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2961,Z6920,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z309 15),(R Z4413 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),(R (R Z5330 u90 90) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2112 106),Z6268,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3175,(R Z7116 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4822 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1371,Z5503,Z1371,Z1371⟩,⟨Z2364,Z6631,Z2364,Z2364⟩,⟨Z3325,Z7243,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z743 79),Z5086,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1525,Z5749,Z1525,Z1525⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6772,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3644,Z7470,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R Z7801 u118 118),(R u65 Z118 65)⟩,⟨Z1051,(R Z5252 u84 84),Z1051,Z1051⟩,⟨(R (R u102 Z1974 102) u118 118),Z6108,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R (R Z3013 u90 90) u114 114),Z7002,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u24 Z372 24),Z4762,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u24 Z1197 24),Z5369,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u106 Z2174 106),Z6335,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R Z3227 u118 118),Z7153,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z611 76),Z4855,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1403,(R Z5538 u90 90),Z1403,Z1403⟩,⟨(R u102 Z2388 102),Z6671,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3418,Z7272,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),(R Z5138 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1552 u90 90),(R Z5781 u100 100),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2701 49),(R Z6827 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3684,Z7613,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4214 u84 84) u100 100),Z194,Z194⟩,⟨(R u24 Z1079 24),(R (R Z5274 u84 84) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2036,(R Z6164 u118 118),Z2036,Z2036⟩,⟨Z3068,Z7040,Z3068,Z3068⟩⟩,⟨⟨Z429,(R Z4781 u84 84),Z429,Z429⟩,⟨(R Z1282 u90 90),Z5406,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨(R u127 Z3256 127),Z7183,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4882,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R Z5577 u90 90),Z1479,Z1479⟩,⟨Z2454,Z6714,Z2454,Z2454⟩,⟨Z3501,Z7325,Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5187,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1654 u88 88),Z5853,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2778 u38 38),Z6864,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3722,Z7656,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4306,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,(R Z5307 u84 84),Z1110,Z1110⟩,⟨Z2065,Z6210,Z2065,Z2065⟩,⟨(R u116 Z3115 116),Z7063,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4799 u90 90),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1300,Z5443,Z1300,Z1300⟩,⟨Z2295,Z6584,Z2295,Z2295⟩,⟨(R u63 Z3274 63),Z7220,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z707,(R Z5062 u84 84),Z707,Z707⟩,⟨Z1502,Z5659,Z1502,Z1502⟩,⟨(R u49 Z2511 49),Z6744,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3578,Z7377,Z3578,Z3578⟩⟩,⟨⟨Z917,(R Z5206 u84 84),Z917,Z917⟩,⟨(R (R Z1814 u97 97) u100 100),Z5964,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u116 Z2891 116),Z6896,(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3761,(R Z7676 u118 118),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3849,Z7723,(R u1 Z37 1)⟩,⟨(R u24 Z976 24),(R (R Z5231 u84 84) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1906 102),Z6079,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2978,(R Z6944 u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z334 79),(R Z4419 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1185 24),(R Z5337 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u106 Z2119 106),Z6278,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3196,Z7124,Z3196,Z3196⟩⟩,⟨⟨(R u76 Z594 76),Z4827,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1382,(R Z5509 u90 90),Z1382,Z1382⟩,⟨(R (R Z2374 u38 38) u42 42),Z6639,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3357,Z7258,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z747 79),(R Z5102 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1534,(R Z5762 u100 100),Z1534,Z1534⟩,⟨(R u113 Z2632 113),Z6781,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3652,Z7567,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3883,Z7818,(R u65 Z129 65)⟩,⟨Z1058,(R (R Z5258 u84 84) u100 100),Z1058,Z1058⟩,⟨Z2001,Z6128,Z2001,Z2001⟩,⟨(R u63 Z3031 63),Z7018,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z392,Z4767,Z392,Z392⟩,⟨(R u24 Z1201 24),(R Z5374 u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6416,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u63 Z3233 63),Z7158,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4860 u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1412,(R (R Z5543 u90 90) u100 100),Z1412,Z1412⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z6682 u118 118),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3454,Z7277,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z768 15),(R Z5149 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5785 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6832,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,Z7623,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4241 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R Z5288 u84 84),Z1086,Z1086⟩,⟨Z2040,Z6172,Z2040,Z2040⟩,⟨(R Z3093 u52 52),Z7045,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4785 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1287,Z5413,Z1287,Z1287⟩,⟨Z2250,Z6506,Z2250,Z2250⟩,⟨(R u127 Z3260 127),Z7189,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4892,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,(R Z5582 u90 90),Z1483,Z1483⟩,⟨Z2477,Z6724,Z2477,Z2477⟩,⟨Z3519,Z7335,Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5192,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5857,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2826 63),Z6870,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,Z7661,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4322,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z5311 u84 84),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u102 Z2072 102),Z6218,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z3127 63),Z7095,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R Z4803 u100 100),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨Z1304,Z5458,Z1304,Z1304⟩,⟨Z2319,Z6600,Z2319,Z2319⟩,⟨(R u127 Z3294 127),Z7226,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z717,(R Z5069 u84 84),Z717,Z717⟩,⟨Z1506,(R Z5709 u100 100),Z1506,Z1506⟩,⟨(R u49 Z2524 49),Z6751,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3593,Z7382,Z3593,Z3593⟩⟩,⟨⟨Z934,(R Z5210 u84 84),Z934,Z934⟩,⟨Z1825,Z6012,Z1825,Z1825⟩,⟨(R u49 Z2920 49),Z6901,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3765,Z7681,Z3765,Z3765⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27202 ok27202)
