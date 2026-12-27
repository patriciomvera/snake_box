import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s34598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244331) (lf 990910678095855704) (lf 90117)) (node (lf 6510092321) (lf 1008913531397734458) (lf 1044942872669356068) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 963886874261880872) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315693605) (lf 105013292859412) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3359067) (lf 801715505831755784) (lf 5033271307)) (node (lf 3020251149) (lf 1135030264486920288) (lf 8117477213021594533930) (lf 3020251149)) (node (lf 133605361377491) (lf 95661807026222) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449927727) (lf 118760074313764) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 119857706909763) (lf 7969759128750899150860) (lf 3422724115)) (node (lf 11289668611578869858322) (lf 8265069165716397735952) (lf 909834882237677636) (lf 11289668611578869858322)) (node (lf 119311441748167) (lf 8265096221399022469198) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 1098983323848310826) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361547) (lf 131952334995496) (lf 7969885233938512265236) (lf 10537361547)) (node (lf 516155) (lf 927827293198991388) (lf 1044956066809086032) (lf 516155)) (node (lf 14832853205) (lf 860278797419986952) (lf 14832853205) (lf 14832853205)) (node (lf 2023615) (lf 909835982755938374) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335431) (lf 3522875) (lf 1098999268176199772) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 954876381639639118) (lf 134148203872292) (lf 88255274378863047984037892)) (node (lf 14765605060) (lf 1135039055815114792) (lf 14765605060) (lf 14765605060)) (node (lf 16577798375) (lf 891794096455729172) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887652997286160605194) (lf 3490145) (lf 8560172030501967134728) (lf 9887652997286160605194)) (node (lf 59927477723149) (lf 774698303698042896) (lf 1044932977064804402) (lf 59927477723149)) (node (lf 64327135158341) (lf 8855392014166615818286) (lf 64327135158341) (lf 64327135158341)) (node (lf 8657969261) (lf 860285396503117862) (lf 8657969261) (lf 8657969261))) (node (node (lf 1243008891726479364) (lf 927848735286345744) (lf 1044912086343876620) (lf 1243008891726479364)) (node (lf 2007189) (lf 981863891657768976) (lf 8560262135479863541828) (lf 2007189)) (node (lf 66526963769431) (lf 8043744303011894837332) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 1044957721042681906) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127537679366701088780) (lf 981879287706239020) (lf 8560235087493820203028) (lf 85837127537679366701088780)) (node (lf 11953940565910645915652) (lf 9298167905236374257692) (lf 9003056061838852423768) (lf 11953940565910645915652)) (node (lf 778319) (lf 972852292678778888) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 122608834936902) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 630578721870413832) (lf 2483200005)) (node (lf 126455045701766) (lf 981901277938794580) (lf 8117414160427787976742) (lf 126455045701766)) (node (lf 131405532684431) (lf 837764092986343468) (lf 131405532684431) (lf 131405532684431)) (node (lf 131957033582820) (lf 1044916484390510612) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11611119757) (lf 3482023) (lf 990866690986868744) (lf 11611119757)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 891816085681651772) (lf 131403384971431)) (node (lf 119311307530437) (lf 1008908577555349562) (lf 119311307530437) (lf 119311307530437)) (node (lf 7718199347) (lf 1004421475300212774) (lf 7718199347) (lf 7718199347))) (node (node (lf 1745045) (lf 89620667088924) (lf 1098959680723779604) (lf 1745045)) (node (lf 103916399583387) (lf 1134992876326158364) (lf 7969939304621831503942) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 981902374564741206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 1044957721713770556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615890572) (lf 954858784151855150) (lf 91264834125860) (lf 8117414157133615890572)) (node (lf 963883583311200390) (lf 95661135872040) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714764448) (lf 122604942032908) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178765) (lf 122609103372362) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 74772159692808) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 117660831383638) (lf 9002956955159259398182) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 8265096202707324796972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 15772246187) (lf 103360468844580) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3219847) (lf 1098953083654602760) (lf 1187857)) (node (lf 7583686673) (lf 9297942718657935556624) (lf 8117540273311982485564) (lf 7583686673)) (node (lf 121510330671253) (lf 1080980466318344256) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936103172250681428) (lf 1004411579963850794) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10805747849) (lf 1135014318951071772) (lf 846758099175309332) (lf 10805747849)) (node (lf 68723839311901) (lf 837755296893321244) (lf 1098989367538090058) (lf 68723839311901)) (node (lf 53332555816989) (lf 1135039055815180400) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879))) (node (node (lf 1269911) (lf 117660831105078) (lf 1044932977064558628) (lf 1269911)) (node (lf 5436383241) (lf 1008908577555300392) (lf 5436383241) (lf 5436383241)) (node (lf 1925351) (lf 122604942393356) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 14966161488) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 1044957723592818776) (lf 90119)) (node (lf 1319057) (lf 1135009371618508858) (lf 972886377069330468) (lf 1319057)) (node (lf 99740291233317385788735498) (lf 1135023662652096552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443580645) (lf 747678908379611156) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3539291) (lf 7453331357280361742344) (lf 10403029131)) (node (lf 59926403964965) (lf 1135039060579942512) (lf 93465736773674) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 837765196256067630) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194319) (lf 120952655151140) (lf 16175194319) (lf 16175194319))) (node (node (lf 10134659219) (lf 89619861667856) (lf 846753701128798220) (lf 10134659219)) (node (lf 12550824083) (lf 7896161305839299887120) (lf 909834884116725828) (lf 12550824083)) (node (lf 135804116164807) (lf 8265105228598277226574) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077785) (lf 1004410480989077554) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111123) (lf 13087211560) (lf 909808493958610964) (lf 14698111123)) (node (lf 1564847) (lf 8855392004271011168284) (lf 1099005860212703312) (lf 1564847)) (node (lf 139103053766813) (lf 882810539452432392) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 122608834707526) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3375425) (lf 127550597431391) (lf 1597579)) (node (lf 30239724216359) (lf 981897979403911246) (lf 118754504278052) (lf 30239724216359)) (node (lf 120959836651660) (lf 783720897457799212) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040911015) (lf 1004413777510744084) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3228003) (lf 7748524298456525225992) (lf 95117487743115)) (node (lf 11611226252) (lf 79169132494864) (lf 8117540267814424346674) (lf 11611226252)) (node (lf 64327672078421) (lf 8265123225404600696878) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753663541480) (lf 882796792805621798) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981046450943836164) (lf 963877532305375248) (lf 8560262104693537964044) (lf 10182981046450943836164)) (node (lf 65424633258007) (lf 9298167898639304491024) (lf 1044942872938086468) (lf 65424633258007)) (node (lf 8120901717) (lf 8265123246295321624660) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 1098976173398679602) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 1080958479508570156) (lf 8560262109091584475156) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 783720896249823272) (lf 1099005860212736104) (lf 1026937276495052932)) (node (lf 1827023) (lf 1044909887320481800) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 111057050402890) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3457353) (lf 7305577260705321746440) (lf 10000343173)) (node (lf 2751782921) (lf 1080980466318344227) (lf 7969876236634862157862) (lf 2751782921)) (node (lf 1071978770998018190) (lf 9297996777246626889772) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16108036326) (lf 122605479493652) (lf 16108036326) (lf 16108036326))) (node (node (lf 5301739535) (lf 3277173) (lf 8117513223126915891208) (lf 5301739535)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 909830484191166524) (lf 1071961176664260750)) (node (lf 134705007206611) (lf 8265069188806141919290) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662515) (lf 1044957720237375526) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838659603) (lf 107212853215260) (lf 747678907372978196) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 8043555121041219354652) (lf 972886378411655238) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 9298167937122211463254) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1098983325056270396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 1008901984982138926) (lf 91266713174052) (lf 778273)) (node (lf 5436399685) (lf 954858784151683112) (lf 5436399685) (lf 5436399685)) (node (lf 843877) (lf 1004396184787566604) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 115455096930384) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 74774038741000) (lf 11208417415)) (node (lf 102816082665643) (lf 1008926176385433690) (lf 9002983976757023670310) (lf 102816082665643)) (node (lf 63228026216531) (lf 8043744281021662281772) (lf 63228026216531) (lf 63228026216531)) (node (lf 13429788193594314408036) (lf 108864469516324) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5435957257) (lf 3441021) (lf 7969660049559096819724) (lf 5435957257)) (node (lf 4362444817) (lf 8855274904083629555728) (lf 8560280145480326545468) (lf 4362444817)) (node (lf 8117540287063797563540) (lf 1080981565829988416) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549875) (lf 122606955659306) (lf 16980549875) (lf 16980549875))) (node (node (lf 1777813) (lf 95662008287272) (lf 9002857866071852417044) (lf 1777813)) (node (lf 12685107373) (lf 837755300651417628) (lf 8560280153176907939914) (lf 12685107373)) (node (lf 68725987057749) (lf 107764958093380) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 990899682979577924) (lf 974943) (lf 974943))) (node (node (lf 1237135) (lf 138549404860470) (lf 909830483788398628) (lf 1237135)) (node (lf 7047159889) (lf 113254932676648) (lf 7047159889) (lf 7047159889)) (node (lf 1990891) (lf 972854491702034444) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 972892981051457618) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 1098997069152944216) (lf 77978150488493595035746308)) (node (lf 319523) (lf 117660831105088) (lf 111056043720740) (lf 319523)) (node (lf 15772377291) (lf 117655797940264) (lf 15772377291) (lf 15772377291)) (node (lf 1892455) (lf 860285395295158292) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 3277149) (lf 8117414143935113560072) (lf 13624270987)) (node (lf 3020201997) (lf 6420169578360718196752) (lf 990885383758381098) (lf 3020201997)) (node (lf 1744981) (lf 963865983540789294) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 127558314950692) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013723795) (lf 878297594512916496) (lf 882782498147827724) (lf 12013723795)) (node (lf 1548467) (lf 954842293893496848) (lf 1044942872669454404) (lf 1548467)) (node (lf 9076798002144061571222) (lf 8265123242996786741326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466164312) (lf 122607492530226) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8043618171440365453450) (lf 94568939175980) (lf 945837291111841812) (lf 8043618171440365453450)) (node (lf 581699) (lf 963856090218020892) (lf 9002984000946279481426) (lf 581699)) (node (lf 16980353237) (lf 1004411577682149384) (lf 16980353237) (lf 16980353237)) (node (lf 8658067553) (lf 1004421477447696454) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3522881) (lf 134153237332076) (lf 1089541)) (node (lf 56628540203047) (lf 1080977171206242382) (lf 127550597431332) (lf 56628540203047)) (node (lf 61028331806795) (lf 8043564137036567134252) (lf 61028331806795) (lf 61028331806795)) (node (lf 1908841) (lf 945837291984273428) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 3211625) (lf 891787500258377736) (lf 86321394720901)) (node (lf 1433647) (lf 981863889644093456) (lf 9003056040948131495986) (lf 1433647)) (node (lf 64327403610133) (lf 9298239972726016966702) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663541480) (lf 1004413778718703654) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14295408787) (lf 1008913528579162128) (lf 846758097832935444) (lf 14295408787)) (node (lf 11437512784544503480342) (lf 783712100156768284) (lf 7748542346939895201862) (lf 11437512784544503480342)) (node (lf 15101272279) (lf 8855446078252865290324) (lf 15101272279) (lf 15101272279)) (node (lf 2072701) (lf 909832140706365500) (lf 2072701) (lf 2072701))) (node (node (lf 103914654638221) (lf 1135001675037114412) (lf 990873289130475540) (lf 103914654638221)) (node (lf 6912925767) (lf 927836086473162792) (lf 6912925767) (lf 6912925767)) (node (lf 106389051217826615441096736) (lf 74774039224328) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3252619) (lf 972888583004946506) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 3244363) (lf 8117233999950018412552) (lf 13221666949)) (node (lf 7046766629) (lf 116561319755860) (lf 7969885243834116915238) (lf 7046766629)) (node (lf 5436465169) (lf 981879282807078956) (lf 5436465169) (lf 5436465169)) (node (lf 8255283307) (lf 105014500835364) (lf 8255283307) (lf 8255283307))) (node (node (lf 11745239183) (lf 3375481) (lf 8560262102494514708488) (lf 11745239183)) (node (lf 4362461229) (lf 6862972500923845558288) (lf 945859281344397372) (lf 4362461229)) (node (lf 134704470319253) (lf 9298140900131284402234) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 1098983323579875366) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 963859940924637212) (lf 7231889370199221420052) (lf 1237127)) (node (lf 1548349) (lf 6862972507520915324956) (lf 9003002008747719229510) (lf 1548349)) (node (lf 9224371956933029675210) (lf 1008926171352268890) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104664395965) (lf 909834889686761540) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 188431) (lf 1135014320159031342) (lf 93463857414180) (lf 188431)) (node (lf 5973352519) (lf 95665565057064) (lf 5973352519) (lf 5973352519)) (node (lf 942183) (lf 882782499154460684) (lf 942183) (lf 942183)) (node (lf 3227925) (lf 122610042732624) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3293523) (lf 747672310303211528) (lf 1122313)) (node (lf 6862972516324592599178) (lf 119859854639194) (lf 846770193803214890) (lf 6862972516324592599178)) (node (lf 102158438002440724053245970) (lf 8265123224305089069100) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13429788191944845590572) (lf 111057050353700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 720655664502898824) (lf 3383707) (lf 882782497342259212) (lf 720655664502898824)) (node (lf 7583834153) (lf 963849490866372624) (lf 1098981670956924988) (lf 7583834153)) (node (lf 9003002018649834291348) (lf 1135026961187029056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549845) (lf 990896932791222314) (lf 16980549845) (lf 16980549845))) (node (node (lf 1777801) (lf 10939269160) (lf 7748515297854340235284) (lf 1777801)) (node (lf 139100906021037) (lf 1008892084880932892) (lf 990907372917112912) (lf 139100906021037)) (node (lf 12839492374438441861204) (lf 120959097626716) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2105583) (lf 1044957722250641476) (lf 2105583) (lf 2105583))) (node (node (lf 1826959) (lf 927843788759089210) (lf 990895278289027108) (lf 1826959)) (node (lf 12101532535098593296452) (lf 123151745286184) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 8929278100447367282850) (lf 1044912086343999500) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1004423677276291154) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1044956066809110620) (lf 1335429)) (node (lf 1400995) (lf 131954482479168) (lf 118753162035236) (lf 1400995)) (node (lf 14832722117) (lf 1080987063388209192) (lf 14832722117) (lf 14832722117)) (node (lf 7047274535) (lf 882810540257738772) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3375457) (lf 7305793433487435923464) (lf 1155085)) (node (lf 7315234829) (lf 8043483056850111528976) (lf 7969876243231931924530) (lf 7315234829)) (node (lf 48933972369429) (lf 95665565204526) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 134153237332004) (lf 1974385) (lf 1974385))) (node (node (lf 14161436819) (lf 878304191582781456) (lf 909804095912099852) (lf 14161436819)) (node (lf 16443220147) (lf 8855401004873196158992) (lf 8117513256112264724548) (lf 16443220147)) (node (lf 53332287348821) (lf 1008919574282502222) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615707) (lf 972875382422962226) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 107213926957100) (lf 81371108868116) (lf 51129237020685)) (node (lf 1630403) (lf 981870488727535644) (lf 8560280160873489334360) (lf 1630403)) (node (lf 1826911) (lf 122604673957896) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 1044943972181205062) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 6936606350433440595976) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 1135020366734786638) (lf 7231925408891845099558) (lf 88859811120682653817520134)) (node (lf 100949364644900102929465358) (lf 9297942734051098345516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528037642281) (lf 1004421474092253204) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10537279629) (lf 3309933) (lf 909801898767892488) (lf 10537279629)) (node (lf 25841409253391) (lf 1134986279256391696) (lf 882808886426894396) (lf 25841409253391)) (node (lf 64327135043605) (lf 1008926169741606966) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 945860936248999974) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286293) (lf 1134996725959720976) (lf 945837291111481364) (lf 1286293)) (node (lf 94905178124558541550665754) (lf 981870486713860124) (lf 990900775847329862) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 9298239993616737894484) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558109) (lf 972880879981101116) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6936696433977169445004) (lf 95668450885678) (lf 1098959680724369428) (lf 6936696433977169445004)) (node (lf 127008023109831) (lf 1008900880973791272) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345474265) (lf 1099000913752653832) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 1004423676739420234) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 765686706262540296) (lf 4764803079)) (node (lf 1400875) (lf 1008923977362178134) (lf 990883183661285414) (lf 1400875)) (node (lf 7584096337) (lf 1135001672419377196) (lf 7584096337) (lf 7584096337)) (node (lf 7181262891) (lf 122606955348004) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745222791) (lf 3473785) (lf 990866692060708872) (lf 11745222791)) (node (lf 3154452497) (lf 7895990169053459496976) (lf 103361341423676) (lf 3154452497)) (node (lf 134704738771141) (lf 1008919572671742016) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867109) (lf 882810541734133802) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659209) (lf 1008913529384468508) (lf 9002812830075578630164) (lf 10134659209)) (node (lf 33539064438813) (lf 783712105122873372) (lf 945866977925791818) (lf 33539064438813)) (node (lf 9224371956382669815962) (lf 1135026961187274842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606779068) (lf 107758515519556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319063) (lf 113260637044790) (lf 1098971775351734308) (lf 1319063)) (node (lf 5973270537) (lf 131948911968296) (lf 5973270537) (lf 5973270537)) (node (lf 1925349) (lf 909832137485139980) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 127550328922192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9731907717) (lf 3408215) (lf 747672312182259720) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 1080987068958376032) (lf 9002893906963499352106) (lf 8633913991695749628042)) (node (lf 133605092925651) (lf 1008900882584829996) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 14965932068) (lf 7584211023) (lf 7584211023))) (node (node (lf 87970662170760) (lf 3539327) (lf 1044912086343516172) (lf 87970662170760)) (node (lf 11216124825265393434640) (lf 79172890787856) (lf 8117459212916736180292) (lf 11216124825265393434640)) (node (lf 103367511432038939215151174) (lf 131949449314368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147507) (lf 1044928579018416170) (lf 8121147507) (lf 8121147507))) (node (node (lf 3959660571) (lf 117660831105064) (lf 882786898073387028) (lf 3959660571)) (node (lf 139100905906333) (lf 7896134290838605381660) (lf 990910671452045392) (lf 139100905906333)) (node (lf 12839492374438441811996) (lf 1004384089891045384) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2056431) (lf 1098986074036666436) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 963872585778118714) (lf 891820483057057828) (lf 4362346525)) (node (lf 1663051) (lf 981897974504865832) (lf 1663051) (lf 1663051)) (node (lf 7047258181) (lf 122604942622732) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 122609640243282) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 990910671653404760) (lf 155653)) (node (lf 1319069) (lf 1080966176089964602) (lf 107759387836452) (lf 1319069)) (node (lf 12175256455500754599946) (lf 1008922871206674472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7852564549) (lf 81370236092436) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3391835) (lf 9002812823478508863496) (lf 2885902347)) (node (lf 7315234859) (lf 131949449314339) (lf 9002920928561263624234) (lf 7315234859)) (node (lf 120410953375891) (lf 954858784151748654) (lf 120410953375891) (lf 120410953375891)) (node (lf 7449731119) (lf 118753631862820) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 13087211555) (lf 765688909715030028) (lf 5570207763)) (node (lf 11289920815357227327522) (lf 8855364976076177129488) (lf 7748542345840383574084) (lf 11289920815357227327522)) (node (lf 119311441748119) (lf 8855392031758801862734) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1099000916034355242) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550643867) (lf 131948912074792) (lf 8117459186528457113620) (lf 12550643867)) (node (lf 516151) (lf 9298086840443081441308) (lf 120953527566416) (lf 516151)) (node (lf 121510733455517) (lf 747672311309844488) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 1004413780866187334) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597575) (lf 3244349) (lf 1098999263142862940) (lf 1597575)) (node (lf 10773348921001831055364) (lf 954876383787122766) (lf 972892974139195428) (lf 10773348921001831055364)) (node (lf 120959836651660) (lf 138546787581992) (lf 120959836651660) (lf 120959836651660)) (node (lf 15638257863) (lf 1004411578487455764) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887652997285959254020) (lf 3514795) (lf 882780301003620360) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 783705503087001616) (lf 97863783284786) (lf 103915460059277)) (node (lf 46734814781461) (lf 9298113871936450363438) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194641) (lf 1004400584578973734) (lf 7584194641) (lf 7584194641))) (node (node (lf 10182981046450943836164) (lf 954852740864573456) (lf 76973062357004) (lf 10182981046450943836164)) (node (lf 16443220117) (lf 9298140877041540218896) (lf 972885278900027460) (lf 16443220117)) (node (lf 8120901719) (lf 8265105231896812109908) (lf 8120901719) (lf 8120901719)) (node (lf 16980599003) (lf 105015306715186) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 981891932693938220) (lf 945837292856688660) (lf 85837127663781805736280084)) (node (lf 15369674949) (lf 1080949680529866780) (lf 1098997064119713880) (lf 15369674949)) (node (lf 1843423) (lf 1004421473286946824) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 1098987168514957382) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630683653) (lf 3227975) (lf 666607514057605128) (lf 4630683653)) (node (lf 2751782949) (lf 981901280086278228) (lf 846767996659007526) (lf 2751782949)) (node (lf 1071978770998051014) (lf 7822257251347178405932) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 131957033582820) (lf 1044957719029415956) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 1044909887320621064) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 7895981161854204739600) (lf 7969885255928744820796) (lf 131403384938639)) (node (lf 134704738771155) (lf 1080966172667019322) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 990896932522786854) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537312389) (lf 107212853133340) (lf 6936723450620822208532) (lf 10537312389)) (node (lf 138001394393259) (lf 6420241642551826022428) (lf 9002956972751445442630) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 9298140915524447191126) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 105015977803836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 954870335063883822) (lf 972868784883023908) (lf 270359)) (node (lf 1035941177349128326) (lf 837765192095219752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445746397716005191840) (lf 860278797688422412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 1098989372571549770) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355786375) (lf 3260753) (lf 972852292208590856) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 1135024764781297750) (lf 8117540261217354580006) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 8855392013067104190508) (lf 1728595) (lf 1728595)) (node (lf 68727060930667) (lf 107764957872164) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1140957193) (lf 3375485) (lf 6936642381429482881036) (lf 1140957193)) (node (lf 4362444841) (lf 79169132609552) (lf 8560262131081817030716) (lf 4362444841)) (node (lf 134705007206549) (lf 116556286296128) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087124272316500) (lf 909832139498405930) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14563942549) (lf 94568939094056) (lf 7969840197942238478356) (lf 14563942549)) (node (lf 68723570745373) (lf 7822257242551085383708) (lf 8117513259410799607882) (lf 68723570745373)) (node (lf 68725718605909) (lf 105012756471820) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 972885284470063172) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 123158389325878) (lf 1098976173398310948) (lf 1269903)) (node (lf 7047159877) (lf 1080966172666970152) (lf 7047159877) (lf 7047159877)) (node (lf 1990887) (lf 945832893937762316) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 134148203872319) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 118760074477656) (lf 155659)) (node (lf 1843361) (lf 1135014320964337722) (lf 1044943972181000228) (lf 1843361)) (node (lf 14698537163) (lf 981902372551442472) (lf 14698537163) (lf 14698537163)) (node (lf 15638241477) (lf 1004393986301149204) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3178845) (lf 846751502105542664) (lf 11476770955)) (node (lf 59927477723179) (lf 138551552344184) (lf 1098971775352045610) (lf 59927477723179)) (node (lf 8929188018558074372242) (lf 9297996778346138517550) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194287) (lf 122610311200804) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403094675) (lf 107212047712272) (lf 7969840193544191967244) (lf 10403094675)) (node (lf 16308986035) (lf 8043735258429244735504) (lf 9002920942854914785348) (lf 16308986035)) (node (lf 118211661586583) (lf 8855401038958056620110) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 1004411580500721714) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 138551552344104) (lf 7748542319452104507412) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 9298113862040845713436) (lf 134148204101712) (lf 11806492703664705601568)) (node (lf 15101305045) (lf 882780300131205128) (lf 15101305045) (lf 15101305045)) (node (lf 2105473) (lf 945864779774967878) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335443) (lf 3408193) (lf 127558314983528) (lf 1335443)) (node (lf 30239321546759) (lf 981897981551394894) (lf 1098997064119549988) (lf 30239321546759)) (node (lf 14765555852) (lf 7600842279266732589100) (lf 14765555852) (lf 14765555852)) (node (lf 16577781959) (lf 81370236452884) (lf 16577781959) (lf 16577781959))) (node (node (lf 9731940491) (lf 3260771) (lf 7969885227341442498568) (lf 9731940491)) (node (lf 103365704237196) (lf 927820693310341136) (lf 8560262125584258891826) (lf 103365704237196)) (node (lf 51133264076821) (lf 8855446057362144362542) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663541480) (lf 1004410480183771174) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1243039678521843716) (lf 981874338628845584) (lf 972854492574449676) (lf 1243039678521843716)) (node (lf 11437260579116744491030) (lf 1080943083460100112) (lf 9003056050843736145988) (lf 11437260579116744491030)) (node (lf 8120967257) (lf 8855419056655101018196) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 882810542942093372) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 1080971124496269356) (lf 972858890620960788) (lf 103914386186381)) (node (lf 1630279) (lf 94561624227880) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 1044940126038065160) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 122609103142986) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 666607517010395144) (lf 13221568645)) (node (lf 7046766631) (lf 1080980469741125716) (lf 8560172046994641551398) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 927836086473326636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16108036324) (lf 1098983322371915796) (lf 16108036324) (lf 16108036324))) (node (node (lf 5301985295) (lf 3309941) (lf 8560235080896750436360) (lf 5301985295)) (node (lf 1071961176664227982) (lf 774698308798349328) (lf 8117477222917199183932) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 8043744288718243676218) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577880275) (lf 105014501408806) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 7748380189865518874644) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 8264916049926136627228) (lf 9002983994349209714758) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1080981566367072342) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 1098981670956818492) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 1008913530592428078) (lf 1098969576328445988) (lf 221207)) (node (lf 5973270597) (lf 963865983540641832) (lf 5973270597) (lf 5973270597)) (node (lf 876645) (lf 860285394758287372) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 122609640030288) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 1098953083654012936) (lf 13355901063)) (node (lf 96218878664843) (lf 1080983768276009050) (lf 8560280133385698639910) (lf 96218878664843)) (node (lf 50033618214931) (lf 8265105209906579554348) (lf 50033618214931) (lf 50033618214931)) (node (lf 110016824881924623630630956) (lf 108858027065380) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 9002677717688710758412) (lf 82209907356971112272592904)) (node (lf 7583834157) (lf 9297996761853464100880) (lf 990895279363031100) (lf 7583834157)) (node (lf 9003002018649834406036) (lf 117655797940288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 945860936517435434) (lf 16443662549) (lf 16443662549))) (node (node (lf 1319049) (lf 107214061027368) (lf 7305793440084505690132) (lf 1319049)) (node (lf 12685107357) (lf 9297996768450533867548) (lf 990902975944425546) (lf 12685107357)) (node (lf 53332555767837) (lf 115461539487826) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 990899676537126980) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564823) (lf 138551552344118) (lf 103359462211620) (lf 1564823)) (node (lf 5973352457) (lf 116553870213160) (lf 5973352457) (lf 5973352457)) (node (lf 1925315) (lf 1004421473555382284) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 972892974609006674) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 1098997064119607384) (lf 1106053)) (node (lf 352291) (lf 119859854393408) (lf 111057922768932) (lf 352291)) (node (lf 14698504331) (lf 1008926169741606952) (lf 14698504331) (lf 14698504331)) (node (lf 7449944167) (lf 1004400583371014164) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 3293533) (lf 8560136001704948105224) (lf 11476885643)) (node (lf 7315234853) (lf 6862891436130552741904) (lf 9003001993354556440618) (lf 7315234853)) (node (lf 51133264076883) (lf 981880382318706734) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 12818677796) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 89619861782544) (lf 882782500026875916) (lf 14161207443)) (node (lf 1466517) (lf 9298113855443775946768) (lf 107759387934788) (lf 1466517)) (node (lf 9076798002144061472918) (lf 981897976518230094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13872528070710259417176) (lf 945860937054306354) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 1286173) (lf 94562295316515) (lf 972858889278717972) (lf 1286173)) (node (lf 614467) (lf 9298122869240100470812) (lf 9003002015344788996178) (lf 614467)) (node (lf 14832803997) (lf 909801897895477256) (lf 14832803997) (lf 14832803997)) (node (lf 8658067521) (lf 990900776048754758) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3547567) (lf 134148204101727) (lf 872488965)) (node (lf 56628540137479) (lf 1080977173353726030) (lf 1099005860212703268) (lf 56628540137479)) (node (lf 61028197556295) (lf 8264925065921484406828) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121032807) (lf 1004418175557320724) (lf 8121032807) (lf 8121032807))) (node (node (lf 95117487743109) (lf 3178861) (lf 9002902895471056437256) (lf 95117487743109)) (node (lf 3154468903) (lf 1008885487810969616) (lf 1098976173398786098) (lf 3154468903)) (node (lf 64327672045637) (lf 102258876825654) (lf 64327672045637) (lf 64327672045637)) (node (lf 17181843688) (lf 105014501179430) (lf 17181843688) (lf 17181843688))) (node (node (lf 10537312403) (lf 1080953530431176720) (lf 882786895388770324) (lf 10537312403)) (node (lf 1531963) (lf 837755296490520604) (lf 9002920943954426413126) (lf 1531963)) (node (lf 15101272277) (lf 1008922872817385556) (lf 15101272277) (lf 15101272277)) (node (lf 68727732084845) (lf 103360469008444) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 1135014320024813612) (lf 9003001981259928535060) (lf 103914386137229)) (node (lf 5839052807) (lf 954857684640038952) (lf 5839052807) (lf 5839052807)) (node (lf 106390194929471084095537184) (lf 122604674187272) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260675) (lf 972888576562495562) (lf 3260675) (lf 3260675)))) (node (node (node (lf 882786900221427845) (lf 3260747) (lf 8559955857719852957704) (lf 882786900221427845)) (node (lf 57727112224777) (lf 1135023667417153620) (lf 8560181054193896308774) (lf 57727112224777)) (node (lf 62128917192783) (lf 1008900880973955116) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315742795) (lf 122606686879780) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892722831) (lf 3408249) (lf 972852293551194120) (lf 13892722831)) (node (lf 3154485265) (lf 783705504295010320) (lf 972880879511273532) (lf 3154485265)) (node (lf 121510599237829) (lf 9298167921729048674362) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 1099000915765919782) (lf 2007157) (lf 2007157))) (node (node (lf 1761431) (lf 963877533110681628) (lf 765693305882492948) (lf 1761431)) (node (lf 35738222026797) (lf 783712101364776988) (lf 1044943972449714246) (lf 35738222026797)) (node (lf 8191345281055680184474) (lf 9298167939321234718810) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 909834883244310596) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778263) (lf 102265520603190) (lf 972870983906312228) (lf 778263)) (node (lf 7047094343) (lf 1135002771930857512) (lf 7047094343) (lf 7047094343)) (node (lf 942187) (lf 1004410478438940684) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 120952655151184) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2751602697) (lf 3342675) (lf 7969741112153366380552) (lf 2751602697)) (node (lf 8633913991695816810658) (lf 1135026963804553306) (lf 7969840210036866383914) (lf 8633913991695816810658)) (node (lf 102158438020455122562727954) (lf 8855419034664868462636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13429788193594314358828) (lf 122609103093796) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 720655664502898824) (lf 3408255) (lf 891789696731217932) (lf 720655664502898824)) (node (lf 7583637521) (lf 981863889644290064) (lf 891820483728162884) (lf 7583637521)) (node (lf 1761367) (lf 1080987063388209216) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 990885382885965866) (lf 16443547861) (lf 16443547861))) (node (node (lf 972865490509791368) (lf 4496818216) (lf 7969876226739257507860) (lf 972865490509791368)) (node (lf 12684992669) (lf 1080949679992602652) (lf 1044950569250865232) (lf 12684992669)) (node (lf 12839366271999406669852) (lf 630578720997998600) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2105567) (lf 107764958199876) (lf 2105567) (lf 2105567))) (node (node (lf 8191210140627507527822) (lf 927848738104918074) (lf 1044938474622779428) (lf 8191210140627507527822)) (node (lf 12101532535097922191368) (lf 131948912050216) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1876069) (lf 1044957718492545036) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1044950569250971730) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1044957723861254236) (lf 1597573)) (node (lf 1466531) (lf 13087211584) (lf 120952453726244) (lf 1466531)) (node (lf 13624713357) (lf 123153356161064) (lf 13624713357) (lf 13624713357)) (node (lf 7986798663) (lf 882786897200971796) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 3408225) (lf 882780299124572168) (lf 24740957921293)) (node (lf 33538124849165) (lf 8264843985735028801552) (lf 9002893911361545863218) (lf 33538124849165)) (node (lf 51132995625029) (lf 1135002771931004974) (lf 51132995625029) (lf 51132995625029)) (node (lf 7584211049) (lf 134148203995172) (lf 7584211049) (lf 7584211049))) (node (node (lf 7748434236364146507923) (lf 89619861864464) (lf 945832893065330700) (lf 7748434236364146507923)) (node (lf 16443138197) (lf 963849493148254224) (lf 8560235113882099269700) (lf 16443138197)) (node (lf 5973401685) (lf 9298167932724164952142) (lf 5973401685) (lf 5973401685)) (node (lf 8389615675) (lf 1004421476105519154) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 954857689941966892) (lf 1098959680724140052) (lf 51131384569877)) (node (lf 1663171) (lf 9298140883638609985564) (lf 990910672525819992) (lf 1663171)) (node (lf 794719) (lf 945830694914506760) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 1044957722384859206) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7305541231908302716936) (lf 1409392645)) (node (lf 95668720124038) (lf 1135020368882270286) (lf 9002812839971183280166) (lf 95668720124038)) (node (lf 100949364644900102929432590) (lf 94562295398444) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584161833) (lf 990896931314827284) (lf 7584161833) (lf 7584161833))) (node (node (lf 11611021453) (lf 3342701) (lf 9002920909869565952008) (lf 11611021453)) (node (lf 61026049810471) (lf 6420241635954756255760) (lf 8560172059089269456956) (lf 61026049810471)) (node (lf 102762974726248130400632900) (lf 123153356161078) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1004418176765280294) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295474325) (lf 1135014318145765392) (lf 972858889278357524) (lf 14295474325)) (node (lf 94905178124558541550600218) (lf 1008892084880736284) (lf 1044943972181082182) (lf 94905178124558541550600218)) (node (lf 67626072694859) (lf 1135023662652391508) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889492541) (lf 1004421476776607804) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8117288054694580748428) (lf 95662008434734) (lf 846767993437601828) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 1080958476085461032) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890961569) (lf 860268902083624972) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 1044946171204460618) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3440975) (lf 846751500763168776) (lf 4765048839)) (node (lf 32438747504683) (lf 1080981569252753494) (lf 1044926379995037734) (lf 32438747504683)) (node (lf 6510223377) (lf 8265069181109560524844) (lf 6510223377) (lf 6510223377)) (node (lf 16040943787) (lf 105015306240036) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3506553) (lf 9003001974662858768392) (lf 13892706439)) (node (lf 7583686697) (lf 8264925050528321617936) (lf 1098981670956695612) (lf 7583686697)) (node (lf 119311307415701) (lf 1080977167783411776) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 882798991828877354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14563860629) (lf 1080971123422527516) (lf 7231970434992514236436) (lf 14563860629)) (node (lf 68723570860061) (lf 85766202376220) (lf 972888576092667978) (lf 68723570860061)) (node (lf 1810525) (lf 1080987063925211232) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 122608700489796) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319055) (lf 113262784528438) (lf 891810587452260388) (lf 1319055)) (node (lf 7047012361) (lf 102258876825640) (lf 7047012361) (lf 7047012361)) (node (lf 1990885) (lf 909804096918732812) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 127558314950736) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3424599) (lf 765686708812726280) (lf 79174032212100)) (node (lf 1417261) (lf 123156242038880) (lf 891806190077001770) (lf 1417261)) (node (lf 118211795902611) (lf 9298167914032467279916) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 115461539381284) (lf 7584210991) (lf 7584210991))) (node (node (lf 87970662154376) (lf 13086752803) (lf 76973061996556) (lf 87970662154376)) (node (lf 11216124835160998084624) (lf 1134986279256588304) (lf 8560181070686570725444) (lf 11216124835160998084624)) (node (lf 103366625961301253300994070) (lf 1135039055815114816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147495) (lf 1044957720505810986) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 119859854393384) (lf 9002893894868871446548) (lf 6107144219)) (node (lf 1135011022429847708) (lf 8043708243428550230044) (lf 1044953867785797712) (lf 1135011022429847708)) (node (lf 123709890978005) (lf 105012487553032) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 1098986069003329604) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 963877535123947578) (lf 107757508788260) (lf 6509830173)) (node (lf 58829979639883) (lf 1008919572671741992) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047258149) (lf 1098983321835044876) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 1098993770618060882) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 1004423677678944344) (lf 286725)) (node (lf 10805813393) (lf 1080971125435793466) (lf 1098986069003108388) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1080980466318344232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852564517) (lf 122605478903828) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3440987) (lf 7231970428395444469768) (lf 5033517067)) (node (lf 33538124898341) (lf 131954482544752) (lf 972870983906623530) (lf 33538124898341)) (node (lf 133605092909203) (lf 837765192497971246) (lf 133605092909203) (lf 133605092909203)) (node (lf 16175194347) (lf 122610042732580) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570256915) (lf 138551552344099) (lf 801717704855011340) (lf 5570256915)) (node (lf 11289920813158002606098) (lf 927820696129224720) (lf 7969903274725300846660) (lf 11289920813158002606098)) (node (lf 135804250415303) (lf 954876378753957966) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 882810542271004722) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698127515) (lf 131954482479144) (lf 891794097328144404) (lf 14698127515)) (node (lf 516143) (lf 8043735265026314502172) (lf 1098999263142838352) (lf 516143)) (node (lf 16980353243) (lf 1004393985495842824) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 108864469598278) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3277117) (lf 1099000919389798492) (lf 1204363)) (node (lf 10773348923200854310916) (lf 963883580894396494) (lf 990910671452045348) (lf 10773348923200854310916)) (node (lf 13557596300) (lf 783720896786710572) (lf 13557596300) (lf 13557596300)) (node (lf 15638257831) (lf 909832138022010900) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652997286160605188) (lf 3539297) (lf 9002893888271801679880) (lf 9887652997286160605188)) (node (lf 103365704237196) (lf 79168461406224) (lf 1098976173398556722) (lf 103365704237196)) (node (lf 64327135158293) (lf 8265105211006091182126) (lf 64327135158293) (lf 64327135158293)) (node (lf 7584161873) (lf 860290894061338662) (lf 7584161873) (lf 7584161873))) (node (node (lf 1243039678521843730) (lf 954870333050617872) (lf 1098955282677628940) (lf 1243039678521843730)) (node (lf 134153036513428) (lf 8855446040869469945872) (lf 9002983993249698086980) (lf 134153036513428)) (node (lf 6510288981) (lf 8855401042256591503444) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 122607492759602) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 1008900885470511148) (lf 9002956945263654748180) (lf 85837127663781805736280076)) (node (lf 14295801989) (lf 9298239962830412316700) (lf 1044956067077619804) (lf 14295801989)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 1099000917913403462) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3375433) (lf 6936642379230459625480) (lf 4630814725)) (node (lf 22542605918217) (lf 1008922875703066708) (lf 882796791798988838) (lf 22542605918217)) (node (lf 999912930287337614) (lf 8855274919476792344620) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 131957033582820) (lf 105013293449236) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 3178869) (lf 74774039101448) (lf 1171471)) (node (lf 855780147877691534) (lf 8043555114444149587984) (lf 891816087560699964) (lf 855780147877691534)) (node (lf 119311307530389) (lf 102262634971194) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846332147) (lf 1004423674323501094) (lf 16846332147) (lf 16846332147))) (node (node (lf 14295474325) (lf 837759151358033948) (lf 7231871355800711905300) (lf 14295474325)) (node (lf 102816351084699) (lf 6862963500321660567580) (lf 8117540278809540624454) (lf 102816351084699)) (node (lf 121510733439179) (lf 8855446079352376918102) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 103361341546556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 963877534318641198) (lf 990883183660941348) (lf 270351)) (node (lf 1035945575395639430) (lf 95661806960680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564941984) (lf 1004393985764278284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3244301) (lf 1098989367538212938) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3293521) (lf 990866690986508296) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 8560262118987189125158) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 954857687056285740) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727060930661) (lf 107758515421220) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361882121) (lf 3391869) (lf 7305577262904345001996) (lf 44531361882121)) (node (lf 3020234769) (lf 1008885487811084304) (lf 972880880853516348) (lf 3020234769)) (node (lf 134704470204565) (lf 981902372551442496) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 105014769614890) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220745) (lf 95660598951971) (lf 8560136008302017871892) (lf 1220745)) (node (lf 11658900736126696767532) (lf 8264979100320919928860) (lf 972888577434910794) (lf 11658900736126696767532)) (node (lf 51133398294557) (lf 105013293342740) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 972885278027612228) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 131954482479158) (lf 882808885621522468) (lf 1564827)) (node (lf 5973254153) (lf 102262634922024) (lf 5973254153) (lf 5973254153)) (node (lf 1892547) (lf 1004418175020449804) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 134148203995216) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 286731) (lf 3195187) (lf 118754504335448) (lf 286731)) (node (lf 15100813457) (lf 113262784528448) (lf 108858899480612) (lf 15100813457)) (node (lf 15772278987) (lf 1008923970718318632) (lf 15772278987) (lf 15772278987)) (node (lf 16443547845) (lf 860280997248581652) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624254603) (lf 3195229) (lf 7748479262460251439112) (lf 13624254603)) (node (lf 59926403964941) (lf 702640709391581200) (lf 8117540263416377835562) (lf 59926403964941)) (node (lf 8929206032956583854226) (lf 927837185984954414) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040943823) (lf 127556167467044) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013707411) (lf 783715955024183312) (lf 8560136003903971360780) (lf 12013707411)) (node (lf 133603213598867) (lf 8265096187314162008080) (lf 945863679390908484) (lf 133603213598867)) (node (lf 9076798002144061571270) (lf 963883578008715342) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872528070710259515496) (lf 105015306485810) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14698111115) (lf 783720904101576748) (lf 7969903248337021779988) (lf 14698111115)) (node (lf 1597507) (lf 8043744272225569259548) (lf 8117540285406610391122) (lf 1597507)) (node (lf 16980386013) (lf 1004410478170505224) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 1004418178912763974) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3440961) (lf 1099005860212703327) (lf 1597587)) (node (lf 56628540153895) (lf 1008919577168183374) (lf 1044956066809085988) (lf 56628540153895)) (node (lf 1695823) (lf 7822203208151649861676) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 122605479264276) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537246859) (lf 3309923) (lf 8117459179931387346952) (lf 10537246859)) (node (lf 103365704237196) (lf 954842291477217296) (lf 9002983983354093436978) (lf 103365704237196)) (node (lf 64327403610181) (lf 1008901982096457774) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175186152) (lf 1004411579695415334) (lf 16175186152) (lf 16175186152))) (node (node (lf 10537312403) (lf 981891930814890000) (lf 9002983962463372509196) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 9298239956233342550032) (lf 1098986069003436100) (lf 11437512784544503578662)) (node (lf 123709622509781) (lf 981901275053113428) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846119099) (lf 882808887433527356) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230797) (lf 94568939716652) (lf 9002983966861419020308) (lf 121506572230797)) (node (lf 5839118407) (lf 837764092583575592) (lf 5839118407) (lf 5839118407)) (node (lf 53332555800657) (lf 1044909887320743944) (lf 53332555800657) (lf 53332555800657)) (node (lf 3219847) (lf 945866978798223434) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 7748299118475156291592) (lf 10000375941)) (node (lf 57727112241161) (lf 1080980471888609364) (lf 9002893904764476096550) (lf 57727112241161)) (node (lf 6510223439) (lf 954857684640202796) (lf 6510223439) (lf 6510223439)) (node (lf 1925227) (lf 1098959680724262932) (lf 1925227) (lf 1925227))) (node (node (lf 9731956875) (lf 3342709) (lf 945830695786921992) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 8560199080687033729084) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 8265105217603160948794) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 91266713640998) (lf 16846315731) (lf 16846315731))) (node (node (lf 10256777044238822162438) (lf 954852741669879836) (lf 7969741118750436147220) (lf 10256777044238822162438)) (node (lf 9224227824150619963546) (lf 8855211860285916020764) (lf 8560280150977884684358) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 1135024762164019286) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 891820484734795844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 221199) (lf 1080971124630487086) (lf 846770192460890148) (lf 221199)) (node (lf 7047012421) (lf 1008901980485435432) (lf 7047012421) (lf 7047012421)) (node (lf 942181) (lf 860290892316508172) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 118760074313808) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 7231871349203642138632) (lf 13356032135)) (node (lf 102815948431499) (lf 1080983770423492698) (lf 990883184735125542) (lf 102815948431499)) (node (lf 102158438020456222141603906) (lf 8855401020266358947884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13429734148749317144620) (lf 122608834625572) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724190736521) (lf 3539325) (lf 765688905285795852) (lf 79724190736521)) (node (lf 7583670289) (lf 927820693310537744) (lf 9003002003250161090620) (lf 7583670289)) (node (lf 9002984002601856041108) (lf 1008926169741606976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 972882534281707562) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14563942537) (lf 13086670888) (lf 7453367392674450538516) (lf 14563942537)) (node (lf 16980091067) (lf 963856087936139292) (lf 9003002010946742485066) (lf 16980091067)) (node (lf 68725987057693) (lf 122610042732607) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 1004423676336767044) (lf 2105595) (lf 2105595))) (node (node (lf 1826967) (lf 102265520652346) (lf 945859281344233508) (lf 1826967)) (node (lf 7047094281) (lf 117653516058664) (lf 7047094281) (lf 7047094281)) (node (lf 1990851) (lf 1004423672578670604) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 1004421478253002834) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 1099000919121363032) (lf 1138821)) (node (lf 417827) (lf 123158389325888) (lf 1098989367538040868) (lf 417827)) (node (lf 129207314800843) (lf 1080983764853276712) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986815079) (lf 860290892853379092) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624369291) (lf 3342685) (lf 846751503984590856) (lf 13624369291)) (node (lf 4094009357) (lf 702640711002193936) (lf 1044928579286925354) (lf 4094009357)) (node (lf 48933972369477) (lf 1008901980485582894) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 7248535588) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013756563) (lf 107212047826960) (lf 891789697402585100) (lf 12013756563)) (node (lf 2007219) (lf 8043744265628499492880) (lf 1098986069003206724) (lf 2007219)) (node (lf 9076798001593970114710) (lf 9298140911126400680014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125199448) (lf 1004418177570586674) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 33537319477269) (lf 94568939257900) (lf 990873288056635412) (lf 33537319477269)) (node (lf 680003) (lf 8265123215508996046876) (lf 9003056058540317540434) (lf 680003)) (node (lf 16980353181) (lf 1004413776705437704) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 1004423676470984774) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 134155384815724) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 113260637388878) (lf 134148204101668) (lf 88859811120685952419553314)) (node (lf 61028197556239) (lf 8855220876281263800364) (lf 61028197556239) (lf 61028197556239)) (node (lf 7047274537) (lf 972882532805312532) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731940485) (lf 3244397) (lf 909801896888844296) (lf 9731940485)) (node (lf 7449468971) (lf 1080943082922639376) (lf 7305793462074738245692) (lf 7449468971)) (node (lf 51132995510293) (lf 131948912050230) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 91265841102886) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670547) (lf 1080971122617221136) (lf 891794094777729044) (lf 117108525670547)) (node (lf 33539064487979) (lf 85766202261532) (lf 945864778902536262) (lf 33539064487979)) (node (lf 123159866687700) (lf 9298167936022699835476) (lf 123159866687700) (lf 123159866687700)) (node (lf 68727732084829) (lf 945860937725395004) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121506572181645) (lf 107214061092910) (lf 1044916484659019796) (lf 121506572181645)) (node (lf 56630687948871) (lf 963864884028997672) (lf 56630687948871) (lf 56630687948871)) (node (lf 106390194929471084095471648) (lf 1098983321566609416) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 1004421477716131914) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3293515) (lf 9002677715489687502856) (lf 1105927)) (node (lf 7046766601) (lf 981902379597906006) (lf 9002902911963730853926) (lf 7046766601)) (node (lf 53331750412305) (lf 1080958476085624876) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315742763) (lf 105014769303588) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745222795) (lf 3424633) (lf 9002983960264349253640) (lf 11745222795)) (node (lf 7583686701) (lf 7600842263873569800208) (lf 990895278289190972) (lf 7583686701)) (node (lf 134705007239381) (lf 9298239979323086733370) (lf 134705007239381) (lf 134705007239381)) (node (lf 68727597867123) (lf 860285396771553322) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 981874339434151964) (lf 9002776801278559600660) (lf 14429642899)) (node (lf 35738222026781) (lf 7822203199355556839452) (lf 9003056051943247773766) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 1080983765390327898) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 1004413780731969604) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 86441664369572614215221262) (lf 107214866432054) (lf 1044928579017981988) (lf 86441664369572614215221262)) (node (lf 5436399625) (lf 4295409704) (lf 5436399625) (lf 5436399625)) (node (lf 106994141370981130044981282) (lf 891789698409218060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 122610311200848) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3424597) (lf 8117315064743311228936) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 1135026965952036954) (lf 846770195682263082) (lf 8633859947400709554314)) (node (lf 102158438020456222074355730) (lf 9298140892434703007788) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1957999) (lf 12818448420) (lf 1957999) (lf 1957999))) (node (node (lf 79724123619464) (lf 3441023) (lf 76971182948364) (lf 79724123619464)) (node (lf 7583834129) (lf 1008885487811166224) (lf 7748524331441874059332) (lf 7583834129)) (node (lf 48934106587207) (lf 123153356161088) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980628) (lf 1004423674591936554) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269787) (lf 13086752808) (lf 8117450179329202356244) (lf 1269787)) (node (lf 16980091053) (lf 85769960554524) (lf 115455969345616) (lf 16980091053)) (node (lf 12839492374438441861148) (lf 1004379691844468744) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 107759388057668) (lf 2105535) (lf 2105535))) (node (node (lf 1318945) (lf 954865386523361338) (lf 103361341259812) (lf 1318945)) (node (lf 12101532535098593296392) (lf 8053588008) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 7315726437) (lf 105012756578316) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 1044957723190165586) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 120953527591004) (lf 1138823)) (node (lf 10773096719422698307588) (lf 138549404860480) (lf 127550328799268) (lf 10773096719422698307588)) (node (lf 14832722061) (lf 1135030259721961512) (lf 14832722061) (lf 14832722061)) (node (lf 6912794663) (lf 1004410478975811604) (lf 6912794663) (lf 6912794663))) (node (node (lf 9887580933094851559428) (lf 3440993) (lf 7748515291257270468616) (lf 9887580933094851559428)) (node (lf 59927477723173) (lf 8855139796094808195088) (lf 9002902918560800620594) (lf 59927477723173)) (node (lf 64327672045651) (lf 8265069182209072152622) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129722695761) (lf 134155384815652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 107212047908880) (lf 972854491232206860) (lf 1220629)) (node (lf 1548437) (lf 8265123208911926280208) (lf 9002956971651933814852) (lf 1548437)) (node (lf 66526426882133) (lf 9298239990318203011150) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 1044940128856637490) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569869) (lf 954870334929666092) (lf 7969939277134040809492) (lf 51131384569869)) (node (lf 1728707) (lf 8855446047466539712540) (lf 9003002018643323879512) (lf 1728707)) (node (lf 778331) (lf 1004418174752014344) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 108864469827654) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 630578719991365640) (lf 2483134469)) (node (lf 126455515504802) (lf 963886879429279828) (lf 846767994779959334) (lf 126455515504802)) (node (lf 131405532717255) (lf 1008900880973873196) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121032745) (lf 990873288258060308) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537246853) (lf 3285391) (lf 945830694042075144) (lf 10537246853)) (node (lf 91277957943849737030778894) (lf 774698305040252944) (lf 882808888305942588) (lf 91277957943849737030778894)) (node (lf 102762089264516544363790356) (lf 954865381221597242) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986896947) (lf 972882534013272102) (lf 7986896947) (lf 7986896947))) (node (node (lf 1220741) (lf 107212853018652) (lf 1044916484390027284) (lf 1220741)) (node (lf 103916399648939) (lf 1080949679992406044) (lf 108858899562566) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 8265123247394833252438) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 990896933999181884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 107214061174830) (lf 882796790993436708) (lf 8117414157133615939732)) (node (lf 127007486173319) (lf 94566053412904) (lf 127007486173319) (lf 127007486173319)) (node (lf 141302345474209) (lf 666609717040283660) (lf 141302345474209) (lf 141302345474209)) (node (lf 3211529) (lf 1044957722653294666) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 882780298319003656) (lf 9597689991)) (node (lf 32438613270539) (lf 1080981571400237142) (lf 91266713518118) (lf 32438613270539)) (node (lf 7583965201) (lf 8855364991469339918380) (lf 7583965201) (lf 7583965201)) (node (lf 16846250187) (lf 122607492284452) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3539321) (lf 1044909887589253128) (lf 13892968591)) (node (lf 4362461201) (lf 8855220860888101011472) (lf 945859283089244220) (lf 4362461201)) (node (lf 134704738771093) (lf 963886874261880896) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306045013) (lf 1004410480452206634) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1237129) (lf 107212853674012) (lf 7305757411287486660628) (lf 1237129)) (node (lf 35738221912093) (lf 927827290380222492) (lf 990902974870585418) (lf 35738221912093)) (node (lf 53332555817045) (lf 9298240000213807661152) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609204125884) (lf 945863686705791044) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564833) (lf 116559171977270) (lf 97861903990820) (lf 1564833)) (node (lf 5973352517) (lf 927843783054671912) (lf 5973352517) (lf 5973352517)) (node (lf 1876163) (lf 1004413776973873164) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 12818677840) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3473751) (lf 765686710691774472) (lf 1138699)) (node (lf 3020251173) (lf 123158389522528) (lf 891806191956049962) (lf 3020251173)) (node (lf 133605361361107) (lf 1080958476622889004) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449960527) (lf 115455096930340) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 116561319460899) (lf 747674511205515276) (lf 1204243)) (node (lf 1466419) (lf 7822347307946563190800) (lf 891820485607211076) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 7896161339924160348238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 105014769844266) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107389979) (lf 123158389325864) (lf 891794095449096212) (lf 6107389979)) (node (lf 1564735) (lf 8265069172313467502620) (lf 118754504278096) (lf 1564735)) (node (lf 15101305051) (lf 74773166325768) (lf 15101305051) (lf 15101305051)) (node (lf 2056383) (lf 1099000917779185732) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 981886984287633466) (lf 945863679390810148) (lf 4362346513)) (node (lf 50033081278475) (lf 1080977167783411752) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852630117) (lf 1098955282677751820) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 1098993765584724050) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 1044953867785855064) (lf 548869)) (node (lf 15100813469) (lf 107214866939962) (lf 108857020432420) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 116556286296104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 6778560549) (lf 860278798225293332) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3490139) (lf 7305757404690416893960) (lf 9597722763)) (node (lf 24741897609229) (lf 1135039058432458864) (lf 990885382684540970) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 7822257252446690033710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194343) (lf 120959097602084) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 878287698908119056) (lf 9002812825677532119052) (lf 5570453523)) (node (lf 11289920815357025861650) (lf 9298086833846011674640) (lf 8117477227315245695044) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 8043744299713359953998) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 882803389875388466) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 10939727912) (lf 9002902902068126203924) (lf 12550627475)) (node (lf 1564859) (lf 8265096193911231774748) (lf 127550597431376) (lf 1564859)) (node (lf 14832853149) (lf 801715506838388744) (lf 14832853149) (lf 14832853149)) (node (lf 1827007) (lf 108858027147334) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1335435) (lf 3350935) (lf 127556167499880) (lf 1335435)) (node (lf 1368103) (lf 963883583041880142) (lf 1044953867785797668) (lf 1368103)) (node (lf 14765605004) (lf 6862972516317008347180) (lf 14765605004) (lf 14765605004)) (node (lf 16040911047) (lf 909808494965243924) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 3162467) (lf 891787498379329544) (lf 86321394720907)) (node (lf 12617883818) (lf 837748699420753936) (lf 9002956961756329164850) (lf 12617883818)) (node (lf 51133264076869) (lf 963865985822670894) (lf 51133264076869) (lf 51133264076869)) (node (lf 111225898279995991999184976) (lf 882810541465698342) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1243039678052057092) (lf 963859940119330832) (lf 8117540246923703418892) (lf 1243039678052057092)) (node (lf 30239992635415) (lf 1008885489422041104) (lf 9003002007648207601732) (lf 30239992635415)) (node (lf 66526963769429) (lf 963886876543598676) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846315739) (lf 1098983324385181746) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 1008913530458210348) (lf 8117540251321749930004) (lf 85837127663781805736230924)) (node (lf 15369543813) (lf 1134992876326813724) (lf 9003056064037875679324) (lf 15369543813)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 141304157569248) (lf 111063492853834) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 9463472261) (lf 3424585) (lf 7231790284410349322248) (lf 9463472261)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 7748515307749944885286) (lf 57727112241189)) (node (lf 1071978770998050958) (lf 837764096744439852) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 15638249700) (lf 81371108990996) (lf 15638249700) (lf 15638249700))) (node (node (lf 3154255887) (lf 3228021) (lf 1098953083654373384) (lf 3154255887)) (node (lf 1071961176664260774) (lf 8264916043329066860560) (lf 9002902924058358759484) (lf 1071961176664260774)) (node (lf 121510330785989) (lf 1135009369000771642) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443662547) (lf 1044940128051331110) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 878304192388087836) (lf 7305658332095684329492) (lf 1237015)) (node (lf 7010609527555859234970) (lf 774704902110019612) (lf 8560262136579375169606) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 1008923972329013334) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 122608163848252) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516129) (lf 981891932828155950) (lf 1044926379994693668) (lf 516129)) (node (lf 8486466157489704943750) (lf 927837185984806952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564909216) (lf 860280996711710732) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260685) (lf 1099000918181838922) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 1044909887320260616) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 1008926174237950042) (lf 972868786225610790) (lf 90068884532266470469812234)) (node (lf 63228026200147) (lf 9298113870836938735660) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727060930605) (lf 122608700391460) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5435957261) (lf 3416479) (lf 666609716033650700) (lf 5435957261)) (node (lf 7583670313) (lf 837748699823554576) (lf 9002983988851651575868) (lf 7583670313)) (node (lf 9003002018649834406084) (lf 1008923970718318656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936103172250566740) (lf 93464864358442) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14563844233) (lf 95668450738216) (lf 846758101054357524) (lf 14563844233)) (node (lf 11658900734477227884572) (lf 8855274910680699322396) (lf 9002983996548232970314) (lf 11658900734477227884572)) (node (lf 68725718605853) (lf 105014769737770) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1004421477313478724) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 13087211574) (lf 891816085010481188) (lf 1826971)) (node (lf 7046995977) (lf 1135009369000722472) (lf 7046995977) (lf 7046995977)) (node (lf 1892515) (lf 972882532268441612) (lf 1892515) (lf 1892515)) (node (lf 3408159) (lf 134155384815696) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3227955) (lf 122610042896472) (lf 286739)) (node (lf 303139) (lf 116561319460928) (lf 1098987168514752548) (lf 303139)) (node (lf 13893197963) (lf 1080981565829988392) (lf 13893197963) (lf 13893197963)) (node (lf 134155989721284) (lf 1004396185324437524) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 11476787339) (lf 3244381) (lf 7969840191345168711688) (lf 11476787339)) (node (lf 4094009381) (lf 6346382602065745772560) (lf 972870985248866346) (lf 4094009381)) (node (lf 8929206034056095482002) (lf 954858784151830574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 127550328922148) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161191059) (lf 783705504496336912) (lf 846753703007846412) (lf 14161191059)) (node (lf 1089973376418857106) (lf 8855391997673941401616) (lf 972885277557784644) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 9298122896727891165262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872528070710259515480) (lf 97862910869554) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 14698373275) (lf 783720897659125804) (lf 9002920916466635718676) (lf 14698373275)) (node (lf 565315) (lf 8265105201110486532124) (lf 8560262143176444936274) (lf 565315)) (node (lf 15101304989) (lf 891787499385962504) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 972886377539240006) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 1099005867393450088) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 1008919579315667022) (lf 120953527566372) (lf 30239724199943)) (node (lf 44535523139655) (lf 7895990184446622285868) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 945860935041040404) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3342691) (lf 8560181037701221892104) (lf 11610988683)) (node (lf 12617883788) (lf 963849490866176016) (lf 9003001997752602951730) (lf 12617883788)) (node (lf 48933972254741) (lf 1080959576134516782) (lf 48933972254741) (lf 48933972254741)) (node (lf 17181843694) (lf 909832139229970470) (lf 17181843694) (lf 17181843694))) (node (node (lf 1220755) (lf 1008895936393117712) (lf 1044912086612508684) (lf 1220755)) (node (lf 11437512784544503578646) (lf 774704900767809564) (lf 909835981749305414) (lf 11437512784544503578646)) (node (lf 14564384981) (lf 9298140914424935563348) (lf 14564384981) (lf 14564384981)) (node (lf 9298289549712696230074) (lf 1004411581171810364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 107213927415852) (lf 8560280123490093989908) (lf 88521223348365)) (node (lf 5302181895) (lf 94562295316520) (lf 5302181895) (lf 5302181895)) (node (lf 106390194929471084095537232) (lf 1044957718224109576) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3227907) (lf 1004418179181199434) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 7969660047360073564168) (lf 13221601413)) (node (lf 2751766537) (lf 116556286296099) (lf 891803991053746214) (lf 2751766537)) (node (lf 7583965263) (lf 963864884029161516) (lf 7583965263) (lf 7583965263)) (node (lf 7449976939) (lf 1099000914557960212) (lf 7449976939) (lf 7449976939))) (node (node (lf 9731956871) (lf 3252619) (lf 9002956938666584981512) (lf 9731956871)) (node (lf 3154485289) (lf 783705503623921680) (lf 909830486070214716) (lf 3154485289)) (node (lf 117112149942421) (lf 8265123232001670463546) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 122606687453222) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 954870333855924252) (lf 9002758786880050085908) (lf 1237139)) (node (lf 9224227823600260169882) (lf 774704905868115996) (lf 990900776921169990) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 8855446081551400173658) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 1004411581708681284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 107214061633582) (lf 891806189405683748) (lf 778267)) (node (lf 4765294601) (lf 1080959575597105192) (lf 4765294601) (lf 4765294601)) (node (lf 876647) (lf 882810539720867852) (lf 876647) (lf 876647)) (node (lf 3178773) (lf 118753631862864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 7305658325498614562824) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 119854821228579) (lf 9002812842170206535722) (lf 102816082649227)) (node (lf 102157552558725185994768402) (lf 963864886311043116) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13429788193594314407980) (lf 111063492804644) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 88520417976457) (lf 3359103) (lf 846753699786424332) (lf 88520417976457)) (node (lf 4362412049) (lf 954842291477413904) (lf 1044938474891575356) (lf 4362412049)) (node (lf 9003002017000365523092) (lf 1080983764853276736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549861) (lf 1004421475568648234) (lf 16980549861) (lf 16980549861))) (node (node (lf 1777825) (lf 4295295011) (lf 882786896194338836) (lf 1777825)) (node (lf 103916399599773) (lf 981870486714056732) (lf 1044946171472969802) (lf 103916399599773)) (node (lf 68725718556701) (lf 118760074371160) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105591) (lf 1044942872669577284) (lf 2105591) (lf 2105591))) (node (node (lf 1564815) (lf 107214866481210) (lf 972880879511109668) (lf 1564815)) (node (lf 7047159817) (lf 119852807749672) (lf 7047159817) (lf 7047159817)) (node (lf 1990819) (lf 1044940126306500620) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 990907373118521426) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1044956072647655516) (lf 1204357)) (node (lf 1368227) (lf 131952334995520) (lf 115454224498724) (lf 1368227)) (node (lf 8634058124478159274122) (lf 119854821228584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047274567) (lf 1004406080929234964) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3318163) (lf 9002857859474782650376) (lf 13624500363)) (node (lf 7315365933) (lf 7822122127965194256400) (lf 7305793456577180106802) (lf 7315365933)) (node (lf 64327403610195) (lf 1080959575597252654) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 14966161444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 837759150552727568) (lf 891789699281633292) (lf 14161240211)) (node (lf 12685041813) (lf 8265105194513416765456) (lf 7969939303522319876164) (lf 12685041813)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 972882534818578482) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 94562496806956) (lf 1044916484390387732) (lf 33537050976269)) (node (lf 1614019) (lf 8855419025868775440412) (lf 1098993765584830546) (lf 1614019)) (node (lf 9298167940976811344028) (lf 74773166686216) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658034785) (lf 1044943978019749958) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 630578717038575624) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 113262784872526) (lf 765703201487142950) (lf 88859811084653856798556166)) (node (lf 100948774286038799349235726) (lf 783720901215895596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121098345) (lf 972858889748545556) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293082253) (lf 3260781) (lf 8117477194329896861704) (lf 95118293082253)) (node (lf 7449468967) (lf 79172890591248) (lf 7453367414664683094076) (lf 7449468967)) (node (lf 64327672045589) (lf 1008919572671742006) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986913395) (lf 122606687223846) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312389) (lf 107212048367632) (lf 81369229459476) (lf 10537312389)) (node (lf 32439015923739) (lf 954848888546983964) (lf 972886377069412422) (lf 32439015923739)) (node (lf 1794139) (lf 1080980466855444564) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 972882535489667132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 95661806960675) (lf 9003056024455457079316) (lf 121508719730837)) (node (lf 98531217821735768159698950) (lf 981879282806915112) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471083827036192) (lf 1098953083654496264) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 990902975072010314) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3342667) (lf 747672307484622856) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 1008923975214694486) (lf 972868784883367974) (lf 10920940888539839889416)) (node (lf 62127843434513) (lf 94566053576748) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960523) (lf 93464864047140) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892706443) (lf 3449251) (lf 8560280116893024223240) (lf 13892706443)) (node (lf 4362461225) (lf 7822203192758487072784) (lf 1044938474622943292) (lf 4362461225)) (node (lf 121510599237781) (lf 963883575726948416) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415253) (lf 860290894329774122) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 7748434233061047418900) (lf 14429642887)) (node (lf 68723839311931) (lf 8855220867485170778140) (lf 1098987168515063878) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 9298239996915272777818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872513900345000124) (lf 107764957970500) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319067) (lf 13086752822) (lf 93465736462372) (lf 1319067)) (node (lf 7047159879) (lf 117653515976744) (lf 7047159879) (lf 7047159879)) (node (lf 1892581) (lf 1004411577950584844) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 127556167467088) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9731907719) (lf 3359063) (lf 8560036922513145774088) (lf 9731907719)) (node (lf 8633913990596238000266) (lf 1080987066810892384) (lf 7453367404769078444074) (lf 8633913990596238000266)) (node (lf 120410953392339) (lf 8855446056262632734764) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211047) (lf 6375997476) (lf 7584211047) (lf 7584211047))) (node (node (lf 87970662170764) (lf 3506559) (lf 972854491231846412) (lf 87970662170764)) (node (lf 11215908652483279650832) (lf 1080943082922835984) (lf 7969885260326791331908) (lf 11215908652483279650832)) (node (lf 65426780905495) (lf 1135030259721961536) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 1044940128319766570) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 113262784528424) (lf 8560172037099036901396) (lf 1946378251)) (node (lf 16980091037) (lf 1134992876326354972) (lf 1098993765584617552) (lf 16980091037)) (node (lf 12839492372788973043740) (lf 666607518017028104) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056439) (lf 122608700719172) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 954870335869190202) (lf 1098981670956531748) (lf 2214830097)) (node (lf 12101532535098593280008) (lf 138546787123240) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7852597349) (lf 76973062479884) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 115455969452114) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 122610311331932) (lf 1204359)) (node (lf 10773348923201055662114) (lf 138551552344128) (lf 7248412708) (lf 10773348923201055662114)) (node (lf 14832672909) (lf 131949449314344) (lf 14832672909) (lf 14832672909)) (node (lf 16040927463) (lf 891817739512496148) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887652990688889487364) (lf 3473761) (lf 7969876220142187741192) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 9297861653864642740240) (lf 9002920932959310135346) (lf 59926403915789)) (node (lf 51132995624981) (lf 8855364992568851546158) (lf 51132995624981) (lf 51132995624981)) (node (lf 7584194665) (lf 860280998456541222) (lf 7584194665) (lf 7584194665))) (node (node (lf 46731190509573) (lf 927831143100301328) (lf 990868890010124300) (lf 46731190509573)) (node (lf 2007229) (lf 8855419019271705673744) (lf 8117540277710028996676) (lf 2007229)) (node (lf 6510288983) (lf 1135020364117508174) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 1044932977064927282) (lf 16980599027) (lf 16980599027))) (node (node (lf 85835946946058649289785356) (lf 963864889196724268) (lf 8117513229723985657876) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 1008892086491807772) (lf 1044953868054364248) (lf 1613893)) (node (lf 778327) (lf 972882532000006152) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 108858899685446) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8559919828922833928200) (lf 4630618117)) (node (lf 1035923583015338118) (lf 963886881576763476) (lf 7969840207837843128358) (lf 1035923583015338118)) (node (lf 113813078204559) (lf 1080958476085542956) (lf 113813078204559) (lf 113813078204559)) (node (lf 108807751488355205487820840) (lf 1004423673115541524) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11610988677) (lf 3457393) (lf 972852292208951304) (lf 11610988677)) (node (lf 96218744414351) (lf 7600833256674315042832) (lf 9002893916859104002108) (lf 96218744414351)) (node (lf 121510599237843) (lf 963872580610555962) (lf 121510599237843) (lf 121510599237843)) (node (lf 8255332403) (lf 972868785353195558) (lf 8255332403) (lf 8255332403))) (node (node (lf 14295408773) (lf 878297595318222876) (lf 81371108507668) (lf 14295408773)) (node (lf 103916399648923) (lf 85769960357916) (lf 1098987168514834502) (lf 103916399648923)) (node (lf 104575551798932480008470554) (lf 8855419057754612645974) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 1044938474623066172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414155484147122316) (lf 927848737299611694) (lf 891803990382395428) (lf 8117414155484147122316)) (node (lf 1035945575865442498) (lf 1135001672419213352) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153045214564942040) (lf 105012755988492) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293449) (lf 111057922941002) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3490127) (lf 891787497707962376) (lf 10134560903)) (node (lf 58827831877675) (lf 117658683899990) (lf 1098969576328790054) (lf 58827831877675)) (node (lf 62128917192721) (lf 8043735273822407524396) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250155) (lf 105015977410596) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 9003056017858387312648) (lf 7600842263877932630150)) (node (lf 7583834159) (lf 783705508053106704) (lf 9002956967253887303740) (lf 7583834159)) (node (lf 134705007206597) (lf 1008922871206674496) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676557187077582389332) (lf 891817740988891178) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1777815) (lf 1134996726765027356) (lf 7453331363877431509012) (lf 1777815)) (node (lf 68723839311917) (lf 1008892084880850972) (lf 111057922818122) (lf 68723839311917)) (node (lf 68725987057755) (lf 1135030259722158176) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887))) (node (node (lf 1826977) (lf 116561319460918) (lf 972875381952888868) (lf 1826977)) (node (lf 7047094341) (lf 963872580610506792) (lf 7047094341) (lf 7047094341)) (node (lf 1876131) (lf 76972189941772) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 7248535632) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885787659) (lf 3490135) (lf 6936777487219280986120) (lf 2885787659)) (node (lf 4094009387) (lf 1135030262339436640) (lf 909820588586516522) (lf 4094009387)) (node (lf 120410819158163) (lf 9298239971626505338924) (lf 120410819158163) (lf 120410819158163)) (node (lf 7449927759) (lf 122609640030244) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 117658683621443) (lf 765688907835981836) (lf 1543675923)) (node (lf 63225878470707) (lf 7896134284241535614992) (lf 9002902928456405270596) (lf 63225878470707)) (node (lf 103367511432038939215052822) (lf 8043735292514105196622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147447) (lf 122606955888682) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361555) (lf 131948911853603) (lf 7748524305053594992660) (lf 10537361555)) (node (lf 532543) (lf 8855364982673246896156) (lf 1098997064119550032) (lf 532543)) (node (lf 139103322218715) (lf 122604673597448) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023663) (lf 909835989198389318) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 981891933633462330) (lf 972885277557686308) (lf 6509830161)) (node (lf 58829979607051) (lf 113257751363624) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 1099000918718709842) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p34598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9de10c8276891f0e742474489873a122211dc21704750f161cc83c48a2b169c28a45138b4e144a288c5a70a210c3e10d830e84f3086413c43c387320f0a1dfc399077d0f061cc83c0891b0e74246450d8b4e1432287c5a70a1d170e2d185c2a9871a249db45598b4a15622aac5a50aa9154e2d285528aaf16942ab45c18b4617022dfc5a30b7d17162d185c4878f0e641e35485873a5212a39c21928e519be10b866ea98303e4a5fc065047d0b2611d82410c520b223f3c7e703a91f5644b87d5024d1ff646b87fca4c3054c930817290ff228c43f481791ae205aa5ec20901f152ee0c181b8a29f20ec465514ba296453aa5cc789058607ca1e3c06d0c5e0f1aa5bc0d901aa00baa5ac59b0f3e16caa59c2e505ce2bda8b8d4b3092e12c42569170a96752cc25284a122e552ce8ce84b9262d122e1ce848aa48f491c92484b92299491e25884ad2289452ea59914b0972491aa59c4a509424512a58c2e7059e0b9467c8c9915f252be1c480d127c152b60fc8355295705e40d1531b8972129498d54a9831a03340f954a78f2e167ca5184651102220c47888e7113221e4a2b81c309f91f8e41987e2a94b529455082eb1569529617482f51775528e0be871d08ca15022dbc59b0b6d5286293851d18190ea602583a8a93f169c2d18534a93b189432346858d0e1a142f8549b8e16526644e88d591ae2352a4bc59b03f615ac2d940b7816e06faa4acbeb17da11945f7548199c233a42328cee988f45ec992849926392da68d9932709464e4a245c6cf09152d3e6238b7516d20d4c5a752df8f421d52930c5a72772521c3838512a29f453c93084a3249945a68b492df09464afa245c119091514fe0bd84650a7d311ea408c5706aa311a1a5c3870695524e32a807f0baa09944578805904e2012a48c20303c206f2a47c10f091952363169486a9173a2c73f84931d095226187802f04de062c1a6548780c20902a42c5a50b4e121a316c62d0c521e22a41c26906910c1610a8304a9030d641ae8cc4a8ff0e74087848aa8fb1c941a541c18f420702a3dc39d09151efe44b87bea8f30e6431183c2a8ef4bfc985842f262951d610b862504790d361c3834ca8e7198404b827685970e241655471858e51be349868f0be151b6a36932107b64bdaa36c3e7079e4d1aa35d3d50f8151a63c78748a8cf054c28853cd872619649e69460a8cb00fca2f546383ae07840b9546184260214133545f8bfe0e8241dc897107551760818041094a4fb4a2dd3e9024d516644b87d4a1b720f43ebc8270fad432686484b7093e433a864d0c9094a436a397c5e10bc61cba9dcc62f2771515e29385b2888f168c0698446a8ab034407b54538f260e2aa28c59b0f36117c2da544f80fe503a9e8c5fd27a151363008655042601fc9fb826528974f543f654498d7612c40808127060a511e07d87cea88b0e642d485a7078d510e106942e9017021413240fb91be202a07ac0fb03b603d2a20c2db05e22b4aa1fc209287b034c079543ba8761814300932ca877480c2fe9204a873093c12491bca86f50dc9898603271550de2fe85ff262950d608c848e865f0e0c1975433805e05fc0f9543191361f7647387dc8e3f1c8438f85f0a85f034407c423f842e08fa9dcc217277150b60bd8542a7b316a406e93d8a85720bc450c8a3114107063428788837f06fc0eb81c0a8131754a048670a85317ec11154278fde1ef647087bca84b1a2c3575423853a0892a10c20f0fda088aa0fc7250f1150763d08752a837172ca0cc8b50fe1505e33485d30dc9505610782530445504e1298220a8231cf4338540f8066039404f540d8cda502e2ea94099166237c45347b18f621fc2a03c73d096e1b929fbc20f007a4fdaa02c29f28071a74a00c6530cd94ffe1078285044906be39f85ca8353030c0d481af03e54ff641b88b5919e22d29fdc1b101de030a9fcc73f0dc91ed63da88c90dc94fde14f8224909b213446f88348f631ec445a93f58d3e19b29f9c84d11be1fb20acc16102b207ca9f8c603008612e41d053ef894a040c09453ed8c0a08929f5c12927d31fcc3e9c8bd0fa54f9e42688df0f814f960cc80a4a7c71a2435753e18d160b2a9efc7230aa94f769ee8293052241029eed037053241a2359c08b0185171e2d185c68ce7177c2ee81a9035e4f1a337c62500d209022e5c6730b9619ba356c6ad0ee21aca9edc6530ce10426085810903e54f6634a84468ebb0e24164475b8eb61db43ae53cf800e00049e753d78b52111a9e3d3bb03e51ffe9e387fe907f237c42647ab8f5620fa9eac8df0ffd4f4e00280010caa09929e8c73f0ce149de0a981f291631954329927690df1ed443747ad8f5a22c2420c7ad10814f3e3298404901b2144467886c8ff71fec470880ca79b10149e5c7b910054f2642693c791be22ca42ac8e10ff50b161c482c48f731ee442a53c5a2660c748f253c389b64f023fcc8df0ff14f061cb83a89003233c40053bf913e1f3646087cca77b05540ab802ea77705440a7802ea77301b412053b78b4a102c223510385260a4413e9102a76b48a414c90f696132c44586852116114ece1e683e707c642aa110c20f04414ebe3ba876d03060d2a49ac9351432247417089bc926b4ebc4e682dd12694ec635186a525dd4ebe16f82f512214eb601a803b008240da9d5c2010715) (ReplayFast.packedGroup 6 0x560e02680c2aa4354840d2558184d61d72abfc17b0a8155f60f18556aaf7516440155798c5e01b41e254cd81ba5332abbc09f0f9620f2abac0b9287955ce024948d005d55c6a5485b2aadf078c07c55018e465402ab6c7dd034955ae27293c0aad3033407b55679106226aab2c7e1105d558e3d29424aac31e84a1255238ef2548aaafc1530a290cee0bc833aaabb05fc0c0802e86770d6c19d555b8ede1ddc3ac55598f9622eaaabc7050f1155563418438aaa71eb43f75551905e22842db554f807e028aaa6c7ed0449552e0bc835503491a061ad8680aa9315b4aa3c7910b695516134876d0ee20d340f19522aa8705e419dc71b0675550630693c0a4ef169c93b553f8f4a529aa9ec8bd105554ee424889eaa7304dc096802eaa6f11fc0175535915621ec27f54f3818a0734a795533830a5402a98c7a30b1a536a347c2c505961a3c13b552f83c64f7aa96c7f7107954ae065843a81671cb42ac40a9816602a401755298a3e1c061d68703029613fa340c71b02f20e042b6879103f6166c44c889b103a1f7445e833b0672068c0d2874b0e92512403f86550d76040433688b327aa03ec3f58265060a1c0434088a8aa4f0824078430d8e52061c186834eaa4b0344a91c2690eb9548644087daaa3f063c2ab551d8e96546e3f188eca1ff0a7c87f551982fa1c7419d5101a2020a7c947454382fa150aa8bc2790551545612c82a8aa27076c0f48172aa23018411f550f8cea1abaa86c625047d542e2c685c4a94f081ca535509830a155aa83c679087154160bd85672a071c642a155018816155aa7fc60129fb0a7c9fb94fba83219c2a76d4ed087153e620593d8a9ef102ca7ac18f0e5a155aa79c33b04b21d72a78c0d301ed53be068875ca9db0fe421454eb8dda1d4aa74d4310349539e0bd81a4a9cb0344a6754e3a85616d2a70c6090c8d537e05d842aa9bb19e41d6843aa9b708342e254d9875a0fd2a6bd48d00f553560b885c6a9a705ec38c84650a8153460688269299f1a2c3ae54cd8d2a1d72a65c5330b8553263129486a98f182ca5cc6230c8d1f7e3e687dea96721bc41c54b18e321502a54c8bd1135529e2c785c4a94720ec3f24805900a1fa2a49c8a91131523602e805f03e552263db87e4a907075445654718d121122a2fc8c90ba9517634486a8919f1c6446754578f2215b42d954538d160b1aa27c8211149513634582a3058d51263a485fd0e95510610d9488a85b0e24a5c41a9809a06a2a14c213292519ce02686728593085c1645261842e4982a08c6fd294d501e1c49470a7ff085ca4653fb842a51229fcc2e32961311e8b88c468a7f167429f53ed8f2e515a9f2c03b27c94f362fe9406a75718149fc48f98bfa504247bc2e3296523d62d294a88e431674a5141c18e420702479c085279923c61c4948291df0bcca2048e786fe514a472c20f28b923861c7945e91bf0a7ca26480b8cb2202a46bc28d289d233e2ce942c918301049f648a38c0a4ffa44bc20f2851221e02393fa86030854180421d841e0872131c21304c5099e109826684cb084c1324409872610222dac59b0b690cc61c183308473084411c4235842208d211bc211046d10161c98404865b0e0c196432b87060caa15ec3850579088e1078222843f083c10f426184260982112c20f04490c1e10a830686070854181483386fe4eaa1c5c37f07150e861c783a088e30e5423843b787220eda236c39508d911d61ca847488df0e5423745438b3a150a21cc5a1087114f62ce853c8fb320cc3ec4831906620c2410c8331041206e419881a83ab228c0ea47e191461f8242fc8a310bd212e4518886904f228c4254011904e00423fbc8270fed1f2e41387ca9027209c40947b7912e1eda449c8971125219644b88648f93225c3e44871912e21c245fc8c1117d2176460885c9093230442448079182201a43ac8d710e921ee46b887a908f235c42348bd91ce2392441c8e71105207e473881e915323c445447bb91e21eea440c8f1110121de478887690b323c442c481d91e2207240ac8f11029053645e814c919322f44644891917a2242412c8bd1049223e467888e90a3233c4284823919e208a404c8cf10111f1646787c490c3238443047eb91be1faa3d4c8df0f5121a646f88688ed723e43b548af91e61daa456c8f70ed522ae47a876a915323bc3b545d591561752453c8a90ba91fae45385d48fd322bc2ea47e5915a17520eac7e903a91f663f581d48f771f940ea414d8fb20532008c7bb00211ede3db80108f671ecc00847af8f5e00423d4c7a90021508e10785fd28450ce61c0833886770e0419d45418b3a150227cc59f09f113f62cf84fc89f7167c27d44ff8b3e13fa21bc5a1086d10ee2d0843a88070e4c20144078726101a200c393080111ce1ca84728b67166c2d945af8b3616ba2d8c59b0b6152d610094b487530e5c1d453df8b4a4f7aa43c217290d519e2d39466a8fb0e1ca3e548f873a523aa62c60b240551460ff9450a8c31964a3054358d9e50d29f8c38f27e14fde30093f6a7c30e249f053c38c164f0a163c389058d0b361c482cc889716a42254271843209c213ac21904e909ce10c82728aa316942a844178736105a222c5a90889110e2d48442889316a42244487873a121a1a7c387069d0d261c38348868f0e1c1a34241842e090211ec2170479)) (q (ReplayFast.packedGroup 6 0x1fc04f4ec3870e0e2475ec661012e09e275cd60927993ace46293cc9d5f51640944ea78cb21012752c87f09fd3a86a1382209d3f0404b0c4e518712381e317806d047d370e2f0801d047d36067288ecb0c0258947528d81107e22cc74f86709b033af47538e511da200f46e18ecb2c4a0794759877d0836155c75780371b0200047618ea11c0e101c29c8eb9099e523c2ed83a89da33b2c75e8ea71ca23b446e1841b1d5e3a94b178e9fac0e0a2474f562f8c020894a0c93da9d4b3acc7618ea11c0e1cf47524ed1ac4a39443008eb31d863a84703829f27ee1fc445a867111f23a963a18ea506463b42759ceb32c5e394475e8ea70832107c7658eaf1b861804b12803d27ee0204763c7ed0fea1fc441f87c9116a101404f84570cd93af67598ea11c0e0f741f08ebd02ce3602750ceb32c9a3a8476884b91d4e3b2cb1284b71d8658bcb1c87f50f9258fc76387f1116a394430296058d3a19b2750d63b1ca20104b02962f2c721fb43fa80fb28b2048418f83151d4a3a841aa8361060e1734b1e56538a02594603183c4ac9f021432c8406ac9b58ec728804128b658e6b178e51008258e4112564b90760e82b24d45b0449591e2488126ac8b1c2425886e2ac57064c398837aac0b3944b028ec70bf658bcb158041044a1fc445a8ecb2c4a4fd2b15ce0706420c74b1596051d8e0944728562fac5e3942b02ce512c0a58beb17960784f63944b0e9606ac0b3944b0296398c023b2ab02d6052c7258f2b21c37506ee2d1ab1ece51008208943f888b51d96589433856399ca2581402082250fea5164b1d8731024e5814b1c8ed12c863a9c24886091ca2010411287f50f920e1c1c486f5278217a400a804f04f2370cb1e96271d3d590e248860909463ae4b20c6c70de958f66e19605032e0c7c75256399ca2581402082250fea5164b1d963d1d8612dcb1c563d9ca2581402082250fea20ec3e4945927e23a9cb1e963f8922107c20c8dc31d663abcafe8081281e3602b1ed6052c7258ee08181011d7258d475056399ca258de0208126ac6b0e1cb19c1190d9e0c3ab02ce07063a5812b17c27d1d3d4f0e02893c2ac0b58141898ea0ac4b1954b128e9eac0b3a94b1781652c0958be728829d1d9558167288d8103de077412796051b8603c40718aa8ac0b3a94b0282a71d4a39446c08037049e08743f888b5070e0e240458ecb04f21804b1285e10bb258ccb178bdaac6719acb18c6990c8558be1ad8743166a06d4761562b9d963a943be87752c563b42b02c38718825814b0ec38707125872b16c7c70fa60482b15c7550e7e2fdab14c5f527e9589e03f80a2ac4b0e1c1c4864d0ca609e404b8eaeac470cd418356218f8a1fc2ab5c0512ad5587e30593c0ac3b022c13856178fde1eb43f888b50bf60a4c34f9616ac370104b0cc12727d2225ab0bc66d0b9e18fab0ac0412c27049c9f48222a8ff1404a3f56118a02188c1e2560f8d82041c238560d8c1a13641d4556b8c1a55aab05c2250dc6582646487f2ac0f3b2c14f8dc2ac0b0cd474f560389ca580602893c0abff18341d455fd8c160ea2afdc6c7291d57e61c495f780c208eaafac3810e3622a2ad0c1db03c65682af9c04500824542af7c5e3078657baaf8c219042e0b1aaf7c4850a2957b638d874aab0300bca5b9580abd7010410e55e783ee0692a4dc7a529b5514610581530b861dbc2894cc58dfa148c385485d90ba162c6604cbf841a27b63d285c690bb164c5b08cc5099213542ad86d30b22331caf38ae710ba330ca28889d11aa1e5c29586372bd521762c98b610dd627bc4f686f30d0a1b4c2ad84d5099233143cb81fb0d5a1abc318876f10ba519c65f8521293616caaf5c85d0e1557a6a4c8714abcf0d8c62080bb06a20abaaebc1e10ab15556065955490fb054c0b9485d8dee1bf4a338cbe8ec3032443e887710ba226421d87612bad57960c7872d0aa952a63c894a8abc70334067802eabc306040bf95df80f201dc01755dd8416542e3d1950a867305e438d8338abb71e442af85b4abb31e7caebc1ff08b616daaa1c70302960cc212dc36304b6550aaeac36306b63112ae9c56d034957468fa824f2129573e86e824f246130262b68c08aa3b0d6ca8e55cd822600baae5c4c30a2957262b385651a692dfe22c844d16fd571e0fd817b0ac253a6a7485b2a1f30a6414990f8a25f48c4148912e9693157c2b68b48ab8b18dc61155c38a56147c6a0855f1a994ed69da8293052244aaae0c3810e3619e445455bf8dfa1c3a089c117022607caadec4770a1956ee0c1836b037156e61c3818303e556de0c1834cab6b06142088556ab67164c05e83a5085556c63b686aeab5f1a5406e8448ab2b052caca4b05903e20aa325c275011e022c07b46498c922c9c2288d188c93116c2268b04827f19242eb864a826304c409f802eab5b21bc23955ab808e030aad4c4770a2108e602b8238ab331a54acc55a78cbe09daad2c7190e95568e42e889e826b05fc09a81baab4303040dc559f82a6144aa54c5b329521d2240dc81b0ed55676a5b82caab27564c23b87770aa9566e1ce839b0aa5566606e82caab2f060c0de55958e060cbaac9c4770aa6144420993bcab23102cac4558f82961c0ca41558d831207caac5c52f0a2556263b687712b0f155cac2c1e327ad546ea8d81a4aa3b05e438d951d0349) (q (ReplayFast.packedGroup 6 0x19b439886f50bb2182413c8def00fa18dc3d4822f1911098e080838f07120cd46e38dd9050a37d49ed835716a6098c5ad4285866a37641ad93db1be9098e17f87b104220e1c1c48231045e1fa43d4864d00fa09e2130c29d1be906560da8f5d04c238640208f051ad20c940ca8f730c020a74b3487ed0fea1fcc3f893d501f6516445a80832d063b62041c82502021ec419a865501060c0413182291885065670c8731032a3dca133c19b05662d420cac0411ad2180414e96690fda1fcc3f893d501f6209445a80831db259fc7c2408382021ec41be83350caa098c133830706ca0d9c180866b05760ae404186bd0d7e1e740ca8327290509860228607064a59a43f888b504c238441428811197a128c78986c7198e23cc37a4cc78c123c741ef8f0c997b09643d88389054e0acc6164811808a181cb3487f5107620441d0428584f60a14b0e8ed484c3011430396690fe222d43f680fb27aa2dac65e826104f60a14b0e8e0c84c309847068f851c8a19342ec85e91891098619a880f04c609842e9800b060d32f602286072cd21fb407d93d50f6204044088285066a0c1c2e982b304c5310e1c3812106c22f6a408c0450c0e59a43f888b5188620447c2864d0bb217a46248f850bb2178465e8647204d32f61ef8fdc989319c439886f4902312d425186071dd63bc43638c490dea1cc477e86710ca62042624c6091dee0f7c7724c4384f60a74b0e8efc96d7181cb334b6384f62d8673a822491e71cc4791885d8caa19c2408c41d1dc5200e41888dc836b3d747318dbf2d0e06d23dbccd119a615845b541b59cbe396c3db8e0106423a6430186bb100606d472a961d1f0a09ec749864d0e7e59e2400c8c9116d06d61908e9910061aec3018e5f066a200400181071cf6592c1c387411d0e06d42658b6306c232f2400c3350d760c1c07d88c51001200e25681691d012006372873f1d251ede72f8e5b03ba079408e810100860c944008193037a04843e787d101f6200c3db84910992204473d8e550d82588a408d61d04f62172401c8b510461cc474996811caa0cd414583668f6f1edc749827b0516587472a47b7ad0a010c080838f0f62084419a88110dea175c20e8e6f010a51844798803085a1edc02a805b078639a2408c04302021ad436383071cf620442518eae9003397c40084af1d022d8472a8f850bc217640b886471af60f9c7464b61866a3a043d883870712203c0b88bc3168b09246bd480f85661ec2400ce5f070e2004b0e8e55066a203c5a286f116c60d7465e4b45870e2d145b5835f16c12d161c3835d06c6331a407c38718862d1462086f106c23122400c1011cbe1ec41c3838904f6217472a833510021b0473d82b3190e2d44264819b1d0d200672f810104f6217472a833500860c1c408880f28b220040949461033639bc20e8e8690bb3e14749864d0bfe2172b43cf5d1cc6396cb43831d063e380474c96898c06010cb44883d07415a26080967aac971b94b2588caad0f0c7418f8e0109723a62b42ce552d073e142ec85e90de95a062ff961d1f0a09ecb3fc64d0ce159c629c8472ac4b188cb295031846a17441824f5d9eba40c418a8e9890bb010c1c383a1107a20dc3eb88b5025219c40cd836106b63a1c42e8cbca0633d7473196711b7e40c4b128e0100860e1c18780fd2c6a39ec2509672acfb20f4b3dc7d7024d40c674985e91f0a395432a96351cf6128435c90311c020c5c72f873f051659e637288c7116a4f42818d6351cf6128435c903111961b9439f83111cbd59de81888b90ce159d63fc8236ace7049c3e9883927e159c67ae8e630bfe3a4a7aecf5d0c0e59be3008f72acd70e8441e87f72cd559b632a866cacd70114b34cfa70445599e7d39665808a3dfa9d5c3a11ff74ff43364f5d9eba0c4c7d3804527563fec11187f5206320ec9f84ffb862a0114b1a8ffb094640c4149964d9cea08829d5d6351c5e0c5472586b909420114722829304421fcc46493ab062238527d3c2430f613d761898dcf1c323e9c13d8f5d1db23e147b9864d0f62090cb318f578d463d5a7aec7b104860104b1a8f5d1f4e09ec11087f311921fd4a2c87ed10d24f54081821104b20acc4058f512c9a129435c93ef0dca11cc2b3841d1ed159367bc8319054d3e9e3d882430712587476c827d05662ea27cec24304453e161c383891da13dfe73a82229dbf1ad43714e75ac961fd2728c2b31db1370e14f82209b57195447c4d81810214e420347b19f3a39d46d58d811ca259346e18ec305261ec47bf865507a63b7a7bfcdab0d3a39d42fd96628f6359346e18ec31dca19543d84dc39cea36ac2fd8d811ca23e9c7c28f7f0d3a194cb31827b0512370c76f5663843e5986a0c866c9f4f36ac1e98e751b023e9c32987b104f60a246e18ee48f6336ac73a85fb0f62087ab26cdab04a239d27ebc25104413e766c08dab1ca23e741e98fdc9b573604afc8daa9f2f04040934dabac9a36047288f971b560f547eb565f849e0882b2ec0e3013d596e16982e9192d37666e38ec31bb139d6b268e8d1b02394473483d31ce95966363947aacaf182426c93c0acab040c093564d9b020e24a3a563f8e7a58bab1ec7432c5d58ee19a8c409b870e1c1c482731b8609c2b1ccba905ba2ebab12c387021a0c3ab03c2f505c2323aa13c545090d3b4604582789d97) (ReplayFast.packedGroup 6 0x133c6fa457989820ea2091c5a70b4a16a42bc8ff50246390c6fa84cf021e13147b8848f2012178c2f48417003a511447cc3cb1f351f1e1468daa824740ac73a8df30076392c77d807f0b4e16941cd85791fea50d47908101051a19547468f710832406c0cc80a30f8e1f2c3e988bb024623e42488def205d3a3673a8df30076169c2d2839b0af23fd4a1a8f21020216a41c78e91082e009474684889d230e3c73a8df30076169c2d2839b0af23fd4a1a8f21020217a4a428e8d892259f4a324e758b4e16941cd85791fea50d479081012056107420d901b1ee212d42ff8e8c8af315e46f9902b083a106c80d8f710bfe126c73a8e4302063a360218e7bacfa0e8273ace010b5216942bc8df30836023420b85e11c5e3dc47ed8b8b82ce0f846d747c18b4616945c58d2f0ac234d22bcce91007a40ac14f86011c963bec03f86550af21f043e587c927aa22ec3fa82650cda0b6c1104e4b8b4a16a470cc0970cc2105a2bcc03d0af2390c815829f1d9638646d780e51fb5386670081671c952dfe3a885968af340ac01d8103023a39d473d8e191ee23a3481784a502461f444478419205e02643c1877303be079c2d4901b03761cf42bc8fdb0d522dfa746c11d013207c40ef81e709b257fc6d78419203606ec7ed80f3093e039454b4e198076040c1ca84a31c32519273dce4b1c0139d670085a30b4a064c0cc819720363d0473a902f0ea2165c26a8e4a9ceb066480d803b0206129473a4e4b9c96402273ac4192ce63dc2737c1031cd3010cb394e5f8b4e16a41f283c100c636ba72dc7a900aa0f0272ac8d50e25392e27a8e4a9ca3169c2d28dce9c973e6c722c5a70b4a16a41df83c10bc2007420b4e3b808a5932717c5a70b52402427a83bf1f3538961e48f9a9c1b0a646df4e018f061dcc7ed86a91c02383270fc44d1fb5386686d81229c2b1e0c3b986aa9c231c54a4c85ae8f8b12e4251902f1bde3fd23d7c7c50f5d38362d185a70b5234242278d449c0311642d385a9089a342a6fdc10f091d37d62d385a51bb137be36394849bb3043c2444dcf873a50d26e2cdd7078e37126e6c0630781372e5c58b858abe2e126e3c72d031e0d326dfc6531b7717fc9d54db58b3615a436d93ed29321c3a6c4c36d28f935ee26683a89ac71e84a0f4cd182021aec0939447060d331e2fb9644997b0ccc13b4ca380b608da644c6250481321e14f88c099074fdc621c0810ca63b1a5b5c7d30f8d2d8e41f88b32c6219b25b0c73d16ab172c45d8b518fee4fda4e0d5530441263e07280a491e70aa4157836904f12156040809e902305bc0af81f2901f06142ac46bf8102194c2024327864e088235ed67b10e519ae14f88e48813516c9fb437d8dde1d5215cc107060e0ae4112433784860882193c8550fdd0bfe2a2948e846b1fd441d81b5808a181c1d04083846a020c0da8607008a1244b3542bb8f32097e1c588030e1d09761498224846b020c0da8f5d1c32010411a966f2cd108d67828e1902020104116c49128b5020e0da8f5d0f62020c15d8f051b9e3864180804102023b6412f8f63045a09741598234857303ec3f6425d8f6209140b88d88846b09743f682230b9a172418287fb046909763fc80fb206108b60da825d1b9e3d7478282b9064e1ec41808ed904221aec25b8f69045a09ec46087ed27aa202c20e8f50845b18143d8821107123dcc14486551182263c3f687eb045a2ea215cc7b11b9e0c04728425d9b9e1af47ae8f050f62373c1be83011db204041a88211070e0e246438c8f063e0bfc12e425f9b9e0c0476c8f5d1e0a386408083510f6208441c484090cd60df435e8c8f063e09767bc825d04f60dcc1ba88c11ee62d5465187ed03f21cf407d82b884bb18141c489c1070e321c02087b1185a0cdc12f825d04551af6180880f1db10cde0208605066e088a1bec3011db21ec41c4837c8cd73864258832688131aec193c31f1ef10aee04181b51eba0aec6dd832716d508ae108822b045a52221bec2b319050c9e25c831f1bf50aee15d83271c2212e418f8f26864f0aec19384b506f90d96a7d8222864f0aec193840909720d9425c84af02020c9c3038045071e1ec41088fa704461fb418f901102e236d402b87a9010a10747e144098f6238ec18f8e4b048612b471a84a11c5e181c02287b1044619ac3f685cf0c22187441f8e1f0a020efc1e2842d003e122429b85451c4a0214204466b8c0e01141c787b104221aec11187ed0fd6196420e8e2486fb12cc18f8e4a86cb0c7c81043278602383425c831f1e010aee18082bb1c1a0c0476a81010c0e01143d88327063e3c0435d8f9d066f0e1c3fa87f328b22324094962b0dc90c9e303804516c50c06151961c85771ec41c4824305662f2215cc307066e0694ab288e6832b041c0ca42858c0e0114112426385120986303822f808a2d820cac6c108e5020e0da80831e56373402286072cd21fd441d8f4311c23d0c02286071c2a59a43f888b5094612e479a8f490d8e065476b961d1f0a09ec32685d91891065670a8f43008a181cb3487ed27aa1ec41088289032a3cc4159880a832b12d420e8f3c810706d47ae81dd03ca06546e78dcb1b7606e4022860704c208943f687f50fe61fc43fb9459116a0c941318df501f6040418386b50ba60c049ea838f1ac61ec410883870712020c6e38dd927b6)))) (q (q (ReplayFast.packedGroup 6 0x3430a8e3907de0f5c6bc8e5f1c4518562fb86331c661ae424e8d6d1c46185c30a4d6d8b4e16a41df86110c2b18543298e488e7338b41e98e231cbe0fb46bc46338b4e1694235c4c11d31052600b93c080ab36ac02a846b0e7218cc0b485e9001a05242f48a6f0a720fbc1eb8d9d1cbe3e32537c5a30b4e16946a8851f1a8105262cc85a51ada40547f6853914de3a340a4463380aa36ac23587390bd200346f98e171c8617dc3848fed0d72124400686330c2a3a36329900e9ceb0f4c7e84e438b46169c2d290151ffe14e4712c52b0a4634f270bc5a30b4e169470b90151ffe124c7124e17801a1dec3b985a50e123fb424e85390ea63b548074df38b46169c26d85348e73003439c8d8182d23ed239cc3ef07ae365472f8f828e6b169c2d486190c2e3ac41e38f8288d705a423546158a720e4c6c088530f7221bc3f2800f08e5184e2d385a90c32185c75583c71e9d052624e85390d7217dc1c98d8110a61ee4464886f0fca1b7c23684730c26185430b87350e720524a9a446b88d605940068f6707de3632235cdab00aa00342fc803f1c2e0e8441e87f71be611ac3848e431d0a396e12388969c870034717816507b6368a717c5a70b523b041e38f909be737cc0064e258a7234a42908d209c2f12cc25390149bf7169c2d48ed3078e3e92235c46b1be70f8c80a4a4f8b4e16946fd446b807e17e42d185a509660e8441c88c908d6139c6968d330abe1b9a235c4b30bf2169c2d2810f1dbe123a02acdab001a01542358f6d149e3fc409183e32009293e6d5805508d6118c273800d1be63db2235c00d09b640141f783d71b4e397c7ca405580aa00f47454055a04a37d47f886b9001a38042fb8fb901020e4c2d385a5203e194c0b49005092e1c246938d2d149e11ac27a87e900aa0042700c5a70b52186430b8ec5078e3e526f9c16707ce369a02ac0551f2936ae6d5800d1be638045c5405580aa169c2d483c09c031834b004df39bde38fc7148e331be639242fa86531b0220fc45993f49b5700346d58e3f1c52380404084911c5e21a470285fb007a38943fa87c91076028c1d0819d1c3a385c26683191c6636bc7094e2f8fda3814712c5fb1c3f00f41124e019b5637ce1488e049b5f14e40ca4dab89ca2e2e04c842891f31c2c3e2c8d511550ed6a4c8712824713146fa40f38d761b92006c1231f7a40ac32980f31ee2003480d87c51fea14e424d88f9076a40bc35c84730016000c203884d11c10ed63e28ff5001a406c0918fbd0a7203cc7b8849b205623e40ca8f21076a0c6c72148f98ca621b443788511072101c00088e0876b03cc7b8800d20361f147fa849b2056010c08183b48f8b003480d902b01e63dc42d385a5073a50d47908dab1c86010c25a8101076b59f4470400d876a00347fa84cb1b5e390a006c1231f7a23e400687c5106a0ed481580f31ee217fc32983931c022e2c72184d709c640bc35c87eb0c2238ba5c5c8f9001600043e2883d0fae591c1da48f9876a07b40ef88f91c8636bc7fa8df309aa40245c581729be71f1441e87d701e63dc447c8e4300860ed42488daf1be613b26d7c0f31ee2010c3e2883d0fae0ed424885a70b4a0e74a1a8f971e412e2e7638e0091f3048c7de902b0ca603cc7b887c5106a20fc20383b50bfe0e4c70084cb09ae3fd4804846b08d213d472d8f9b000a00e43f58daf0c22018ca2247c5876a124481580f31ee2238402188f91c86135c80443b581e63dc43c187730b4e16947ed86a9076a39d43e28b8b1fea1224a42801f0bc651147124b8ba05603cc7b88e0108d22e2c6d78e1f106a238402188f91c86059c8044e1fa05603cc7b885ff02463ef432983930b4e16a441f8405085e3e6c1e380631d92511410886110fd52e2e07983e11ee11f161da81231f7a168c2d483fd1db234021dac0f31ee21f147218df51fea12545c5900881e73b5c20f87830ee61aa47ed83b51fea380474684651c3e048c7de81f10b46077c2d48ee31a0234c421784571f3603cc5864ee38f061dcc3548fdb076a3fd47008e8d08ca387c0918fbd03e2077c771842f08a611547cd8b0f01e7397c0794ee38b523b6622c8d029d1b387c1da8ff51d1a40bc73a84a5092e390c0b490089ceb16a42d28cff0b4634a43c187731fb61aa473a4ed79c3e0ed47fa8e8d205e40ac0918fbd0ef61dcc2d2901b0ea6127429c8ed58e7a34ba70fce8d205e0ed47fa86b902463ef42488ed509a6136c70f901b1c86214c29c81032b593b561da8ff51d1a40bc81581231f7a38043bd87730b4616948048ed509c2406c3a985390e7a35642908d529c3f0ed47fa8e8d205e048c7de902b0ef61dcc2d185a509a6406c3a985390e7a3abc70f8d529dab0ed47fa8e0103da077c80481731d8f13d472f8f9a9d5f194c29c8400876b40ac746902f0bfa0e5c0918fbd0ca60e4c70081ed0b4e077c2d294350bd23c8472182150d7604047578491098e130480d8173279a397c46288cb1f3620fc3f59459076a4f3c0934eaf8b4e169474cc489290a005c2ed93c09d1b3a347fa8e93899a37ba746ce8d20123a4626c949e9d1b183470081ed03be145c27a8f9b1cbe580c0b94e5f8b4e16a46e647b58f6a20e247cce5f11f139d62298d2a9cb716a42d38e0109ea3e6c1e38ec90422048c7de83931cb537ce25f96551fe936ae0a08df48bd3) (ReplayFast.packedGroup 6 0x3fc239cc4b7093e3ffa0a4c14909110f1e25b84ab2029001e00385a70b521ce2003c0071b9218c41e3861502d20fbc71743c7878e1244639949f1c5d0f1e0038dc904a60f1c01b96188c33130c6f743c78206040430c8ddd0d9e0f1a6d5d3e92c6d31ce24884b109323ac2003ce5f000e3e222e4c6310d55001e72f8e6d1cbe17247978e170bc217ec0038251051e371410f8c730fe23e0c45a94031f41172618f85c8800f385c2f186310bf6001c30c80410536065c65ec2250fea516409046198b4e169407e8103091e3772309c1b32b05172670b85e51bf6184c72f85c88c27169c2d286b90d763774a1a83c68b9339b41078ead00c237ec2fb8e170bce17942f185e108d618c43098619000a18541288dc50092293c6398ddd1f060e543f586591dc2022c01780fd021a17241e346199cda37ec02085f704a2088c3f988c90c31184e2fb88c50c261866b2281711c5d185e31e86e28c2718c40b286148b93392c7c18393042a022c2e482a301f608543f583070c9a32f22e4ce4b1f060e4c797828f043e1fb43f586531f41124e60c844d17f90f1e2d385a9078d11ae30b86190c62124c71781711b92383430b86191d8a37ec2498e2f1c86184c2e485a70b4a00d46d594150fea516476a846b1bb93b5608184a5024d3b1e00f82409d8b390c30986170c32124c7488e2e9d6337ec6f78ddc9c87185c30c84931c5e0f9c0b88dc89c1b05a430a4d6dac12088a249c6170c3235b46fd87090c62124c70686151b5605040b28c0704a63722706c6170c32145c308811d03da077c70b81729adb185c30c8d6d1bba37bc2668e0c9adb124c30b86190b9218441908dab1ada010408181270fa61fcc11182531b92385e72f94871d59380645a86688927185c30c84911c0237ec6f784931bba12543094e018c2e18643188497095212c46ee8e011be61852249c4910c2e18643188def1bba126424980051c02107c6e24e0d87c6184a1e3cf0b078e3a8a6eec5a70b523aec1e38f8c9b93169c2d48d91078e36126e2c5a70b5237126d5c5a70b5236aa6c0c08b04e9349627a8d4098e716942d4808d082d2a0e0f881df01f120061eb83cd1ecd1fbe6e48e4b1bb91f2e7e085391ff11eb639a8ba4800b00140038e04824713246f740058f5a001c0028e4b001a1e0c3b985a31cb22a0c74581231cce17a473f81691d0a522c3e58e9d09ca1aa473c869d0b5a34c23e5c5f50e121ae43e388011631048e32a828d00fe17d41c7803f0fde3a741f18e85024639fc24d9465106a20f441b88690f9622d418d80a30ce239742b38194950710647338a8307c63a1258cc73d0dbd2a0e1e683e71c8a059c6c847ef871e12cc3e393fd28c91eb600680051c9239147d083db07ae36cc0b3900e80ab01545a647359aae15846ae424d853e0a1c77f40558b46169463b856118e5001e00681b70fe222d414885fb000a392c0038e0f00aa3922003ce4b01320aa43c187730d5600340db87f1116a1fd43e48291007a17ec003824d1dfe1cd4765424d8b46169434f93f50b9631dc63986550abe3bd202ac65527e9001e3c187730d5600340db87f51076094401e85fb1be6001c24884e109c6135c1d08f7d1eee3d9c3849616800f10646fa80071ec1001600680550c2a001401e8291036e1fd43e4824d1f82020404f873581ce3f82126c00d041e17ec01e8291036e1fbc3d682510d3e2a0c39a824d1f8e18fc3848d809507194c0408df31c86124427084e31d6111a63fb81b7807a17ec1488fd6800b015430a8005036d001e04c81f103be3d6c07b86a51505001600687830ee61aac0b480331be63a5c0028d9d1cbe3e341e98fca800b02640f881df000a138470680f716323f42002c5f5007e001c00080050b4e3d5430986530d3e0a649fa88b3107e1fac20386b908d2119c7be84e31a4938360198d7f1cbe0f5c7364b198d3a2a0e07385a70b4a2c620dbce970c2a015400687830ee61aac54181b7092213842718fc71efa1a7c70641b79be639cc70b869f036d385e32985f505324fd445c87c910aa039c7e541b78132169c2d28e9d053206dc1578c6318da11946394a8380aa185454182991ce637cc70b4a83801a015430a84e109ae3b1414c8a829d8b194c7aa83e31f692a0e02a861509c2124400685f51be62a0c7d78f55072a1a7c7fd946495071dcc02a861509ae138424887830d5600346f983931d8a17d47b086131ece1ae438493f50d3e22cc54187ea9d8b1a7c6df4eb187261fb43fa883b07423d847be86130d721faa74cc5f51fce37eca01842f1d1b22cc71fc83f0d7d385e00685f50f061dcc73c86a9280638fc70b88b3107e1afc2178e5f1cd9390e2d185a50fea1fc43e488b5014619c458fc1930e62165a126c4e3001a37cc7d787f5107609346ca8049163e55047aa4b1f872a519424a81671f6909361f68faa846f186402b824d046d2c665878b1f08ca2c6271fc0810bea500caac940e9c2f17d42d185a71b2a36746cc80810ca61a74a0188b3117220fc3e486bf080e215422a8d3108ca35125bfc5fb282506de0db85a30b4a138c5bf4df587ce0f341ef8f891cbe36626f9c4cb1be936ae30c86170e73394c1e38e6c8c2b1ce40064055801a36ac02a8e3f1c52185470e8df31c46397c1f38d789be70f3470e4d6d8b4e16a430c86171c160f1c71146159c9e)) (q (ReplayFast.packedGroup 6 0x814068940303e60d2c8e58111062609240dc906b01625234a2054dd8d460a5ca44873f2441534e09f91f2a947528c9f854a580c651e2a45c2e905ca2fcaa44cbbf05e23162a3fc20901ed51c6a388abd05e22a82a38c2f305ea2ebaa32c205017203c2a28c18306951f163e28712a89703441625447829e04fc918541f913e22fc3535415983e0bac5fa54058d4a487a9ffc1d703c603c28e4c20503710df603183c2829f053c35287790ee20df48e482971776092c12a93ff0c1a1d5463f83e90e7e48ac0b8906aa7ff0a5c35286310bb2183c37793ff07be46f28e4c5d9280a4724a14841f0836507aa02c6a50bae2eec12582552376416ca0294032a22473415886552c5222cc9ea880b23d2106c8e4c3df23c90df635287790ee247d4a0a827f2852475ca0191c904964fa459e836306fa3082a0acbbb04960954a0a91c8a88b060c18a834aa7ff4fd418a93fea86b0f6c9065429a8520a5c14a90faa85343bc14c91f4a80717642eb9402a83f1de43b8875923e247d434f8283239a022c76c8275058246ec12593e918422cf42b3951f182950562eb948720d1504e09494118016028aa02d1f521de1a7c5dd825520b6544415882c1239a19547cb87ff2c514fae5df8b2f06c22eba5d6c2ef18a9053e0a78bad2103420414b829522454206884829925b12eb684085d90bae2eb49f59403858208fc00e8274975b2eb412a87790f061dc47869060a7ff1de41a4834b0582024c13a53f598fe31141ab8c54829f0b0c0a7908127db487c14b91eaa10319cc5d6cbbb0d3e487a339c24b23810b0e3bc877106f9053e31885d90bae053c11f86972a220194036844508363c120a7c5d70ef21e0c3b882c10586053c1a695b70482075c0448f0d002603e4061414f85824fac5d68255029e011c830414f82fe0b049f58bad04aa053c33993ed0d3e420494453ed969a575463f50818d3e0bc4b1d92a28ce709549f6414f82fe0b049f582c30bba1e143c180ad27da19cc0a7417f8bb6175c120801f061d053e0a7908120f5053e3c2878300c200bc0b5814f022605fc08d5081a18a420434f833518894fb63bc87830ee23c348454bada7d22eb29f5d3eb052e09fc94453eba5b20a0c9384bad965e2eec5df8bad0d3e0d6c96c53e9817252945f98aa905da2eba750c0371d414eae300966285731b0415c4409807a1022897d5f12b0143e63bc95b0a1b70a34a1445198aba1462855c60128092c662fe8b189b6b1e346da498f8066263a818c5f52c091d8622887609d3f010474f502fa1f244ba815c1fb2ba5409e29094109e1b57e49ff4f039e1a3c0a77fc1fb1dfd3a462b08e909b8700f46e150258082088a706c49f1c19358e1c38d62990f083c6435021807e0e8280dc5ff27b540262fa9402a00b1584ae44fff8b2253aa7fdc44f29b93fd62b294d28a7f159429f4ff18b364fb27cbc28d1f2d37be2488dee96ff00dc5bf4d7b8c1a35ea7eec53128a10ce61ad8338898b1314a3f4fdb8b0e56d27ebc1fb2a913f1e2c295009f87161ca994fbd871e5192405c2131015230610788c090671e7c41944d189a257ea764c0d328e137766ee8ec89f3b075c0f180f69f370fa41e99208932b265416882d712c526564b882cf132908be30384b5045d3e5e03f865504c93e16304949c9ef3187c31087889b6b149c6da4f438b063d0a7b8c6ff065d3da61348dc69ec7022c043875c9e9316d4ad1843a9e8711dc7a0c1850aa93cf610385c09e6b17942ee86409e633cc41f083d525ed3cc685583c9213d3cbe0f081d90375345e00f81552bdd2c0e5818f2f08a2117468b4f2f96062c042278b249607116c22c844d16053cae31383c29e47019c0f94f2188a2336278ec451196d3c1678e8f211e1a0f6c7824f219e3a3c0c84d83d321413c767908f0d1e3a3c12790cf0321313c7678683ed25e53c1678293109e1b0f847864f139e260f341e493889e274d541ef933e9e1b0f9c1e7933a9e0b0fb41ea92fa9e073c0c86183cd214d3c0e1ef83c9215d3a861228ea100e93c062d480d303e53bfe2b085b29dfb223c4364efb8b36167c6a34ef78d1a17c2778c57d08163baeac885c503ae076c2ab8ee58ef24f5a771c0c908ae3b7e33c843a9db3022c13b4ed78ee21de43a94ec5841223d4aef8eb18b4a563274cc2052ae937be24c84b1095e3df46f78f609d2305ec72145198a321c84ab385b09d1b07ec0d14e7583fe1154aed4e4383f60692717c1f92a95385e7e38e4b1e050c1635d83048293001c1eb81491cea001a706c1032ce137ee27a960e980330042908c029b8b169c2d286c7091d1ce602093eb04451866081961482931ce474880071bf6399c2fd8dc50292010430c8f610206584a6e2c6310c2a059c6e24dcb9b962e1a6fdc7391d2209447334ddd800e0f4c75b4dc98ace2e3a639c20f1182512c40541498292001c63983cd1b8b0f6c6c64c73800e0f342488c731bde05247b0849902e23d9a639c1490922001c39c8eab1efa12947b094850bc60f6ca438d8c8e730f340034149892205242ed860d290a1ce474e84a51cfd1ce600381490922176ca42860d0e72107c20c8c73094a37120a4c491075205226e2cfc71bfe40d414f8e9898e717ec6f28faf1f963fe42178e8d2809052624880070b4e16940a4849107b6367424c949f1b451ce639c9025094a) (q (ReplayFast.packedGroup 6 0x569234bcbad02ee029414782930cc61dc4175820d0172536ca858b350b8e156c2be858b17ee2fbc3c7871902f65694475884b0a8214c4a4a4663814a2eb40bb94dd0cc6082406885dd0f0a1e0c05580b5239e1de43c187711e1a03e2331d4dd0d2a09f4149828f24ea500c92182430cc6124c96c4663a5b20bac87d4177975a05dc106877129aa1a5a195c0b91759069e18f877129b6107c09f860e82ef029476b825101322eb40bb81a718aa31dc16b82010f3e30d4331835106560e2c5a6882f0fc21bb4717836d18891bb63bc87710ab615ac3a986ed18c5198e3bc87710eaa1d6436986ed0ab6318c63e85272bd23fc20d3c2f12a6a314c0d3835106562d1c0fd95350d2a312c229879b01a202642ee87850ef21e0c3b880ab016a3ffc626856b0b6a226c10493bb0fba07cc0ba8e42834f54d434a8c4b08a61e6c3bc87710eaa1d6436986ed0ab63134a2385271c2105de0528ed704862eb40bb8c5518ee31fc16b82010f3e30d434a8c5d034e0d441c5882f11420cac5a6844d1fad0cae2eb8ac8834f1e7c1008c7f01321de405c8b4d06c215b41c5882d105e205c3f08e2f205631140e5817506960bf41958c3e82ef093c1218251013217cc33a82f12a6a314c62c86950f36312c22980b9168e3f5c0fd88991136227c42c87dd117e1a9c33193eb06a2069c8158e91008207340bb822508724fcc20353eb8cea54d434a8c4b08a61e6c7eb889f117e1a9c068877927d60d6c39f8c41285603e4a16925b0c12497aa16c7790f061dc4786542b83ae03bc1a58315218d4fae7eb889b0fba02648158e9102f231446208dc7280648f29f4c04104413b5e5dd95350d2a2ec45d7879d01322eb42eb877127d20d4418f8ac9165e07e41c5882f11421f8476b8bb929b615f42ad94e7176d3b5e22985b51fae156c76b8bbe9593034410280a703560dac564868ea7d350ac5dc8bad17760b0ca4493e927d6511c31b9471285a182496b5471827e4ec2a16c77129b6162c96d86db176550ae5dd82c32a6a1a545d8845327d22cbc5d7948927d650ac7eb50fd8526440c148940321f950561498291221d2b263bc87830ee21dfcb33942c834f15b47eb9431034d053e25c8260816302c40a78bbb15920b6461a4badabaa51c45dd8bad15914f1e068947ea39f56349e350fb97d2114c5f850eda82a0b8c1738cf8a05f43b487d40a5827e02927cdd1cf0506483247bc0892c090bb6901829921e107d614c920c816358ec17682d505ce2a8a052c8f70162534c05294dd01a21a541a885d903ea03bcae4940300c2592c79581712c9a3e6c1e8920a83eb53740689405205e03dcb3783e903ea0834b35948a91ef501447b80a4acdf487c14c90f4a9a704fca694cb599f232d467986ff0f2e4fd2b31c47b005d596eb2d966307d60f7482e5663a3f60f94830565ba0c648641f091fea9bb537417582d505ce2f12aa8c18f069d534e052940529ba596c0688695280a029405885dd0f0a1e0cb37958d2cc60824a6981f3009e5542a6ed4dd17e60b445e75057a0ae092c833548b8926522ab37c5d90d2e592c249966b85c659a666d844d19e5599e0348240acc70c7c30751c3a0c609248e1565babaa0292b26d2290506474a87dd1d7050243eaaa5c0d52a9543b614c828321d9592e90f964705320b046c090f4ac8f487c14191d0abab591c47b51d5a3aa0e2aa1ad0612baa47ea8eac8030e254166a1a828323aa47441f69058ac8f0b9c17682eb155136d637f8db4a76743449d9909eab1b078cac682c4ac8b01ac28383c4ac77596c57b82d115b9537617182cf192d522e60c94dd17e523dea4588f7156958ae9c4869f2715584e34f9312ac1f584cb0755338ef21dc4a995623a6f61a7c9be56138d4a1a8c8da560fa3321a7c8cb40a5814a584cb075619a44e092c8e156139776315417782d7159230d409f9612ac2f19bc0f956138d2a31745dd877f18fa05740b880771e5618f4289920b075a31b2b07c0a518aa02945dd82d7186a0bbc564960981a252f2b02c1ab018557be9fe88e0ab931e143c1944b02ba07cc04995ef28955016ae494052461580e1e59206abf70804a6e55ef86821a3aa1ad231286a41a2aeac3cf240d574e43b8844ab931a8c34f921cab6b56041788c4b075a313aac0d581176156c6a6c953baa7616da34bc20d0bb2175ca218696814b04fc0525575841a171a052d575014a48c2ad6c8d111ba2054418833103860e2a46cc84911b156361a080930d1d560e1a08276ab030eb45da55758c6e511aab3cc3b05e22eaaaa9c1fb27e955460f493bb2a97022c1625549875a13faa9ad53505be0bc45d45535975e0b6c61455338b1a1d4aa8fc2010a565372a80c63d1775534ea6994fb83d203c234bc0f901a61a5aa75d4b5285750ac41954dd8f3e5544419544798ae0bc45de54458e3a524aa20c0d301f1053e0a782e105be2af20a7cc2905ea2aea058c14f0162511a9fac52b076b0ed42db40b1816218248f982972882315430491f327ea1bbc63f53f58ef21cc41b093f5288a2d32a20d4410161534e2ec85d70f0a4ffc0788f0101a21a5aa20c609014902c63bc87710eaa02c4a6951cb8dfe1c4a72ac6ff1ca90296351921c8143029400080a081630a5ca6e8c7f27ea1cfc62a8bbb0bba176c3c287790f060d8417782d7169a2b2461a95b70306) (ReplayFast.packedGroup 6 0x8043ce82b129da1a2ca23875f0a5651b444e88d52396559a55dc57d0aa112ee381814b0ef21dfc43d88170975265e4cb8c790a3e31ba4cbc52b0a4631aa3afc6372a011c56325824f244d1c4610c82172895192e3bc87830ee259d478682d1ac32094416844bb89fa565423182fd0da10b461219264859f11e4a33414d8e2a1d7c38840a59576053405286890d1617642eb966b2cfa082465f864b0a6214cc1df967b175212ec30482cf05c60b445e58bc7075a54cc7cd8c3905261b6c9ab42cf814a12ec304868b029a2aecb3e966b197e14cc5d4967b0bae1a2429883bf2936176ca99857d1872121c36d8997059e2fa45f69495075a4d0a4cbcc8d1922324c1d6899697535a0416782d117d52aee2ed80a50d121a2c0a689932cd6526c65f85310a66175c1df8c37097618245d495330afa30e42438c2505ae2ed4ac08bb315762eda612cc2b185e30b461883ad15752ea66258c4f189a54cc2be83ad18b231442438abb8db6265e2329342932754245dc47b3ace62b1a25dc6ad014905360a680a50d1659ec052814d0d1630da0a6c0a50d121a2c0a684bb0f660b8c168968e8f675a0ca6044bb829a0294344868b09761ecc167844d19191ece05286892cfe053225dc44d18950536052868b029a1ecc17284bb15751ece0a680a50d1612ec052868b2c9512ee1049646829b1e5c052868b097618f40a682d704024fd437f8c24829b12ec052868b0d1218f429587970b361de43b886751852312c4c98997070a032c5d48c590dde0b0cb21875306a20db40fd855b188216dc7a48179113a226444d83af075a1eec46a88590fba555474681a501fe020401d87b3239605325d4c997132602943448c4b0d1630a425d9639157614ac10487970d3217cc33a877f175231340a0940d0b5e226442c952b07560eb4ac58c4ea81b156c2b6855f168e314405c818503752ea631e852b0f2e1b6c2b485af113a226444d88d510b222f438595550eca1be437d87450ca6503225dc0a5175e080434487970d1619d43bf8ba9176214ac2db889d113221d446a88592a560eacac081530a2614542978463176612ec5df82c306a2547a25dc52b0f2e1b6c2b484bb079a1c52b4ac6db0e915a0e2d59683089a0b5c625567f889a2fa2b23c5d92c8e192cb3f569381be07cab48c1fb15295a3e2268bc69d4b236c1d6814b1d49591e2ec864b2c8d562e0a9958aad1b054c29795a8ad171e5caa94abf889a2afaa9ac5132a6a1432b43c08f04e930e661c968705a20b3c5fb568799360b8c5e94c3998722efc16b8c58ad0b4dec98783cd266d59e62ac81e10a295936b3c964cad0730ac2268c32ad03323c1718bc8acfb5a04167967cad0332541718bccaae355c4af6567f84fa0a4c944567d85a22fc2b3dd67b05c60b3c64c567b97a20b445fa567984fa0a4c9474c37977a315c16b8c36aceb418c12890d0aa1330cc16b8c52a0ef09441219076a4b7040c39c4b4b86c22d2a789cf1326560f4c97f46738ce6496aa60c44d17610fde31e83f6a4b74874121925aa38f5444a60467384a219ca881c2550492093c8e3502fa20640ba2c4c5892a1159ce62982dd18651ebe3d780a2ace31e5c2db566bac72592c55dcabb05c60b3c5694abb957a0b5c55d564bac722a8455182d1155158e6b1c82e505de0b646145639ac720ba41698bc4ac77052c27e554baa961a3ab10d4310b65581681e912107ce4442af4c0630889507e22c941e90370e0c381881b2a8557263c885690b6556c62be85bea9b3075c2aa4295851e0a5487b48278ada0d84a7546a7889e1e5431b85230d4e209ca6c558d8b1616faa9ac155091953b622c8c330d2a113c62d54e79e264c52a71d201049e4282a69d4d304aa094483054db8aae15440c4947aa9a7487412790c2a9971e7ca718832a8db1e6c2db541f8c6e507a9d9c1d1087530d6a3693b2969b2d34a6e953518aa0b5c61a548ba0c247ec1f3921ca91314ac22695faa83f14aca0f5471808a0e827bfc04509223dfaa16c44f19b1507e3cd941f0b6d50ae08a81f291b323641fb40a58bbe0292a01c61d076d4fce159880aa7d7063c0c3848c9d43015c7504327864e318a9e9c65327554f1e9ea8f96a77f011411148c3acea1fb2413c8271185473e29486db0e2943f62c594ca9d973b2c86250fba18a4e1c1ed933c9fff195433688b311764f543fb93d304413b5e10594d49d974c4c1e7933c994707fc29585b7277e03aa631c61d194522fe40a83308d2f228442f85af0b6e156c0e294ec82ef07e41b088e6814b05dc05288bf048643f405288bf049e09440bb8bad0d2e315416b8c350d2a03445648c7718c6549a708c8831055318e3cf820118ba113410480771e56318c7088c6c8d2f093c12882f10d2e54d434a8c4b01a22b2462984530f3619d410480771e56318cada8c4f0a3e5364422884910b2227c21d81c50b6d1a5e34b9534917f22fc5a64e118a3e56c2631c5dd0bb61e143c1877f02a63b1428985150a5e044c2464c458dae1faa5a6d4dd2a6a2eea564c20d01ed22fe5d68177278d1a5e0689526834f00f40d38eca8cc700f405081a7ac4208820bbc0a502ee09f4149828f175a198c34b8243034e49d4a0192428d2f2eb43318177014a0a4c14787710d2e2fcc10680990172536ca858b3d0ab615f461081f9182a1e4c376c17b2a36))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c64a56cd97c60d5459e56a398320b7c5e6555f9f3654cc07c8f0109751ba6aaf853485871de43b8875505861ba43424c119822148c2958c0cad3f5a7c849908507be422ab4fd2bb07da0f9c95c52bba5760f8496b510185124402879c21b2d4543c687883cf21e51b3e367969ead97010482356c98c02088ab63c605034d58be020962ead8b17fca1d566facde0a4c89182912cdd183e377860ea5874b0c96983d325c549f63bf862702ae49f2b34c17b0ac23a32a16d66908b250b2196c6ff06595b0e2058444834f0a1c0d344f98dfa13e25b2d6c306ae0d845b256c399a60d545d056c181761092b5fc26906e20a9ab5ec71902f6159c2a0542ba8560c3ab5dc0bb15915ae61348369054d5a3e1ba87790ee21d54b4786e928dd513e7eb944f067530fe05d82ae859f0b3c2978c3ead5f2a4c57d5699ad5e0bd4b4c56b78db6149c2b494a8ad6b0dd415756b3828a06fab58c14519252a4e5498a9506b62b9ab3fd67f164d2a4e1ab836115255ab635286a32751581eb0396ad19c15abeb4c82dd19615ab616e8ca0ad572bbc58782df15ad5aa61b4834cad4f157c5b756a5840216dab3dd67b15f55a8ea15802ea1db1de4876968f0d091f7e3ef80ea876b1e5c37e852107695a8616f8a90ad3f0464246569da62a4cfc1e790c6ad370b845a9569999f60b8464d56978dfe4752b47c3750585500e02d9402ad0307fcb40568383fe1bfcb40c79708b64fd2aa9c797089a554ab3dcae105be2cb2b3cc2b318e5592eb25967b05ea59e2b25d64b164959fe65682dd19e959ee67982dd195559e61708c94aceb113458356739e422bd2b25cadb05be2bd2b23c7790efe59e215ec0cb0579590e1cd8397084955c62b69570a8571e143c18111285558e61b982aeac470834a78553baa760fd2b10c6a327495866022804122e556fe3cc838a99832dc4660835b19ed56d63788756ab474b6434f92d6aadf55bc352869f218955be86186a321b953ee0698444a9ab1e5c3cc8cf2a3ab1e648ea465b8ef20a8c1a5865aa4a3016402b9250a937588c35286a3273d51960cc8662a887373c275465b8cb609e2798cf31217e4c3c1e79336a83f42fc98783e726f54ece3048c6ca4fb189c1df4cf183b253ea661ccfb16e60d6c6614b7796ee158467850ed86ea1ba496f4f9b83b23e6a68bc2190551338e4c28d1714f92616295898499bb33742918ce29def02ec07a4d178a3e29824c2c52314b10aae155834b04f11a1e023807a810f022404381f285cf0b9c19886870d165752325cab3089a2aaa25dc06707850b9e19880a50ee2082417382e305d6192c34386950d16034438890ed130a51bc07b8d17181e535434582e305d61a5460c849309762f6268bc2090f0a1dfc93b8d170112577a6a5c6fd075a4ecc27f4cb58a5659f2325d6090d0d0b9e104877105ce535432546a78c7a2fca343c6871699192e1739443014a1a1c63694bd0662033c06680d31e5632d482c42e7814a192c34c8c6d06620b9c6a58ef70d2a034438890ed130a2fa45f886a705265012353c07104121e1433a941f0d4e07ec5f68b352bc249da6a5c64b2c123bda65ac65b04e9192e3438cb500ee2d3434a8f2b0efe33cc6a58bf3014a31b40b8864a996b1a1c1988b4d17e643b4679869501a218f4a4d946516e607ec65a5059a0b209f4149929524fa0f6c83e556781e203445a64c119836147c6084ce38a36338a66ecceb0a5233726a5c5172b3e14ac28f8d4aaaab1134506553383ae55baa80c5810aa153b6369814c9e9307647a454458b36511477f54e7873a579453a54c18ada5884815549b8b56124c226949985c6336aa4ac283239951461b5830b28a130de2c18c36930b525450c82e31309525617382eb12e9511e90c824324ad41c6838824f2381503622683ad281a16daa19c20b21f95036ad1952aa4cb116c55f471580420f0a325c71504aa192a198c3310d0f1a1c05286470d593c4e78994e6a0e7093c839433186622d32401c1f906c2239c4018c409ff73cac28a44fb875a13ea7cdc1e901f104d605c859301ea03dc7ce813503760124af14f4983d203da786c4790a213bde34c8b4c9b1302e407b4c938b2606fa648c65b1b0131f6a4c814c98ef167c7fa871918df220c4574c6d8c3e1902635c6911ded12ee100879f0a4216dc25d889c859f14bc1674c558416171a628c30b069531063c686db0e1d30fe5d485f0986f11f47a04c31a77650ca617c14b2a9130b60c18d888977235425d86d32b7d309631b91ca8ff71fec18341578a2214340ab83c297530e741cc850c935b086c1ce86cf0be1269e4d689af0be11d7e4d289a70be10cc6345833118fa1a54345833118ba2eb40528c55184a31dc5d48c6d075a1a4c1df86450ebe148c9a3817128853096100879f0d2a1a2c62e844d18fa1d7c9fa86ff187d0cc63458bad014a1a4c322869506622ea41df8c252b6a0bc431d8c4b089e4cea612c6930d2a1a2c5d6833117520efc05286452b022ec422794470ebe4cea5d4c2090ee21a3e29885c686632ea41788c570d2a2ea41788c4b18a618ec15894ed0662313c37e852b0f364fd438981c511b6217c7fd433197520bc4629852b0f3618ec15894ed0d162eb410480d10f0a1e0c0a992772ace1bfc8e593f511a2070c0fd8815168e0cc4adc8181044e1a3a5d4cbb9175e) (ReplayFast.packedGroup 6 0x37f44704e9b808a176c2f98e9b1baa0a7c14282611886124425984b91f023e4c17f8e209d3716742cd8e9b11c220d441c883f112236dc7c0841d1f263e8e39e85709d3712e40b38e2082db175ca5296510a023a6c73e816d09723dea0b6c0450bae594428080632c8a238441a883d107e1fdc6db8fad087e05b46f18c871ef7059c718416d9ad6177c2ee859d0b36011c046802f0a5e14c40b68eb11a513a6e2f9859d0b3e128435c846d10de20e41d093f1008a39360b38e029c7f17cc2eb859d0b3e3e7c74a8db1201a594402285011fee128435c83a11bfb52cc2364db78b421674329840090cf012c03d44038102100a427c8671c9a213c7bd804307c20f7c1ee83c91b6e40b48098fa30c4659442808ffd09463d2c43788390742181c74d484f90ce39342d0884f1b6e0fb41ea83eb006a40b47d190130c16188c71f8013009e0f146fe8e9b0a0203947fe90311e96127c811841920663f1414f9716a063182c2d0859b10d62184b1884609c7f16742cd93c12e6a124426084d32e7637f2427c8671c9a012c8198e3f1bfa213c80997350bae182c81683d30d3a3e8c03196510a023ff4818886f10c55cd681985a10b3a4f0420d849109823f147fe8653080220347a5484f9c7e37f402590330b4216742cd83d11f461a8c20d8fc50ca61004427886108c20384b7e50319e96127c20f90229c7f219c726804b206616842ce859f2e6a57f49e0902d0bae3a6c1e983e90d3a0a7c7d1901300c659442808ffd0206218c4378f4b08ea127c2e99023206210644598e3f1f89218e2d0859b10c61184070807aae6b219c726973510c65cdab9dd0231ffa5ce60cc8f4b1dfa15cab9bd0332e6316842cd9730ae6b12442ce859b10de22447a58ffd098e408cb95c1990ae53d2e2ce859f020611ba794c4031b5f20fc4454867a0665cac7bd9735205a182c4338fc500a24f042d0859d0ca61004429886f2e6e222c2cd849109c2133c8118ffd0ae236bc3a18f29062e3d2ab9bc5a10b3a20fc200865320655cd64338fc50b42167474d90330ca6100441f88b32c515cce3d285be90cf5cac7bd90330b42166c20d8dfd10ce5cc6351972f81ce1182433c8670fee4fdc74d572d8d8211d2b95d72b1b6e0f740b39012ae570fb41f083eb205a3dec9e19012adf71654b7d48058ca6101a19bc607066d084e1098804a9970804a65572780da5c9ab94c20b0b815c9e31783c2ab4f1c1c28943438686569ab90c68b27c25c8416357258bc21764323560b8c0a582ab0bd61727c15c8e1d68d1497070eb45c146cb8d9a1b2c3c4572181aa09dab8fc24318c512eea3c8623097601b49f0571d8d8a1b0c3c4571b83ee0d8c04d81a482871c642b18744826704cc0a194b6acd30d84b34571983d21122b8bc85527ce1afab8ac7a50d615c2e3cd81ff08be16dab55c0990105581e027961e959304dc5e78ab505ba2fca195d6072d550606a9f858f06565c2c0c08ac917595c4e3158788840f3de43204181840e163c19581e3027206ea09bc13705ea0b7c5514137978a0b84554412d826e04b41c494b703e60604a9c5711abe200bca5b806105955c3e5fa8ab705ea307ab86c21705995c2e1b99709827206fab76d6ed232d5c1e1cd839708415bfeb7f8442a72b4e549954f3d8b1e3cf238ac5e70e295c1628d8a50aa931bf42919548ae0713c427486eb091d5c0603d805d00c61122195d53f01820caab7fc3c500ce4f5ab7ec06300f55bee1bc875aadf31bc42c8875aadef0de42ca8139018206fab7ac3750eb518660a4800c8257181c2518618824b04ac0018124ade7188c32256f1818202e40d456ef849e370ab14c653052658a2599c35716655bb68b783cd22f95a8e1cc96a2add72cd45fb835b17b533061ab8ba496cb2d946604b9d9a9e35742b38b9ca8d730742b38b3a995732aca3556a997a20b7c5fa50278aba409a136c26d2d513c363828f0ca9ab1e54a6a552b8d0654aa6e1c6011b8530de3938c36a8a31ca4a2845898e4616227edc72b1fb52d8e3008b628fab040c3ea5593ab36564a377c7790ee2187c3aa86ef0c8d5ba60a084f0ad47189c2f8552daa5a4fda61fc2e706ea30fa87fc61f0c161912143d0ff2d46448c143921eadcf2974536846514994cee99d92f307ae4c4299dc3e307964cea8fec0631e5546961e583e307ba4cea24acc4722e212bc24a91a4a273452c8fe83df22724e52b72c1e10aa95b8e1d096e18ae25b3e4478836a72b4e5425191b6ad53062cb545139894212e489c8247234147f68a591fd2d9e091c98d932aa273128425c9138ad9f44cc8a2824722ed44ae0218045226d328616b82f1194143de87b912aad9b22ec2e556a3a1fe4a2211ec629047932aeb6782d705e232aa402c659100a202a664cb7d06aa3322a35d6a317e1474eb668bf2a203491c93450ffa2020a2487f5101a1ea0a348e850f7a202474c14690f6a2574a3c89582872451235e46b946b1f2d5b7e10496dd99e205ca9c9cbaf2bf62ee28cfc4b307413a9e0428ea6a20712642559392a0ef12c42548497233d415e881907720ad5b6e90a880b23b15b6616d82f11371433e314823e8a17142c2ac509da13a411c82684a120a9427684e84b90946433a84ed0a5094a4272b6bc8c92dab1ae437251fda3fa44cc2529204ada7148c2948a3eada30c840b956cf99e6)) (q (ReplayFast.packedGroup 6 0x1a742fb8f6b01121cf47af8daf1ea60fb46c596530bc6132c335486190c2214c42783a707be003c1e983ed1e9a3e4c6c7808910c60ea2430c85307be003c1e983ed1e9a363c26983a890a7213c1d383df10a62234439886101120fa47f5488d87d23d92439c853074e003c42783ed07d236847f583a9083212447d9816d101a36da430c3e92005214e1f483df1eca214c6f48861083e400a430c84f074e0f7c7b2869d0bee1cf46d7841b1f65214e42783a707be3d9434e800f0b42166c1f68da10752124426390030c2e2234430972e90270f4c7a647b987da362a335c59d0b3e166c2808dcd081634842998d3c8c6b0fb46b94571ac0235da234c8910ae50e9e1f4900d07da05c46d84317809e4f02086ce3d0962400a036c4a9096e38da007c84f0bae01b4305800f20520f4c1f683e91f3e36c480696531fee3a5430590290be6043480e841f083237dc7df840308d2215a086c6b90b3a166c24e816d10e621b443487f7111e23142b8810d0e82391c18e8f44801f182c2ed85d90be6175c2ce859b001e3a3c1d3900707d60f446d68f9906fa0e8c18b84190816406439e84a91a5e34a43d185be874f182c0078e8f0bb617642f985a10b3e0e8c18b841b083237c480c829f007a022439e8ff327ee1fb43fa87f10f561f2444988b50c2e19c42e584b70b9e1174720809f098a00241db8f98862f3eec3298db710ae214c41f87f710de224445988131e7e0c5c7f983a72032109c39e861727b612dc13d82891c823be4a4794f51db10e9e20f93f71be10c5e2ce859f0d7205b423a84a5020e390418b8f1e801f17cc1e983ed07d20e9c5aa8089001e364c7db8e711f66107c6ed866b02ce389a007c6b9072a16742cf86531b6e215c42987b90fee21bc0b68475094a003c00187e50c6a5b246be8e4d1d052d5634e85d90be6175c5aa8b611cd636dc6d7883f0e7a22cc6c390ab083e37546b996531bd139ae6c98fb32ca63e026d7c6531b6e4f243344d879b4a3e4c74d965096c31a747d68f8b0ca636dc77e883f27b222cc85590090cd2378c13d82890e7a107c6c08ef2910f36dc6d78616874f0fa41f683d30836221c1d3486389823e2a1d3c5d716aa176c1d183a70832218a5aacd7d1cd63a0cb298e7c90c71a745b08efd0816218c35d8d872ca23a6c5aa8feb0d9e3c626c3cd9b0d9e361a77ec3bf06fa36842808d9a96c337547c9829f16c1218e4318da11b36140424348638d3a018cb288e9b16aa3faca4788631c6e23249e64b558e7a1a742808de3053e2d5274dcfef0a02400a443c69d07da0f4c2ef85dd0bae16742cf86b9074e022420c8da51f26018c1be8863081e21bc443802e821b0104086488781fa11d2409c29d27a106be15081ae8997127425b8f5f098a386a036c06d109d100e2d0859d08050bfe26582fe8c2f16742cd8fa288130a24142416d8b3a167c35c846c80db175c036816d07c20f7c1ee83c91b5a401c7cc96510a023fcc2cf86b90b3a128423688730fae059c72080432ca905b60368f6f07da0fa46c581711ec9043630b889680db05b47ba8e6500da3d341e883d51eca362c08687ed0fea1fc441f8865116a36dc7a997311ba20a4c204845d0b961cf444344098b42166c3518460821b3dd473282931182059c70d40898b3a167c35c849d01123bf423640898b3a166c39e849d0ae101b60b68f751cca10247af86b900da386c2528f4b10e621b443487f710a223146438db7279a37444438f5280db05b42048f5f1eea39942f980891b1600dc4098dd1021a01b4754824528421ae42ce859f107e21a46db846d1ea61274443c41d1ed5204e01b86b90b3a167c072829f27ee1fb43fa88690f9211d4005809e821b00dc35c85df0bba17cc0268e9b0fda0434017808b1db60a24112410d8d7216742cf80fd021a11d4783887310da204c4288225060e36dc13d828906663d4ca398eda81131ae47ba8e651ad2177c2ee859d0b32167ca5280630092221c6e88089005e03f4085847510da21446db8f53087e0562044d4a51ad2166406b80889d37177c2ee859d0b3e20fc4348db708ea3d4c07e8e3f811a00ba443c6b90b3a167c9fb87ed10d211b424b81671ec910260b68f751cca35a42ef85dd0be616644438f6507d6362ca5280630812386c024810f005e01f406b80891ba20a7c01e93f718861fd43f88f530f9222d404b809f1db61174b36408981120562204c16d1cca3dd42048293118110260b68e651eea221c7b284b10b3a166c3fa840911263e8c7b5440982da39947ba88871eca12c42f987ed0fe620fc4648db71ea610746e88e3f0e7e3cb4204810106223c1a71fc6e50ba653f2443c5db0be6175c2ce859b098a140470d9651078a55e40208d8b003e3aa4a3d8245092212fc1118f6b0fea1cf4449857082db177c2ee85db0be616641f083dd079238fc0b68da11f1e35bc74194a500c601146fe8feb110e0e849f88491096638dca4790030092043c2a4802f01ae0562443c0630bbe177441a883d107e1fdc6db94231f663ce421f88871c6e0124087840f005d221e6b785df0bba166464388c11bd209ec023808d110e57320b6c5db0bae16742cd816d1afa363c0228dfd1b3613142808d77078a12e49f8801f107251ec44884bf1f4636926fec59d0b3e37f20b6c59d0b3e05b473580451d363e2c6fec4a10d72) (q (ReplayFast.packedGroup 6 0x12447f984a1094a21ca593c59b031a05b42ce80910b3e34f42d08d110b120ee41dd850727b2299c53486d109220e9c007884f0f0a1a246a7845d163a37547808b27172a557474c83a90092544460996f322712c9e2ce859b02da06342d08d110d12353c22e8b1d0da20e9c007884f03262c9a6eac205164f30fc53fc59d0b362e542488d530b2e15bc6f88b608b13110c222877f03d214520c6c58902da0244007859f0b362c9c0c6839d1c42389c6a48a7f1ba9389e2c480911c4e16146de4e27812216240b68b27031a388434486910f0a167c2cd85012ca6351422e8b170412557a710c59f0b364f5c22181e30a023f1c6a4418d964e16240b68091001e166c6ad8d1f073206349eb8d9b03c629fc3918558831b02443bc85590b1205b45938d5b1a3e11043c283bb0a0e218c2cd8e2108ba16145948a7f0319388604885890d1205b459388630b3616146ae4e1b894a386a6adc8630b3e166c2c28d48964f1b44248816d0a6a0244710884f001e05b436885890db6166c68f8399164e29ec6cd4b2782da1b442c4884f0db602447108d1f0ef2356c2ac84410f0a0eec283859b08ba2c9c53d818d831206340eb8399005e02d4762943c9ab71a242cd8d5a964f166c5934e21801e02440b686d10b1212442cd839d0a6a1404240844329f61a24635892f08ba29da6e8c44329f61a2458b845d1a8936f622184450ef255f2431c5510aa61de4ac245898b42166c0b6884f0da2162443140b3831e02ca2c4c16d01220e9c2c2859b0b42162428b8769039253d468c8cd9199247526c3c5850aa11b460b6859d0b3636f46c3816d1b7a16842cd8dd1001e02440b68dbd0b361b449eb844303c60e642808d9b0aa637de2c08a448da302446de87790da211dca8046d18d121de43bf800f012205b46de859b148a291c6988c6b08ba120458696470ab21b4406983bb03ae063487980b5287a378e1d484249bab12046354dbd82da167c2cd8d230b3e166c0b680910b4234242ce8d3d001e11f49eb844301a6036c58b83c508ba188c6a285812b121aa223ec59f0b36295c2d08d090b3a34f452c877918d611f4a804a359de2343a0b6c531109e05b42be859d0b3e35042c5858d1a421b6c6a1416d8a6205b40488eeb0a62213c2d0859f146a16842cf8d0d0db636f468744cb8b4216742654d9b88864f5c28083b903c61c9c2ac4d1fac8e110a68acb0b08ba34aa393c7270e5617c2689c68927ad2186302849d0e825b52048c5a10b3e218468a840b012234342cd8d09109e36f468786db146b14cc67e48619a2a102c048800f109e16846ea8d9b1bee14b46de8d051a3e2184259849d096e1cf46898f7490c337542d08d15081637dc51a852d1a0a366c2088091001e213c2cc8d711bc63fbc43087a5027d37de6ea8d15081616842cd8d189be33fbc6f1c4a1094a3dac9e18e3c90c30e6c2a6848110c1366e6ea8d15081602441d3800f109e40646cd85a116c234126eacd15081602441d3800f109e375480c8d9b0a62378a6cdc3a708ee366c7f94de38b42166c5b08d009bab34542cd85a1081614c4048884f1baa346c391941d027d376e3d087889bab166c20585a10db637462978d009b7b1e8c39187529a2b05b42988d149b4b3e641e48f6e9b370e9c4278089205134562ce859b02da34546c3c52f1a5134562cd859d109e354436d8d530122145c1d38d1519d935de06984489a2b1da40e4875b06a24752689c3a9278635dc71883d50a0238825b0d019096612dc439cf6f2c0239022b8c7a50a07082c2e2416d8b3e16742cd8d3d109e35040b685331a4105b62ce859b0b3e34f436d95dd1a8502462d0859d0b3e166c048841d02da341c69e85b90a0634fc22e96231629140e2ce859f0b424f8c683416d8b42167c2cd857d08163422048c0910832107443985310b4216742cd8d111ba2039c58e809581a651fa048c53110e615c42818091012a105c427859d0b3614bc69483e1097212840b6850116c105b60f184490d120e9c007816c8a0721cc427859d0b3616ec28183e10a5e34a425c84a116c33dec6cd4b558efe10f428a4503801e0e9c43985a10b3a166c2dd8d1103b61404224868902db0f246368f98812321cc2d0859d0b3602442988d10812305b4280809103de1e14224409190e605b425f85030a020e6c427859d0b32166c0f980910a62299c69484b90b320f241f08e211b1e043cab9416d82da21cc2b8839b074e003c42785a10b3a16642cd841d16aa12847f98d6b1bc614c45338d1110a6103c5b08515277a01246788d9b01ca2c725b0c507087e07ca5aac4d70b3a166c447c5311a5105b64278603083a223c250816d10de20e49f883a1007e36f2447c41d109e38c46f18ff727e220f43fb8c871cf922361f08dac90e7213c2d0859b0afa161420585811a02218e68d86db1a3121867bc85f090a7188438285f08ae310442b8466b8f421aba31ac3c907c23e7ca528db08ae3213c2d0859d0b361034688852d0b1a33fc265cd130db634521d3c3a710a60f7c1f681711b150e9e2658853074e213c2fb800f09a60ea420f93c1083200c4028863507da364c6bb8d7d053e310c64344cb90a6132c2b883ed02e236922b8c3ed001e213c3358491096e0ea42b8466b909e17dc1d3869d0e7a185c4488893116e232ca0b44cb90c2214c42783a707be) (ReplayFast.packedGroup 6 0x144c288843d27823bc453b89c908ba24bc1048f010a92108c05d82d51349003e048806d031a56c4036818d0afa003c048806d031a10043b789ed0a1a1e943b6884f0b4217040eb820d0aae0e9c681845d15f9003e048806d031a10043b789ed0a1a003c9e0857d002600642e081d90a2607041e149ed8af656a4439c1d90b811c7e2f185e707720ef2200c18d00da16842cf84011de23432200c18d00da024442785a10b3e100438f86db10e616fc2e3857f03b64edc6874873909e1c7c36d818d00da16842cf87a314691c7e048818d00da16842cf850d19fa15ec2df85c10f4a0834685845d15fd14360c68ef100d910060c6806d01221dc4ad843a7874e12b425484971ed615147af43a79eca12842598feb0a8a400a0c6c06d0122003c2d0859f0b3606346848a2d145e0e9c368840109020ea42c0847708231c1c0abc72702ae17c42088550890312041e883eb1b1d12067c783d51b411006048859b0b4206341d3859f2b3e34220abc48102ad0e9e2cd85a1031a28b42cf8d0901220704200850d02af1c140ab41c180da02441d3800f0e0e188c80381c107d636b41d4804b0b0256a40f095928a1b166c2d0818d145e28b42cf8d0900da0244007884f07861c9c2f880130802346428684112a0114362cd85a11a024f042948feb09423d92200c3c300260df40368091001e118c23b93c10a1a3bf41f08f64877b31ac2218449082a07a4ad385f0831b063403683bd090211dc1ce8091001e100436893c10816006463584428da31b447b283c91f1d1b461e883dd1e991006036840b077a0ee40c6806d090211dc1ce8091074e003c2d0859d0da20ea49e08019009e17c4326871f07d6401c7d98de91d061004806471f8b4216746c98dad1ae635f46d8840188020a7c5b146d183820ef41dc800f0c8d11f63448c6c877b01b4048840b0da20ef40e086232ca216f21dec06d08161b4404883a7001e0ef4803862308f91b462cf859b1ba10ef6036840b031a003c1e883eb077a36f46c784c707510ef6036840b0b3e166c52b818d074e003c1de847d878a004c03393c108fa4f5a1dec39d0d22188c1de93d71b5a035c1d4804b2a6d0636036840b031916f62868f6507c23682286c3eb07ba362a0c6c59f0b360634036800f109e356c286855903c64f5c23e8d230db63bea286c06d10c6167c2cd818d14ae29641d3800f109e1de439384430c4621cc2c08d22888f07840f48ee50ab106360368091099606343bf843f8ef210f4aeb8510831b01b40c681e9276d063604884cb00da14443bb93b7021b078c21f855880db02442d0859d0b3e166c036810d1a7a3444223818d0a1a1444069876f163a11743578d4e888f0434048806d088d14362cd810d0b3a0244036859f1a7a168468884cb0772299c534800f27ae0634288870502d906362ce859b0319132e287850d03d21dfc22444478b3a166c2cf8d3d0efe519a0c6c59f02a634f2086c59d0b3e04346a0859f0b3a111c0868d430122213c36d83bb1a410436223806d01220e9c007884f031a124408684cb077221cc3208479841627b20c6c479012201b428881d90b8e1e943b885c103d21434223800f109e162c0c683b927ae190420c81c088f302442d0859d0ede1dfc2df85c703b611e49eb858b19fd11e6048806d0ede171c0ec850f073216fc3838705088e003c427858b08f11216ab2838a88f316740c68a4102d9111e04887a30b1a16fa086c20b0b8e1dbc3b887a30a265c640c6406d80da024408683bb8b165ca20e0c091074e0702086c06d077602441d3800f109e16640869575197e54c410687710eea1704089818d091a111c2f184190c82070680383dd1edd04360368091109e167408685bf0f4a1e8c0e0410d80da024462a806d0b1a0eec04883a7001e213c2ce85990ee21dd42de87a5031a0434089844927ae117424483b91a56190438f43bb8122213c2ce81db0b82171c3d287a30b16063406981c1821a11746958d550db6355a0c6c5a10b3a132c67f410d96162c8436d8b2280db0244007884f0b4216742cf859b1a7a34440c683bb0772142423c81db03de034c06b843f01ba2c74654845d1a9e1b440368425009a011c43e406d8b361674533859f1a7a0e742cc802f090a11ec08785f11a5201b40e0810d084a165c06082d318e11b462cd859d14ce167c69e839d0da2598c9e046d18b3a166c2cf8d3d00a2012c43e44798b4216742cd8d110da24f5c2cf8d3d031a0ee4533839d01220e9c007884f081a17c423c8d290e3e19146a8859d0b36167c69e84791a52166436d85291aa635bc3d086ca8e3f2d848038419095a3dba368c59d0b36167c69e8a670b4234441ce8091074e003c3448c6b08f234a4636859d0b36401c2948d50831b166c2ce85a11a22167c69e839d01220634224877f2b3d06362cd859d14ce1684688859f1a7a024400781e92b4e144c3bf8705088605b620685f0812316842ce859f0b3602440b6818d1a7a34443688501088653ec3448b1d08ba353a368c09102da16842ce859b031a3444533859f1a7a29a436883a7001e213c2cc85890a0a0eec1dc8b2727ae078c0ed81ef01a6035c58e845d1a9e375453f871f1bb537562ce859b092237546f893c1009e06ec2ca8d530db635426f8cdf11ebe12e47184df18942386a6eac59d0b36299c534953890e7)))) (q (q (ReplayFast.packedGroup 6 0x332a0e0c7492a7a56fa0b6c06d021a1e9400786c70bb6178c3b8876f0a2219040ec81e90b824f5c20c83a6821b042c00786c700da1dbc2ce859f0b3634f4a33859b02161674036800f0b3e34f42ed8769039204346a7816d08ba1364b068b1d2782013c07a410d8f420434676416d8b3a166c6a8859f1a7a003c36385db0bc6353c32086370a123dbc7f9852f02ce34a42518e40821b354c6a885170a5e34a44018b951882514446e8ccf10620d5cadf410b801e1b1c03687710eda102c048c443021a4f5a036c00f0b3601b4048816d021607042ed86c50d8e1b0c1038589039e111c086851127ae13543448d3118da14320e7c00f0b3a166c0e74207801e0704048806d0b3a166c20581cf8dd634a20e0c10b02da0244036800f0b36081c1de81c109aa29140e78c6b0816366a0e7c59b012201b4007810b03821354103860928ba34c4205800f0c1a156c3698767039e07242cd85870b0a10945c38d35013228d41b08cde838310fc0b68207077a042c048806d0b32166c6fb81c0877b0e741cd83991a3d0706635871f077a1c9c2f8841527ae07bc0e08788840f042c0b6809100da003c2ce85990b3629a46948a670992137c26a84cb07720e9c21f8c6b0be210043bb878127c6081a200c51103d207ac9eb865d0f11042e007816d02160ee422080910b3616742008a6700da34a43758a69081a1bcc2f8410b8b3a01b42cd8091080234a400786eb012205b4200859d00da166c694810b0882299c534800f18d611240f4840d0be21c1cae595a68217042c0074441812210042ce806d0b3634a400786eb012210042ac859b0b3a299c5348c6b08811566007860d084111062cd8401012216742f993d6880305b4048806d001e166c20588631b7a0e7436384770772140452284012b0e1cac2204401801e1a34b51860f080105b60b6806d0122166c2cf8d230b3a34f4007840b10c61334210450babd60104080945a82db02442cf859b00da348c2ce85811a790246281858b012201b42ce859f1de23482048c5311de2140c285858b01c201b4007859d0b323454344858d012205b2285c503001e142c26a8c548a1701b42ce85312aea3bc4585406d8a16140c036858d0a1501b62cf855900da142c2ce8ef11a8515662858ef10f72142c03694a70ab2082c2e385170ed216742cf880319c915662ce859f1de22e32285c06d0922003c2ce859f0b3634f44f685590a162e3c4d286f50c1a102c21049a58d8a1b1c7a0450b8b3e166c6a484910b3215bc6b8850b0b3e166c2ce8d3d0ece073c0e48d451a921b4c20594f710c63334363835b0dea28d43068b8a8ab301b42cf859b13da35242ce8d3d0922003c3698767039e07242ac860d0c1251746a2855b0816161c2128b8f013228d41a8835b199a063c059848b134928d6a8d94688ab3124400789ed00da167c2cd859d1a7a1bd436286c7081653e42ac8ca503c6530c6a282db181927b62ce859b0b3e01b469e800f0b0a16742cd859f1a7a1c8c248840b29b61b1c43149c9831e2696396834a8f731ee40368efa8f733bc43dc488d8c4659423dcc06d0d1f16742cf8d408a171a24b8e816d8f721bd2036c16d00da142c34747b98c121aa2347c59d0b3617ce0698b1d08ba4f8c6a7450b80da076c34745098a1622347b741c18eee1424086416d80da07bc2cc800f02da5c7406e80d703c6102c7e381c10885110630784208383124400786f50be617643068609087e14040598279038211047a98f6f1cca3b6c6db869d051220fc459966c88830f7c1f08ff31b5a128c21ec1671c8105b63bf806d03d2110428a800f0d8e078c2488fc70dea042e30689a480db042c9db806d021605b4b618501001e1a249d98779087a02cc431880f0d2a166c2c287b902e20c7c5b2969e8f73166cb06841f287e592a285c3df0f7105b6778810b80da12440b6810b27ae1114298850a8c1f18349e080190be1142e344868d001e16742cd8a671a9e5a8c22e860d0c122c7421284210172183c2cb410b873605b4348806d0922003c285810b091a1404015844918d62696304840e9027182437a46918d220ee4224440f9b4a0f7c409410b80da14c4248816d001e16742cd8d5102a62d5422483b90a16042c1c487b11d86359c1598ca88217003c0b6859b0b3a299c0a98b5508920ee40368505073616643c4865d0be218243548d4f08ba18dc58e8f6f1fe6103c10483e1094649dc6d68e410216577a0b6c06d02da003c4d286c70b32054c5aa971d02d235924d2c00f0d8e16640a98b552e3a35ac251849f1ad210646b8416da7ae1a242ed8c6d134a003c36386c90d6a05b24d2c5db18da14342ce8d550c7a3052286c00f0d8e1b2435a86a502db16742cf8fbb1e3e3fcc083847510da21446db902880db003c036816d0efe1434427c6c728cd14363bf8ba90d1a124400795350a1a18349e080192d451436007850d080231aa0b6c06d0922003c2cc93d7089202441dc850b0a1a10041cd816c8a1b16742cd8c5514cd142e1cd860d278200640b6406d80da4eda048d71d0d8e1b0c0f5851080db10fc00780910d8e1dfc5d4868d0d2201b42f8443f801e1834200c609074f0e9c7b283e91edd0e9e1ef83dd200d07067ba818d87be40a2048c77f087e132a036c77900da0784205850b088901b600c86950d121e143bf84910b36) (ReplayFast.packedGroup 6 0x58b4051423184623cdc13184b9063a38d2118ce81008a098c2508fe92c6a3c5c35d86d30bfe0e3c3d882110efa0e1c3ba838906a21cfc14e94230eaa1fb43f880fb116a406c7d88ec31dda195419a83030fd608c4645426384c63bb43618de71f7a1b1441e423381f6084435d81010fd61ea411983048d8b1fdc9fb8e808d87587413d82611d01098e1318e808d53169caab46918bc6176c323468f818258e2346c0d10cbb08146c446438f4a1aba2a9c0d12d7506260c4847f0aa518d61b48f688c1f026471745f3968a1ec20f5c1dd03d605ca2e0c6d90cca1d12181c6bb066a0c0a2dec547090d156630085588b3317ec10f4559807a0a7c64145558bc2176432143bb87764bda286c2192e1914261c487a50d161e22265d55d0371120624084cb054e142418e80828a13132c24080990551141e01d81970145141630096611b85132e3d884811cc6090c13d8f7307120e1c75e8f510ca63d5c9d544818f0a1dd41c486af1699111e29587970c7a08a48e593f511a2070c45f444183e2168c0ef85a90829104607b8410882b03dc58144118d5e2c0a1dec3bd1d15103e5b58126877b3f5420a800d077a103c7b684411f2a397c6d38b7f0fe222d4208841b1f72402480f4441882a00341e98fd4882b1054208840f1eda106c7dc83bd0b4616a47ea843f1f2a10bc80f8b0301761a8c62e443f8b4e16a40ab44158f061dcc3574411884e37b401e83bd1c963bd480f8fd50c024fdc03f85a30b521fd43f887c9116a027cb3680e10d322c0a207c5a91faa37d41e483e1001a3e54a528da6880318146b696d4877b0a4c80f43bba69612849a043b9820612941d3c6b908e50cbe19791590942455a197c4b909464a9a145c1890235097e4618220841b15b40fd94a8840f158c39041d38aca55fa0e4c88310f101b61c486930f1101460fd94e8801f0144007853100d9063622e8d0280db01440c6800f00da167c2d08cd719fa145c3b48d0d2bba0604687880316f10636007853300a1055e31183be801f0144007818d03a615f40e4860d0b82075c0ab81e18d8e133437a41d3801e0634306805100da16842ce859f1a0e074c26f858d0416171c3b7884f0de9074eb94805083931e8c2bf85be82af15543b685be8123011c71f40518b3e166c2d0806d1a12055c0c6852f00a20244a5c859f0b3616840368d0900a2055c0c685070a0202445178a2d0b3a3444007850906fa178c0e48775040e2c0c37a8ec50b0a54ba0e4c06d00a2055c2cd85a10a120df42f191fd0b3e34240c685050a0202442ce8d11001e166437a87230b0a1e240f293de82af02440ab93c10752013c07a806d00a202440ab93c100260f0c2f194791e56003c58182070d51055e2cd806d0b4202445178a2d0b3e34242ce8d11001e136426f8477074a055cac9870703c256a2028c0910b42166c0368a2f145a167c684859d1a22003c028818d09020ea46bd84df082256f2028c59b00da1684048859f1a1214bc68c8cd903a64f04027859b00da16840288b7d03920ee446e88312b7e0d441ae82af18b5074e2d0859b00da003c028820d0122167c684852f0dea336468c85170b3a344436987690392074c3b1840f0c621c2c468881523aa0d44664818f28fa0bf41978cb6841b166c2d0859f1a12167468886c50d8e1b0c28a81e10aaa1354374418d80da16f41d394a50da1014603685a10b3a166c688858700a105b6101817280a301b42d0859d0b3634440c28a2d0b3e3424007816d00a213641d2959280a301b42d0859d0b3634442cf8d09012205b41068185278201440c6420d830a106c027855308ee4f020b6c16d0855063610181ba82db01b42d0859b0182316c0b684210526167c2cd85a11a1228b42ce8d11145e3f6c05680bd277a03042cc818d0e5a57947a184831a0208347448e65096a380a106c387017a030405696f1036652dcb4395b6831b16842cd8c5b03261674a398e891cca395c1458e610366380c25a80430ae65b3c470416d80da3dd431a818c8217546c3a44091801e182430685d700da103c1be850880db05b4085806d001e0244ac8874f0b021bd2103c7a10de9024621f820702da01b43b8876d001e1da42cf859b0a2e56442058fc30e9e135422180910a02348c5c78d471a92200c67342079de205b20e7c533077505b60e7806d0b3a166c103816d1aa61e843518d4e82db05b41dc88dd1062234440a81cf00da16740e481d30b3633b410695be840f05b41dc81cf00da003c36987670b3a074c3b1859b04be081c6a7425f8f42354c12f8cec8773003c36987690ec61c3c1f4870c84bf23444698815117a1d1c106c35106c20d5c5ca8ccf275e0bf47b88cb8840f16742cd859f1a7a05b4007869908ba18dc58e80d320521a443048640839f01b42ce859f0f4a073c6728d3f08ba2c5406982eb2d7631a20e7c06d0f461e94085876f001e073c37a852d040e1b441d383b90c81081e29684cd09be21cc28841cf8a6210fa0b6c06d0d1e042c3b7800f02da14c4b9487a328ce132421f86f482db16742cd8d50821b162c10685c0821701b400786d30d92042c08687a302da145c29887690b3a07243b1859f1a8633946a081cf04bd05b6036810d0f46042c00786c90da61d9c2ce81c90ec6167c0b68d4319ca3504b94855b0382073e2ce859f06a20d841ab8b8d275e)) (q (ReplayFast.packedGroup 6 0x178c5d6848d0a8e5ad43d3857d2e51151e2f1848d071201b42a6854708451b2eacc8f2b059515363c4854d0d95124e41994eb105a156c46a94ed09dd025604a84932cd51b2e365848c8927018c04a807b008e2cac04a806300f6011c02582a909073af42124481979a0b745f8436f86de52ea223d41528510fd60b882d0838b1bfc22340958412025406980f716c2381c05d8a7e812b2d842418079012a381c031807107560e6438a8dcd0786175c31581c52bc6124c5f98bc516fa2fa422784812a56216c42383f50a2e14a4a33847b17d51c36987937f0972464a249c67302e2519c23d83a90e1907165b084831c0e01c41d58b4516aa32ac2498b5729aa2dac295863d038a0fd4422885916c6325ca958cda96c70b6c76f8c8c96af33e416d8c9896ab5aec53f4b4596c2120c7038071075629fc5f98bc516fa2fa4240844f2a56216c42383f50a562d52393d19b09464dda241c09516c6120c5a297148907120c17882d7195e18f43cc8b6304122de46e685310b8e5ca479e87a316ae32c40bb882d11aa473c2c5872696f3381c53f8b6301a65aea241cb271c0e29fc5b1807900c60e6405d96bb2c460334af18dcd078614c42eb85e10c56519c241847b082e378a5b1c2091c0e01c41d58b6316fe29fc65582010f3e02ec5c58b7916fa14ac2db953b113218dc42c8bcf2a5653c45fe4b8ba9e2124a5bfc095168a1ac25bed6a9183d2de63cf820105e20b5c6578b6b8a5618f4a9d4b639c0e2d8453f80bb16c52d9e297946696c72d843d38e0714fe1db43b780790412018c1cc80f701a6033438a8dcd078600bc2eb85e116c614bc1d494df084a161420b4b63841203dc0668f491f3a29fc288811906ea0aaa5b0c6ad012b397c0318399027e188ca528b452ca2191c06986a70bbe1abc3b78775012a03bc048811302e2519a5aad6bb19552d1634491fc96570da4157470d85a20f74386449399561134a168459193e0b5c2494b279302259c16f897094ff29fc5a64b2185d22fc258ac82715192bfe4b8890905ba259a56ec0872d2529fe5d686ab85ce1aaa533cb2d05de33ea52cc2f115dd29161778cf2946b0b941748bf493db2be455b82e3159526962a4854f084523762a285969187094491248bfa3de0a4488548a3a5c609448f748839986220c5b3836119a9220e1aa8cc090f32a7416e8b5683af075c2e347ffacda1ffc40548738b1613a2431c6c70919218643086a52c25218698886a32651213eb87884f05e60bc457c484f96560bbc67c4825961e30141778ce08fab0bcc17a8bea8f734ec4ad14769a2f612a48ba47678ece46ac25691b88ecf12bc25c93a28ec73ef401f95768e8f1644278472ba2ee12c499547279942323c16d8ce08e3f1c7c16c82d715dd1c7e64782ef15ad1c3638691bd04964802386c2510486492a375c8ef0dd60b6416b8af68dd72b741778c968da31e8435846c9855e022c15346c589321f52361cea72796202a355c0d105951a9e0698d128a0f07fcb3844818c6e1a9a204c351051e50a2182c3310d550c06264830086070904a3a80650eb90c0636382738a8a1232138d3c91009099e0bc835b034908ce1198ab905ea2fda119c2f105e62bea094c2890c02090c15986a31ffd020e1198f1701060c4c71a40839d0208cc78b96351fd2020c800849f04ce3cdc0cd8103008204a4a2c88cb10c20c54808426784660c4478b40838106120420f8de71d02106480582731f6108ce740823304e20c0413380830902107c1564267860640040ee82331e6e0c0477683350f620e1c0f283891c6a06f41334303860600dc0b28d9e860740040ee87750b8608cc79b83011dda0cd4138827b0efa0e1c19090110eae1aec45186050e821fcc66988c9104a1b942b58366860309c413d82331e6e020c24087b1070e0e2475e8fb1060200f46f3900b0c02090c10f87f1116a107c800874327b50c061c483871d7a3ec4805865304e209ec1198f370c0258f411290010fea1fc43e488b506024f4480843018c02020c240841f1bce020428386c31c6909c61c3838904e23bb475e961d20163ec46f382738ab23f32138c2331e6e09c43d8838707120cd41598c2684e30a748054233863a402c18283011bce3a0471a80410f620e1c1c493f70c021fb42048eed1d7a09cc1388fb10c9a01f41c982330605102674083011bce1ec415988de860b0c046f38e811c6a010480593f70c021fb415487b1070e0e2475e831f1f6240441c98653010208ca180ce351d020c0418f901111821fcc464900b0d76020c24093cd083e4002180c3011dda09f4740423189664082041d00b073e08c480880831e2e58d47ae831b1d023fa471a829f04c7128c13040839d02020c9ea87ed04c6102477640839d02098c77682890bfe011411287f1116a0c1404c839f010608c4808885d05120c8c79b83350e860ae4a3090011fd23ec41c7c54509a10c161318eed1bce3a04146803f0bfe1ec4aa693d505663e5a131c263008a3a02131c3051e6e0e241c38ebd1f6208c480885ff04c60e3c6f38e810d870204150865327ee53f43f687f5107e1f2420380a30a6e0d6c26882b91fd10e3e1c483871d7a3ec432987b12c3a3a0413d824327561a8c7e64263860a3cdc1c483871d7a3ec41cf8e3502025aac6f382a10102065c131430584620c0e18f901084c7) (q (ReplayFast.packedGroup 6 0x162cb69491d8896270a47dc2df14f122be28b87a8903f27ec0598a54834707e40bd81a28fd31c643c987488f530e641ce861a89c75c1c2f685dd103e138c37a87510f51138e1cb881f23fe48a42ff839d2446041cb83849109c644ec3f48e7a903f0654149839707324df499183c926911fa61cb8043008247fa3d4d1ef032a0a5c91446ed8c0e4efa36bc143138516d6b6b88b6832b065436b8397073211d6b4283c907be4d1a1ffc39707320e741dd83cd271e12849d043b38b3e167423a41958b6a0e5c0ca932287635b9c22e8928832b06540e1839723fe5864248839b260a17b42ee86010ca608943f888b5189106561cb91ff0dda0e741cb93170f52041c36091ff041e0e6c982839925ee0e342da9619044a1fb4434819508e20ec41d983ff0fd516d60b285b48f530e5c1c6839925ee0e6c982839d262e47fc94c881f264a1ea418991728f531ae4302820f0082230408187ed0fee21a4238847307620ecc3f483ff87fe1ea240fc39723fe0c6cb0c9173103e0e5c1ce93170206592240fc3970dd91f363038e3a8f770e5c10946ed8c024c8a36bc5dd0bca191a307c0370c02598411045b5872e0e6479845b18c3a097a2c2c979075a25da21dc29327a510e68e1824320e50ff63038220875f183c075425b8cf619e451b844b139d070e1cb839d22e24c940d0d1ad09464e4208fc28d0d0103ae08f8a15073203ac1cd94fb141a11340a189bd13ae286c0e28974823f03ac0e19531143d03ae0a18935072e0e6c212891d0386287c00d80292e0e16542da8a0f0d32026406181c704f628340e18a1f0b1a285412d8585142616742ca894902f607dc2ad86ed028626f4063838511f60e341cb83990b62226444d889f10b21eec3ee87cd087610e40d080eb075e0ff407f811f00e20044b668eca8b6b070c50f8495872e0e6c64f42a58a2e125212dc45f08aa28640e38a0c8387070c4a4814304b60a94b21425b84b6590a152c0c1168d096e0e180b91291070e5bf8143137a0e141cb839b143616d43c686ed0dae28540e18c27115e207c12d8999054a07dcb60891c854b070c50d878d16fe1bb40a189bd070a16d436b8a15184e1dac0bc82a50fb2325c508814b13ad309e2ce85a114263bc450641c38dae28540e18a1113df054c61341c39942070c6418a1b0f1a1bb40a189bd070a2dfc2da839d073627bc0598a130b3a22ac43d954899432dfc1ce839b13de02cc509817b14361e342da8143137a0e14376859d0ed61b5c50a82a50fb2325c5088c77039e283a64bc147184d320e1cd8143137a0e6450681c7143253ec170891c96ff0e6c1ce871b16fd1b5e3768a1b0f1a16d40a189bd070a0e6c1ce859b03f615b436b85b31132228445695f516fd1bb60a189bd07320e6c33a868308862832152c143137a0e641cd80c701962474a7d8a0c838f0e641cd8b608287325c0a18c83143e071c4f78949194228642258a0d054a154c05d8a1508a65454a2742a5992e320c50f81c7195e328450c844b141a0e641cd899906f6199c96292cf085e4b620e3ccaf192e320c50f8ca114321e3c2258a0d0cf216844a4839707360e740598a130e32159c15289990cce5694471842501321bb40e388a90b6a286a152c14304d20da41524caf8286320c64b8a1f12920d441ad836313de266413482a581760a92650cc970286320c50f894919420d6c1b189ef29a22662650cc830286325c4a49563142a539412c8a1f072e0e6c1ce8ca11fae513c44d89ef0fba02cc5098e91195702642124ca1aac628542259554993f16442104c978286034401185e5187e09041654c8b987e5492641c68d028531b61cb839b017216542144c6987320e742cd859f0b4228bc51385310c35309e1cc839d0a62143a606c7970a5616ba5e7cbcf14fa1e6c5424bcf8f2a1e5c53c4ba981820aba30dc1530a1d16d637f89d682875c1c2da8ba90b2a287cab18a15123a07fc2258a0d08aa161c50995db113622f438c87910b26283c50d86db2d6e050c1cb839b084a030414b89988b6b156c2258a0d123a2ea4ab18a1508aa07fc4a4861b284a55843c58a1f179e16d236bc52b143516c62ad8fd70b62287c2928591141d186e4cc891d05ca25d2109c14109d1042e1ad81790e360e043c7867908ae03242d0856f04ce547408587db0cca207442c88a90dae0ceca838ee30c36084a5d4cba912e92f3e44d87dd0ada0e5c1cd84250132099cb5c89ee97532864179891c971f0d6caf64b8d87360e743918d869717161c5aa444b8d2a112a5bfc9ef0e3202cc5094761875a54a428f876088970e641cd80dd08952df65be82ef05ae24425bec90b05ba25aa5bcc397073a4e3498f84a127392d8eaad8399073a1ba25b0c68908852d5e3bb86e896ab0614acd4b47923a266416989bc96575c245078b2b01822d16174899c965702e44924b21840604e40de4b0596422aca547c2032b71216e1488260908b2d1c1778a8e80db4ee4036472f8e5e306c2948c028e5f14ac2928c06812b0d5cb5b406d80da0254acc94a50d591b2e19d8b0502ed1536abc95991b99151e22c944e80db025403682c7a7725662036c0951cbe018c6e683c32e4e3cac31586cb058e078c0ed80d10712535c0258047002e05c45d6826902a614442a395a90a9a01b4b5a872e8a9b2eb4b5a87a7055e0c7c2c596e88a8f) (ReplayFast.packedGroup 6 0x2f3c08f80b7148e074c05b8a47179e047c1cb8f35092a18dc50684a12621074e2ce89d713c622b442581d3130a5c1a12dc4652c75051e50d893108960b844e540c7979e047c05b8213018e051c50d825b0cf219ec51189bf0aba050c4ed94b5113a1a6c72a425b979e031c0a3811f016e096c22984bd09f6146637f89de89f71c742ce8381042622a444c96a501d512f65e780c7028e096c229871d0b3a0e0408f82130aba16bc44c88a918da24d410985af075f226c3ee839707360ebc212425b94360e0408f821313b61bfca228c6d1295051e38e859d0702047c05b839907360e7449290270aba24a448a86ff028e22a444c8c0d08a6162449041478cf219ec490844b1221031e0be871d0b3a0e0408f80b7042607fc22f970b1132031c37e8519028d031e063811e828f22a433c867b123a288a063c59d1292084cb8588a5113207fc1cc839d04b613ec45486f70a2a051c3ec80c7019212f227dc6790cf612f64ed844b1369096e109970b113a235461241758cf21a0c4e6411f92ba047c542814305d612f453e859b1206226408f8bcf150a096c49b84fb11521bdc05b821307320e740ba44fb823e2a144ae814312da25740a184fb14e21c7450387191516047c54285ed0bba17ac2f282eb1916269a4aec11f150a273c16f80ea926f0dfc1c28143139d240e25e8a7d016e294427d8a710aba047c5e78a8504265c2c2d7893708a6286c51b44fb89f62e2c4ae44fb816e294425e8a7d171a2a2c1ce839b0166281c38d8381023e2a1412d8bcf0b36084c1cc81fb292e0d6c44c95711152199c37b81758dd2065208fc4bd14fa02dc528890304260e341cd839d0d3205d40598b8d140e2a2c3c884fb0b0e25740fd949706b605e444c95712982207408f833a89f712f453e8175171a2a2c05b8a510ad217b42ee86f5073a0e6c10983990aa22d5c5bc4175872e0e6c2108a7102ea16544ae80eb097a29f405b8a510aba05ec27d889b0fba25f449b82ef131125f625e8a7d072e0e6cb608425135e02641ae8e4289f712f453e821309f521d6217887489f752d40754175897a29f405b8a5114e215740e38a37042617b42ee86f51516165c38c897d126e05d473a8a61113a2264232887b110215040e584fa92fb0e5c1cd8979817210920e1c397073a4c3425c937682eb279c38c84bd14fa02dc528855d038e28dc10989371cea226444089790a8205d40be8a070272070c1c384bd038e169c05b802307320e741b586e90406054c3b781b9284a2b724bcc1c7146e12f453e8e7511320e0c38c87910272071c51b84bd14fa166c05b8a5104260e5c1cc839b073a070c4bc84a509464c2c97f843311521bdc3744979816e294410981c3038e28dc25e8a7d0b360e5c1cc839b073a21d437486f7115210cc8b684a1231d12f6b83858d0afa29c44f784bd14c125d625083c9233521d61cb8399230e12848b544bd92ea54fc4ae80b714a22a2c2b785ed0bba1bd40e38a37072e0e641ce84651fea221443a84bd12ee0eb49a184b925e925de1cc839b073a462c8c8842f22fd12f64ba81c7146e1e9405b8a5104260e641ce811d097a082c2e38167075a4cd41f090a892eb03ac542897505d626ba4bac975150a154c16f89ce92eb24dc54282f501d525b617a893692d70e5c1cd80bb0851242e31e968090e7084c387814d0dfe25d23d4c44d08b228ca24aca2f089e29e205bc495016d074644c8859113a21ecaa483ad03a210da2c2c7971dfd138e2718459151102de1cb839d028202dc299887289c711340e38a3a89270b8454440b789262a2c3d48a6509c6262c31e80b70b0a25823b0c6832819161637e83990736554cb408a3b29f624ea05bc98b141e05043d48a650dfa16140c989b306e6266405b4585931618f4b40893a8927138c3d4879112fa2d1c249897912f6157c2c2890b12da1d844bb80eb08962df22c2c21307320e6c2c288990b5e1134a7d89768b0b216450d89770b0a1134a95868d12d5124e5a3849314e2157c10985ed0bba17ac2f280eb05e22a14a75835f06ae0bbc16b89a7140e24dca6889ce892717742f2863d0c8e0504109839707320e74075849306be309c0ca49e18dfe27824bec4e312fa24f44ae87a912a603ac31e820105e20ed44ad844d038e252a4bec4e30426209c07544e38282084c2ee83970bca0e7453e8a8116fe2564624819509da0d8c271897d0c8e18f4955831925c531262ee85e50c8e0e5c1cc8c2782e23c123d4c52f0f512dfe2c99706941b278c506821313ae18dc47c4b478b062d524f1c6ff13c529561b59596943f167c2ce8a5494370e641cd94fa94330d6ca5549c58f2e084c38789bd8dfe27aa4bac63713c924d637f8942915f084cb2681948f770f343854213915e1eec4ba89350a2e0e5c1ce89c5042628fa3ddc39d0a2e1eec49ac935115e338a4bac5232e0924d645789bd2c8602642ad893512ea15f42c6858b14e203ac5458a5102f607e47fa83612a4123ee47d89ca942b25647178a0094270fa497d4a11848641ba507c2e301d528361bf838513f7050c4e549d78cf219ec517844b139526f64de8a3f138b14a4530494985ea0b844a449bd8b16338a4ccc5930b2225824c2c59512b10dbe2f685dd0bd617944ac8a010ebe080c1b749758b1e25721b7c13906dd24d64578935130925260a189c4926b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b42ee80b70dea0e5c1cc85e50c8e3c4a140c2eb0bda177405b86f5023e0e5c1cc839b073a0a0419a8379075e1b6c4b094e70aca4c6497c8465085e29942c48a3a875f0e5c1ce9327263a14e44ab856f29cd0de62f685dd016e1bd4016811f072e282c4ff86db0ac64c9a19ac5ed0bba02dc37a802d023e0e5c1cc839b073a02cc6de8a0b13e61b6ca3b428185d617b42ee80b70dea047c1cb8399073a0a0498e92f50db610bc51d8a1b038e24ec22e8a88850317b42ee80b70dea00b41cb839907360e741409477066a165c05989f31402286c0e3891908be281219ac3970bda177405b86f505020e6c1cc94770afa27bc1bc84651456286c0e3833512590de61cb839b073251dc5138a1b038e0ec219ac45d2dcd0a0605b802d023e0e6c1ce86db141602cc53a859708ca0a02175c5ed0bba02dc37a802d023e0e5c1cd839d066a4c0c98586db093a129450582eb22da02cc53a846514ca04e44f78596866b0e641cd839d066a12841e49330866b17b42ee80b70dea0e641cd83c926650bae1cb839b073a4c1c9b184a126d90b563cb85ae85a70e5c1cd839d260212849ac425b87364d8211fc72506e24b7a0d9c6ff0e1d03fe2f685dd0bd6179450080ff0ebe0bac16a89fa81ff03ac17a88fb191624c204acc3f0d5d01469b0873f259100b6028818100590146016805106660e5c169811f016e03fc4a786db01d60d5c2f685dd0dea0e7404a916906f6008c2f289ef12a606cc49f8943047e452c114893c812b0b4c0758357023e02dc07f894f0db617b42ee80510dea0c7404a41b38732112c2a9894b120e11441d6933e812b084c1cb839925ce4b1c95f8167079e425a016c02d01fe047c1698959016e119c4a7402d85a602dc1d78b55005a291c534856304b500b61d78b5505a602dc109802d1486157c1bc80ea805b047c16985ed0bba02dc02886f5066600b401485eb072e0e6c1ce86db0ad202545b48143061e09e49579293066a4bb40d98422875f156c08f82d30f1a1c6c1c080b70426138c0e98a470b360de41a9814314460ebc4e144e38ab6161c08f82d304b6119e07580958e36080404a437986ae53aa12dc2d3023e1b6c38d85ed0bba02dc02886f5072e0e644f18a690b3a05f412d85412a060de453c81c7145e119c21992ff094612f609c918688cf1e3438d83810426081c45543798db61e34506425b93c6084c442820791aa31020e4c25b0392081a1a9c2130896286c0e389c3124a2934b85867b29250b4e02880ff12c213ec271805101fe2584169811f137a02dc52983810b361e5c28c8a7502fa157425e8899110222a42a1854106a628ec225837886a7119c32b855d097a227446a8905071a0e5c1cc86830cfe10cc4e8814306a6271436e84a128124bf2271c05101fe25845c584e28a33014407f8b8b12c1138e02880ff12c2138c27dc1811501138e0288a750b3a03fc4b082d3023e26f405b8a5307021e5c2ae84bd113222944548379106220cc0a1437986f2274225ec7970426138c2d742d387360e7438b871d101e29d207fc0eb023e014407f82d3150207ec109879704ca16cc452883106aa20ca1bcc6830cf628ec0e38a8885a7047c02880ff06f20b4c3cc80ea86f30e6c1ce87170e3a2aec53a42d3823e0e0402880ff016e294c13289bd07320e6c1ce83791476112c0e38ef113a22a242c48a1f14ea19ec1698a6486f3047c02880ff016e294c13289bd097a2a24b83857d14ea0de4ab189d086f316841c08683115a212c1bc44bd8b42047c1c0805101fe02dc5298265137a19e4456884b2e0e15f453a83798e420a064f78a6481ff03fc132c55b2e0d03fe07f81f901d503fe25e8c6906f202dc51181d306b6047c3c6871b02f20e0427d89c30286146433a86790cfa099441080ff29e61f62132c0b706f2293408f878d042622942d99563148d03fe1ad81790fc620840d28a19067601fc01d80ff05020994abd81268a331e3438d83810ed620c40bb44fb86b61c6c0bc8381072e0e6c341876b0fc632ac0d244bd86f202dc24ac44b1436071c4e1892505c229321bcc11f0f1a0d6c38d86db0e9223b4418817701d501465c6805085d312940e142d398de1c82028c0c700a1074e08f80b70a31031e1cb839b0b1a1082028c11f018e29a402889a3028e03ac49682ef12f5051e1cb839b2d8101463cb8213072e0e6c0a3892d084a31b4210809912ae156c0bc835900a1051e174814305a6271a063c0c7023e051c4f1871d0b3a1e841998381072e0e6c21084250ab6165404c80eb0f3228543ed950f1151051e05b814703a6084c05b894f0ac203ac1aa94ea83a716546368b2b124a0de45a280ea828f0ccc05b80290bd60e5c1cd855d028e165421480c104ee074c1bb8b6283a7084c0ca928d244a0a249cd41478aba047c3cb81c70e3a16743d083810426051c49a894b1286074c0a1893f075f1a0c4548899089a16ba0e9c797296a227444c88d51152472c33a85c8828f1574109811f075e1612063c11f016e084c5e780c7149a29e453690270aba29744f281470b5e227446a80eb0dfe084ca75870f06a60d5436989ab2df6256a0a3c39907360e742c487a8818f2f3c05b80c7148629a4109814712ae525c44d87dd01d615ac71782eb01325ad44d141478b2a03ac17a82eb125a25ac4d140c787021c7406381470b3a) (ReplayFast.packedGroup 6 0x24ac49181c9124d0b4e51c89d9144228944f881c914510a0614082d3128225144aa894d0392257a169c2d313fa0b564e989f5140628241c187030f1e31da0eac2f5143a05e41c081f70b421c6c3c78b8f11d6238c42f81d5115213dc77142d3843240bc68b89a1136226444cd81c98e060722140c219205e345c4cf42658efe3fea12dc77121f9081e4dc8207131a0b8c4b34213a92a47d2103cd17017624344dc82ef12cd074e3918756838f0dcc0e341cd8ace1fa20e3c21901820ab2054c01b0412071c03b95df015255a20e3c01b01ea52f406780a883871404abc41a1a94230020cac2471d3d05d68b88c47054a06820a3cf31028e047c1ee83cb214d051e08f909907a2426a08fc3d907d60f9497941058aca15bc2b58d5281ff07ec0fc81f715e903ae2b6874a818f1bac56440b7904a00b63ea8a59155900a61518342804720fc753401b8036070c0638023020a00b401480ff14f1008e0e38a1b020a02dc0148a330046322c07582df137d02de226811f0f2e04140e38725018e02dc109839707320e74014802304f6322c05d8371032a05d437486970ede236c3aa86d310e5008e01480230bca090453f4029818e02dc01485eb07320e740a381cd0efe1a2c3748275115d07363358104838f04145c680c7005a047c1098a01128e27fc2c2889d11aa30fc0e3866b1409071e01680c71402047c3cb8213184a275200dc01b038704141cb839b0b2a108200dc0c7016e084c014801b038614d40ca827b01864ed20e1c1c31e6a008c1cb801b073201ec78241c387320e740a9851502871dfc3b786ae818f031c082c1c7073a0e6c0168a0b016629d408281c314ca11940a1828107320eb499a41c3838e070c4f78a80838f09940e385ed0bba02dc37a8281020a047c36d81cd1fc6096c0a181d308661e342d089ef040e1c643a488e311521bf44f04207828600b41d6839b073a207a0e9c399267d0736082811f0db61e340e1802d04260e6c1ce8a0113c602cc53487190e92081c47441c7838e070c01685ed0bba17ac2f280eb06c20d7c4ac875f01820dba0e3c0eb13de0d84082811f0db6050c14085ed0bba02dc37a839707320e7498a933f26ee128c4ba83ad0272254a0e1c335023e1e5c2d581430b420414140802d04260e5c1cc839b073a1b6c50589bd016629d42ae82d511420b4c4f583830386128429d92f3086622b20e1c39d073600b450580b30286041414085ed0bba02dc37a93710386165c09c89768287041408f81430db60ba451d41438286073422581d31396286c0e3893105c229e20e9c1cd0286041414085ed0bba02dc37a811f04260e5c174856905aa227446a81c703a63cd41ff932485d3112c4e88a1b038e124c49d41d3823e02dc1098399073a1ba437b8c40839b050c0828281023e084c51d8a2f0ad20b5444e88d5039a276a0e8c465039713f40e594b0839b084c37f8c408287041414085ed0bba02dc37a8213072e0e640a181c71e6a3c14789968502ce0ba4b764143820a0a042f685dd016e1bd4016811f07360e7451d89f30db602cc9bb8a2b08ca27bc5134105816e041424a8a22820b0a0405b8a53020a050c33c8683149a558c4e14143816e0d4c1ce839b005a27dc0598a430e32167408f878d03a6084c456887f10be352c4f78a3e820b02dc529839b005a27dc2f685dd0dea0e5c175894f06d6050c082930b256e1cfc984410582860a04109811f016e294c1ce839b005a27dc0598a43148e157c16a889910b22204a8181cd086e1c6429e81050b3a1e340e98353115219fc33e889d11aa23f41c683790db21b543f2887103a211c21bcc11f016e294c3c681d304261eea0a1c0b7148e0bac4a78213023e0a04529839d073600b44fb80b31486157c16a859d0f1a226438c81d306a622a434189c302860dac33c867f0cfa226c45e88fd0bda177437a838d073210cc21a83af06f212f408f878d016e23f41c686d90daa1fac41a83a1204200e4651868d12490ebe1cb839925fe4ad439f92fc86f31c643c6804306f21fa43a2835f1b7d0de636c86d529450bae05b839d073600b44fb80b31486167408f8a530f1a084c1408a470abe0b5444c871903a60d4c454889b0fba22042f685dd0dea064c467859705d50d4e1bf83850dad0bae05b839d073600b44fb80b314860fec2af88fd023e0e341cb83990cfe10cc34192f926a2270c36c86d502861facb34883527e10a06016811f016e084c1cb839b073a003c14081d313ee294c059878d14861c641758a4706a6288c22a8379124a253c2cb8423013202ecae3836313390d4e2258353070a270a1bcc39b072e11544bc892485d727bc05b828114a60e641cd82eb1446071ca7d8a4d08ba2492175c0b7001e28fc1ce839b005a27dc0598a430e32047c3c681d30426113c526956313860e1434188ad10fe30bc4ef42818bda177405b86f505020ebc1bc83c90946084c1cb8399073a0bac1dd437985020e641d785ed0bba02dc37a8378875f0a042f685dd016e1bd4109839707320e7425084b907920f841dd917f02ce42a21bcc39d07924d0a175c3e1230e059c859428185025c1c2c3970705020bac2f685dd016e1bd408f839707320e7419a86db14ea163c540837925ea10bc51d8a1b038e24ec22f8a8886f31b6c1cc839b073a12942328a650b1204e443a8a3a866b)) (q (ReplayFast.packedGroup 6 0x1cf4331873582025852338c0ad09221b942e986bb0cc60a4c33846d983360492331c5a70b4a3c946e78ff8882b0a7410f87f30fe2232445a86e50ba64f420dbc6b50d72293c73f40559ca23972002cddd0cc600342ad877b0ee6168c2d28e15000a1d4c02a8e791fc20a4c34f873d18fe35746ab80c10ac22e9202ac1f10b46077c2d48b030d4a03e405d80b91cbe01540db83d31f4106de3b9877b0ab61d4c2d185a505261cf439a8738800b385400686d90ab6077c0f3824b082a00140cc811d03761ce414881b68e73156c3bd87730ea63a5c34f873d174910560f885a303be16a420a8de0836f00340568491000a00f40cc81b70fea1ce43e494108cc7003436c8e9d04a238543aa8dff000a0664148866301ce3f9a3aac5a30b523f9c81a8b032d5a0a4c05d80b900a91b8e54f8a990abe2a6a2fcc6370c762cfa1e3c5f900860e8205ece5f1f2102b605e80ad0ef61dcc2ad831f0eb106861f3800c817b1dcc3bd855b0ea602b605681a1017a1f020d0c5a30b4a04140d0855d0ac62e820d0c5a50b4604145cd8569172902f605685a30b4a02f45c28b86817b168c2d2856d0ace34a2056c755063e527c09c80ad078e393c2548e38815b156c0f381df027206ec05c867d017a02b43aa83110cf60ddc3ab85a30b4a1dac37190150ebe169c2d18b0905ca0682371c193024a516446587610dc64f3480785a30b4e14ac3cfc5231a451dae09c85a90c2a38e4afe94a51c3a0f2c71146e3a8b2232c3718b190c0a3a5a3b0c6b50d721aeca428f148ebf34cc696855f1a751d5e3aa85a30ebe1d5c3b0856306e60ddc63d47618eae1d542d185a506e631c23abc75f0eaa16941b983770ead1d7e3aa85a50ebe0dcc62f475f8eaa1d7c3b0837318cd1d861bb87548ebf1d542d1855f06e631823abc5690aba31d23aac55b03ce2c823a4cd1b08a22ca23a2c77b0ee656d2126c7450e92392c1268e97051a39623a4c7cb053e1c823a2cdf91b82379414485390fdd1c8673985391cfd1c7674281691c091c3e7da85391fd91c0e00e807a8def13c452784e68dbb169c2d285391a491b662fb85fb1d3913fe38195950dae13fc36087fb18c51b5e381963a8d9b1e842c286ae8d430b741778bcc8d37035c06d81308d2f180c259873d0f6a238234ac7a5286519f600c82b10cf91a3637e86858a46475233fc85d2792593a194c329067119f633e8aff05ae246a33ec01905620b6457f467b89ee05ca035c06b1e4519e610280b90b2616240dd4669812e198413a462d844e18b431286188cb7036c0174657869e07cc15f94be8c4f02e48e445f382f652c470881768be3381c2f7d3d92e4d17b6031886688e7040c23945df8bce177c32345eba1a64c8c1f0937c8bcb179c312862300de00ba15ec683057917765cf8b5917022e443cf8201050107563cc81d50dfe56b2059d5e5083a02ca0ecc57b0a5a170c0ec95a88b931b1c266947a8b8b189cb89401b803656722dec01b2d1d024600d80908b67006c42944cb8036132a2d7c01b2e21162600d955c8267006c099412d803604b2161c01b0585161600d90ec8acb006c6354135803604d22a9c01b1d89150e00d95de8a7b006caf0453b803644ba28cc01b2bc504c600d81308a1b006ca374509803655ca27ec01b0d0913ee00d940689ef006c9dd44e380364ef2017c01b005d12f600d85f0892b18dc662449380360e247b18c312b55119e3518dbe88bf1cf42e5445585220a4c889445388a614ac28f8a5e88a729ec2918a56839b0d840e6444b8dfe242a19bc045066d04de477813685a7022c16943fd808a0ff221bc79f2d4910d636685bc88673e9c2f942318c0608c21ffc5a30a1100a6045802887f7003c71543bb801e3d621d8c00f1b2d0ebe0078fd8873b003c7e9439b801e3ad21ccc00f1e1d0e5e0078ee6871b003c73b4379801e377a1b7c00f1fbd0d4e0078fa8866b003c7e442eb801e3f92174c00f1f0d0b7e0078fce85ab006c1588019296d0b4e32d8c908503147c3b042658b3e206a12dc78d239d081e258910283ab1e648e541c98bfe19a20bec0d327ad042e0078f32818b042c0628a1700320ac4b6c410b80320ac459340c585ae0062015c219054e00864ca80198032081c010871112110086010801912e1008600c820705ea260410b821928a5006610382170432514c10380210e220064062802b1266115451840c58bbe179c10b86450ce500661038711003229dc179892e805700641038021018a00ac49740c58032081c010845f08ae28b2015c453123d009e2b287208043037434a850c8033060410395f10ee2086410b82c503b6171410387112be2085cacc821928a60b140ed825b0436078c3bc834f03d21dc433a85ef0056008401380190ab6171c28b950b0afa123413282d305be0a0404c80c304f60a9c1a880c5147a298c4fc88ff12a2042c52d40c5840e57c410b821928a60b140ed825b0436078c3bc834f0cea03144fe82d51289031613d85a1040e57c410b821928a60b1406281db04b619d41c0817d12be2a1c4f48a7303ee05e40ea870302961c74350948282fb0e042d082072be2086410b82c5018a19d4a29871b03922904525894d13ba05f43c781f72b1d072610382170432514c0e4890112aa29ac085c1f70215072639081c902fa22244a087e32bcd0b7e49c8913122e) (q (ReplayFast.packedGroup 6 0x5ba20d0c22709dd05162ad877b0ee6051418f8753015a051418e8195063e0c440d0849109ba097480a8f1b01e6040446594592c6d06de1ec81b6828b02b42ad81df03ce1d142738145023a066c0de8394828b156c0568745032a1374273855b015a1d143bd81e7028a0c4c1a581ed03420654056849102ca0e541ac82611ece0f646c641ed815a156c3a28195000a0e8c14681ed1fa1139e2ad80ad0e8a065479d84e7023a0a32273c005044e02b427384ef8c321bcca4e44e7832a02b42ad85a70b4a510c19244dd851a38e21cac5a70b522e0c5c941ed87a6527400641a183423a7474b873d03420654742855b0ef61dcc3a9825c83430044002419582e200141138195001a001c1ed8005044e001c1e98d98832b001400880ad0ab6169c2d2862502d25274348860b09de3b1c2474011844e1e1c3bd87730c5a538430c4005800a05c40088e850022001472f8e6d07a239e2002c011000a02b40f681df032a068473384e502e5068600881951d0a0f946bf4195802235fc00280ad09b2399c0d08e671afe052621f83cf1cd900460a4800d087e168c2d38011032a0e541e582231d590e5675585a30b4e088e1218c10832b00440028149001a02b40ca839509ba10fc0b882231d5638747a78d8d0486010430e805b1eee1804329829304be3a84170860e844705240068011072a05c421f82231d5a0f3c6c243959d823d9c111c607015a12441114195800a052400680ad0b4a16a40ca84e7072a3fb46e280252e4a105a1cace45000a02b426183951f19139e7da84c31f5d06560088463032a05240068171087e00441ca8f4f1b220f847c4439582e20044126c24d1eb60f3c6cc4195815a156c2748f671f6a39147c883cf02ca368a008c0050292003410780ad09b21394749843f00223b0471c8fed1f22016c0208395020606547da8e4b08363bbc87b8deb00fe06643d74195887e3e4429c82430329015602a8da2832b169c2d285a917f20eb460540118292003421f80051d2602b427285a30b4e1694b92813f182200440ca8f8d0a7238945374195832a090c75d41958b46169c2d284f50a721b742958d3c80231a6421f819507a238b40208391041e16942d48fcb1f563adc0818e4b0836105c02d8ee91fc20a1c03e80110c02195445d866c832b090c7564149800a02b4273814909b202f41f483d7032a397c7c44195823a077c0f68172817b3f441f683d3017905262738005029202b424885e9062a06522f4c5fb0292091c7bf80ac89cf18c400280ad0c2a1374272880109ce0f9c1f180bd817a368a273c8010b4e16a47b38f4f07de37346c644738abe2ce20cace67032a3c221acc5a30b4a0d641b187b6849b0f241ea8d8c8447090cb3241b787a2366202ac3d51fa1001600285a70b52093402a81571f49015612681b700aa1dcc3bd855b0ea6001405684910c0a11cc273843f1c463e842f484db0e7a3e347c886b904461b7c46288c7107e21a445a86631f0614e41d3c80500160e9a331ce4b08363b843e38dd689cf169c2d481571e9d11ce12680050b4e16a4239873d02ae3e82239c1b70c0a02b42489471107223241cf824d000a156c079847309de05a427344738b4e16a472881571e1503ce30280f2849b06dc02a80ad0922156c12684730cc6181434b81691c3a13bca388e510ce21aec7094697872202b42ad86f70d6a1c3c30e8ecf1d56011434b470f8c0a083c05684910ce251c47bb86e5118a1fac32986551eaa392c76e46718c0a1ed2331c055036e09341c8820f015a12442ad8ed31c9e40d47be861d2d8a51c441a81690dee1ad4331447380aa19c42398e4e8ce3015439e8e4908e705a402a81b7049a0e4410780ad0922156c37b86b508e65b1439e8ed31efa1874a3888350cc71fac32986551c2d11ce81a8741063a3d1a126c0ad049a392426d900f07a23f82126c0ad0722083c3b9877b0ab61d4c2d385a50b52180423984db0982393c7058e330e7a187435c824d2e46350a126ce330a7238a4725841b049a383a239c7730ef6156c3a98473072216942d4873d051a3b0471c861d0bd23fb435c86632e461c3c725841b1dde093612686552811198e2d185a70b523524687844d1fa10a3605685a30b4e16941468d431a9215842d68b93027638b2146c5a30b52147c1d68d1a84bb088c2d185a71a9a147c6af42238a56168c2d385231a9106de02a87730ef6156c3a98005015a169c2d28e9d1ca63a5c702873d036e10fc73682231cce17a426d8e7f0e423a1427a8d4284470f2c38e41b79d3a3a5c39e81b70bfa392c72c82231c8a39b2111c25d04220e4430e8283281101561118e9d1ca63a5c2fe82110e7a097402a86631ce6392c72c8e451cda0e4430e87e5281220ec14693f11b82106c73346639d3a01541088e970ce2198a02ac6b90d76015473f46718b4e16a4308861d077e39b2331c39304ba3a742fe87eb1d65097632986551ce6392c72c422384461804302903484470014111903504ba0a4c056849104c23df421f84c11f4a11ce80a83d11fcd097608e80ad0ab613ac21f81711f4a36e41ea8fe68447047405684910ab6088c23181030d7213bc47296370f9e516443488cb1c1a11cc9e68fc108360932111c04104463aec7678e511d461aec9e688cd0fee0972111c243015a010424882230fe61fc446488b50ce2) (ReplayFast.packedGroup 6 0x17162e285f3162e14ac58d45f38a3e2c041d6851f240e493c1218ab28b8b4cdca238aab075a2aba24bc4970b8a17a656a82d715d9171624b844d2ce60b5c2e2433f8552109c75e95e51c310ab619f83450559179e3a185ca8bbb497491e874324b1175690f921b0e8647aa2e2cc9d08a22b6a2dac74908b659d22d4c5391822570c65482d91639169e2fe873d0cfd16962fe873d0b6a117a2d1c653072617f435c940b2801142603b80a888c71ae470643a78bfa194c1c985390d72229c2ea885110de0e9a207c03b081e2152155d13722760f4489a4189827619e2054c3c30bce219c02582092bfa050405484cd031202ec7a482aa8313219c02580a92cae57f409f8cbf07861894a57820902821884a52959f0de2137c26685e70cf2187c2f085091b0203b4055841b0d5e13dc01781890eea0c7c0d081870b4659342318b650b4a4d142c695808b4b2d2461c45a39822265c65a93f88a13179c104815d05570c54070c0f71f3a046c28c40a9827e0f0c312861f0bce178443394af01c202ec05486af1f3a00943b6826505560da4a8b426586220aba070c867009605c465f83c30c425294acf815d0c4a52bcafe85e7028219e430f85e104120384277866b0a12078c07696870a3209942638419205e046c1888997205e30e423185a326ca4a3c93391ab274659e491445a38e7e4d9c896937f0ab248aa231d27325a647bc91f812925c909962758463023211fc192835106f60d3c38b82650b4630e42d2967d132516962b6855f16de1774a448b7a8b474e74912928d224e5b1c2c6d26304864892132cc110b1a09942918ca505ae339a132cd471a3232b46af8cf519761a0c3c9822904c91636ae1852b0a3e2e446a68d410be633aa284c0f7083e02ac2758113005d13d60c58187005d13be3ba86ae89cf182c23e804b08210fce1d687012ba60fca26ed5a70785125e03d805d088a073c249c64b08a2116c5fd448580665972235d33b2d0911063cb81ff00e62daa09ec12f027a0b5221fc20901a20682208cd772e010f0e3058646877b093c12890de872b1e8c2c685c2815b15bc056406980d201940d043918efe18ac0be83c2843f180410f4005800a195a035c00500d50d6600285c4851b0014249425d800a2a3a126c005102104b6002812c842b0014b0b4087800a021a102c0052e3907ce00294d682b300140ac41f1800a3de20f6c0051ac5044e002811283cf001428441df800a52320d4c005035104260028108836f00143c441a1800a07ca09ac205026902b63c6969480ab07e41aa8485295900363518010800f002c001809e800b001402a80ad001a001400385a9294a0f241ee81671f2102b600280ad001a001c2d48615294a0f24711419585620512056c0050086003400385a70b4a16a41e483dd1b9a3e440568fa509724fc4b44883d1e161f5c6e796551f19048625c8e68801b04847e880050796079c00683e300090516030950c817b0d84a6540058f061dcc3578005077a051405e841f088102f60a28005077a10640d080bd1fce3f847d58fd10bfa194c0db81951f9506860d08144836f02f40a28fe70d7200141de841f1bc2001c72f8f8909ea125c0db800d2bfa138471681030076097423841b7800e397c1eb8f88832b001c72f8f89072200141de8df31ca218cc2638e2d0ec23c447e895fd042a0034235945f198d0526a0c94008047008c3f641458f061dcc3578f5b1eee1a8c7ad85a9000e397c7a781451eaa3ddc2d18b03085e5b0462e82931ccd05160db8f5b0f0607c43b985a303be16a420841238a3e349a05ec005077a048c05e8f61000e05c40b28e671ece38740818def008258dc3e987f3028a02f400381711ece059470e8def1cce00141de81231ec2040cb1b87cf10d216a4a528f4f1bf60c547844145801a396c30c412182e2001a05ec005077a065400340559bea0032003c055000e02f40d08e66817b01546bf83e70292003202ac00703da01540b4839f000a0ef42d185a707ce0f3c29a800d0922135425f843f028a3e347378e2280ab001c02a81a102d2387202ac0bd000e07b402a81a11ba5015602a81a11eed015601b93f7053e1fd4a2c87c900aa064c051800b024101560d093f70fea516401b8005077a168c2d280550e62165c24884bf2caa3d8202ad3f70fe222d4300805529fe3b743298e4b1ea907b605e8005077a35d40f68d8d083236546d985591b3107b60f680bd1aea093442d41ed800e05a46bc40bd817a07b46cc424d800a0ef425c84a31b72048c6ce41ed800e02f400283bd083e07b400683e71eb507b673c8005077a107c7ad8169087e00141de85a30b4e0f3c29a8e23097e3e34127812a836f001420e83bc817b1e0c3b985a30b522a0c05e86b1160502f600283bd083e10fc05e824d1e9d02f621f8005077a107c1f0824d1b21001e0db8007017a0032003c43f000e3e420dbc1ed036e00341f48d9884bb040c24886bc836f10fc0db8d9083db0fbc1ec83eb001a079e21f8f88834300141de84d3293d065626f95fe815b001405683bc828b36e47be83cf1f4902b626a949e80ab0a2442e40118526093c3074007836e0152002c145000a089c003800d000a00440ca80ad0ab65274348860b0ded05160ca8005015a05140d081e70746527400683d7202a1cf480741e7815a00140d081950ab6)))) (q (q (ReplayFast.packedGroup 6 0x7dc559454f86120d3a059c0130165153635487070979115625c912c86d70dac35943678a8a3862176d5af1c310a5e46e8424852b12e425b931e851b12bc25884ab264d09be1588019071209bc1a0828389ee0682109c45505d906e6a66972720b105f63b3932282c705f40b19087079242120b1c3d507c24ad20adc08f01bd04ce0ad8163034104ae01581e303b604cc0dc40b1830e0682052c3670426022c058838904f6153414680470506566405295ab03022c0c9f081e303b607ca059c01f0b5d029605882832b320a342a6812b04f60344a5782cb014a1a4c8fe86450c9604ac13d82830162034416580a5295e1a4c1b3821301160a3432294052b321de405991fd0a9a0a5c14a920d085e484a284d72504ed0a0e14694c901620d9c2a6812b05060a5c8f983df07a6153a141d23107be0f4c901828324190a36284828d2ba9153609593ec8a1302c42848367005609ec06895332a960b2c3bc80a518a21432284c509051b1ab41b3812b0162153414b905b23d60f841ea91e5051a479a2a6c6ad20d2487c1f083d524064834146c41b051914260588367025614242a6829720b647ac1f083d50a9f479414191e68a9b1894834921f07c2531432045098256142414b861523e51426834921f07da48c220bc49305c60b941a5d673089a2bb20dec1e303b606f2160d48b058241741f6920085830f7c1f090668167198420b80b30a9e1984a3980b3135a0d2a109c12b0ce2084a14ad49917f902ce045866128e602cc20b428f815217ccacc428da7b212ea095c0b104f604ac0688509051a0a4c14782950be64af214ac29525b201b41e492c4835302a403684e682570a34149828f04fa49d4148910f016209ec09595992486090c0d492bd0c1602a496c85a7212906a6acc81a9052b42541f092d88353529496283c925b104ae045838900560afc160827f212a574409592bd0c1616a2095c62501160f3c1f292c525ca070cb2292dd035204ac8b3427f808e018413f428d816209ec14686ab0529142617382ca852b02c41469599051e0a4c97792d90d5a0f4c1f683e916064b1484a92e50a621532146c28f05264bbc13e92750522443c05882bf05820a3495e92d907a64b14b93841b27ad0a361ef92d88507106c2f7427fab56080c146417da582422c1e792b8816302c414a827b285205f413f82970b8a475a0bec295285202c413d91f5050617148e640b1852a05f414b9231016241a41f6921e82fb0a548f9861501630a54a14850904fe0a5c8eb827b1b0217846488669246202c40be921f06fa0f4c9064509852a50a413d91f5050647346c085e1192219a48f980b102fa47ac1be85088ce309fc14b91d68c9714248f9463382d618b60ae81a08c2b47ac2eec3ed20b50a5614a8291052609f4147827b24ea443c2e2d7251b0116a696c85a787d60f8497292bd2786013c9e091670d66595c24884c103264bc496e860524b50a5614a8293051e09ec05885a70cd232446c092d925de05f42f083ed07a642541be92c4816309ec35680b0852b0a3c148910d22120a3c14883ed07d240e40b882948b4f0a4c13e828f24e914261e991e6852b0a5445f44dd80ba57a2223c69f270510261c38309010e00ba1b3c409088d0cfe6d595ea855718cc3164223824a1fd20f7d59f132d07760ee81ef01ed087690d9211242e474491085390b4d049601d94590f92504a073c7f5043902a605480770c9605acafe81710a1209eca5280a900be13742f9805d0c2a007c00e80e70c16012c19f841b0182191c09f861f0cd61abc3b6877503be1714266831f0aa2064419981cf09220aac2d4812503364de492c82232435049609287d10fa6208c3f983670baa17740208243043916a696492d525a216a496945c58a12182cafe80e7015217cc02e8615294a017c26e81710c960cfc20d804b0b89195e3a187412715171613d81cf0556171432b8c1126f24d6c90c937d26fe1cf4b1746578cae511a19fc16b084e00743239725027e187c20b86af0eea077c2a7833e8c9705acafe85090152007c00e860b083e16042c98647027e187c357877503be192c0c8466395b60b5c57a465785b20bbc64a852b1931192e1548341055d142605485f300ba1854284966a8c6749942288c5a8c5b2afc56344978efa155a155c2ab092d18ae30290248be718941e145e9a83208822d6d41908bd16963008605237110ee351843a89c31a8c22f43f3807a215214cc29f0ca61412073c1710a121694afe81cf294a02a402f84dd00ba018430a839f01ce0a64155c45b0d423c8214cc63100e20a645808b1707e62b9214cc493089a17a2073c5a507a2039cafe8509039e1694a5280a900ba018430a82990556460c2d686a12ce50aae0a095fc853357f428481cf294a02a402f84dd00c217cc0a09147048644d2073d5fd0a12073c2d28b030d325294054805f09ba018426f84c709c2107c20c829907a2451c87280e70be6090c1554299a30245348d5918d235a4674874861d04220a642d14619ae4a09d228acc3f06f51376afe860b09ba191c26086210a291696054807701520174030805f294a57f40a091370c2a04fc8a482432cd6182c323861f0d3257f4248827b0c86466430c84d909a613048cd91950b4a464230cc4dd1822464a30ad3e121fe0b2a307c2dd179517ce559851f155d) (ReplayFast.packedGroup 6 0x13b42bd848e84ff124413f45bd863e0aba2c4c80b2796593a2aac5ab0b89119e0028466899700ac265412d840604b214ac4b10529110622d844083671e640d944958f2a125200dd5f1003514f629e85bc89f714f427d42f7800a0bda17dc00505f50be600282f8836f1ca40db454f8f2a19c22a6c1fb28ad139e27380a8887f0e2421f4337800a0cda077c0ef0cf914f6388867c81d71e4407545098bfe1ffa13ec27d2cf114163ca85c089d30a7c28242c380560b0a24bc4c32c81120e6268bb305de2b0223acac105de313220bc4a7082d10ce219828d0ed110ce98f9325096e45ca0acc08f0126056220bc4ad0c950d668ff824324910d3638f8beb155a0b745e4434982ea1c7a198c58108550c2e00a87028187030c90c41c1849e42fa09ac2a9067a0aba08ac78d0381022e08a81a08053022c05d80288117022c0148135055d0c1642a9559280109363cf8d32826b1ab40d4802905521ab4a6494af026907561b48ebc838b0714b75836106aa2f9a0e2cb4116662cd20dbc30b069104d61b48482825f13a4089970282471494295812281df00a405d8d16811b093c916408b9dee00a2034c54d036d00a6034808b0c6200a40028bab177e2ebc5de878d0dfe02345dc8cbf0f4a14c428b93e3176a472c7528bb0811b08042958db5104e5a5c5d98b2f06a211d2045c029000a2efc5de808b0f4a0c12045c00500522ebc4b18bab177208042958db5104e2cbc09a8bb28053023404580290c4a19bc11387b1041254cc07740cf8b2202d63d08758805302342ef808b08663e6c10480f5010e52f406780b5005e02e4a209479295e5c946c090f92a660014034812f005205cc1a6824d0a2e5c946c086310a7a07140b181d50836595c2268508838b2d945a7844d092e071461d424d8662190a0f5c41718a502360459609011a089c3d88209011654cc148408da0ae022e0458c3f0cd6022e03b808b19121ab2045c0050662190c356808b000a05c41048077011a52bca23853d089a5422045c00502e21ab40b2820900ee02340f5947902ba5c942ef869100f20d044cb81ef011616cc28c802f0c1206841268358811b177c06986a71d9253c444693e30ede1dd4046453d98960b5c6154021804241d412190648a1349c4964923d23d64b6cb3c916089eb230c9cc449785ae30e44138b42860b0014182448b831649da1a0c3410a4a14a463c447581725ac2235c7790eb1105e5a58c7a878b0f4c859436b822612321acc32503160c3a0c3c1870a8507be28b81ee869f0f548fc41f58b1207d21a1d5e50916153a0eacc5318662ee461e8c79045207520f5c78103d6020ca5281ee868331942958c60838b071461442e386b20b8a058c047016200ba149c1e5092d0a0e6048b3684ff122c0ba40e19e920382137c56b0ad22d020aac46b02aa11d497b83d3264105568d283d11425022e0aa808a849b01e4126927684bb15745cd41098212044c276424d80ee14f40fac4f506f506e62eb85e30de905be87d816f26a60fb4858416f87a60f5486e40ef887e471a06ac0ef07a20f748fc40c3ac0647ea059c65f036d0256297887c80d31e8404a4005800a01a4aea40a583d219bc165406980d240bc0598171000a09ecb35838903720294b928341049a035406e8343097607d430586470c420ffc061966e80d302cc0b7800504f659ac1c481b9014a09740348c8884bb001413d966b2ac6001413d966b03725c94b9095990186001413d966b28a602940dc80b32b3212ec0b8826f0525030e00284168167030c9da8283000a14ac23c80b2818709ec05280052cd61a2c7b186130cfa06e4b92834f299e4f8476c827f0cde0974061434f83b607a406c868702e50d0604995828507001413d8a3513d909de2be8e1884df013c1b540c3800a09ec061804f050500a61a7837a800b1a4c0dc8029295e1894a7280d107120014052827b0412549cb33972500f210fc1378215812609da045c47b0a1d00a60dc9725000a09ec322947e8043093c12491c4800b082413d81b9014a0084a6e838905ce155453f94ef1db21894337802906820cf40024021841206e4052827b00420e2406894e5042a022c1a08508804309ec173866b04f6029401081b9016a02ac2f790f9003e18641e24693827e06e233fc249229517be2a185ee8cf31e5438946718f2e1e346ae465d8c06181cb6292348c970a348d941f583ea4f72322d687205d185609785ef8a3252f22f5c311063a046a2e2c7ad0ada157c5cb45af8c46569a149cecb052650d2141d65b0526084e2f5821321460f74862421387ca0fac98941f584260f3c0fa8213079e43c4149911681df47fc1e49208816313dc05840a781da03bc023853d014e0a0a1a7c311069d16a62b696a6811b011c046809109c6044c288454f8e5a55421e2c0ab017200bc1bd81870a9d06e635681b885cb05bc0b481ba85c701ac1e24069802623dc034429180d208ea0dcc1b929b907d614881f4837306e417185a929ca1a2c00e807b008e40ba171c5a904f62eb417394ee83730b8c2d494530b5206e2171c5a904f62eb40dc944a81672c1417182e515e9007600e80b28b531ab413d8bad0b5e0344a3f80d104f602942d48c3f05963b642f09487297916be13d8bad01a202942d4865d06f516a610480d107120d0413781a1016a01e467845a783f6)) (q (ReplayFast.packedGroup 6 0x62c0ae841f064a00a41328f9d012710fc5a640878122164404880ab0622131c03c8209010e0e1c049837a815700a4062408786220244263815d0156021c1bd40ab8122131c18880aa810f01e403b8209010e0382055c0790412024e05d80e0812301e40ae818b041213ac048802b012611ec28c8543064a58d424596328127062c27583252c6a07aa048c18b09d60824048847b24c2024c1ba81b0812700a4062854300f214641048077012649dc3c0806d2b3d024e05581f501260aa2048c15d021a02441ba836d016306c4afb9487059210fc2f08214812300a409f818b09d601dc058838701060dec6088453048e1ac4149847f1d86024415440b1805203140ae818b09d600a409f8311081a139403b8491041202c4089807900ee0e440fa843f276a08ec16886f4872301e403b8209005209ec1c882d109ea46a4913850b255513d63aa87450bbd139622980b10d6110362758491081a469c91293992552094474f440d80f201dc1048c1105160e44206922d048649aa206c251049647121c8d4870c521dec16441eb843602c46e7411381da02ac316808702260642058c20908fe23d42a1408781da021c058418b83d6139405c831f1925061e0c5818683d71364086831f005600a409f83150de2136426f84cd09ca183436984910f4e10340ae839103d61d4c05d828a848f1ec47438247202d0a2e002899683d700ac041828b03d613d4288439196ce0e4430d428b841223d4145854283d701c4014839f0afe19ec3a980bb03d6001445186f48ea701e4015820901c1103618f802b08191ac62bf95c30a4635246e48d3c8cf71ac42aa4511a34e4e3491293990206586a206c4d909ca0824a8983a50cf50e46288870706fa018c20683908d63116431b88d9029919ee358867a81af07a408d80d68e8b159c2b68c128deb2edc5dc855f177d16a62d48b76888b50e482e824320d90d7622294e284df09bc1ae8c1c8b070b6464c408d811a435a15fd0c701c644920acc1590261056e15f815a85b7490416d91f088af341458884571a6d035639f80d4859f1d14167434f869e50d220bc517082d146e2d5851a89ff160c37a4415806e00cc87a414b829613fa058c3870161102610d8408874f12741d340d58bfa1052061c0d5018509766e5825d0ea51b9e60b8561183515fe2bf8b9f174e157c5cc457f8dce15b42b08d5883a71e8c2bf81d28a1b14343ae47af89425b523a2c76f0e891eb636d884e8f5307fcb48479fad5e2a4c5758355153d1e4617a969a8f134b4c96b870925b5036e9ec8e0701b51e1e587844f15f91dfe3bf87838076010487a477fa26e00f4873477d8466299c61044a5a34e4e74252938c8d371a6c224477babf208ec15f81130a7509ae13582c48ef300dc03a47738b42570227dd6992cf50c3627d830d058919fe26496408b6716ccacf413d8492090c830406f859604f4a89402f80de00ba1dec3bd2466095483542d58cfe4272137c26f05050b1616a82c48dcf1b9c6af476b84aa0944832444584aa094482e40db888a110c06d90ce8ed3220c0e2823305e62a4a3b0c5192a4d189631287610cb60f8c1f7909a8cb71d8498883e52185153e22d84591569146e2a787910f36358206bc0d70cb5048e09185290a36351a288c7450a211d861f583dd07d242823afd1fb248a091484d475995de2c4c1b08a968eaf2e2422e8a968eab571461042838506300a034c1530a221dbc03441b79b8e1b3c0db47539742158c5ca40698eee1dfc0344749807e43d23a2c7770efe1e04034424d8246093239cd39526364684250917686c70b74598435f85ba2f4a1aec56f167507ae0f5835d19ee0d8c5b8435d86be0d745d0472d8dba2ada0d0d5fb17ed023eb19872d0d9d01ae03581a1011e00ba161c7a105861aba037c4f700dd1ca6af785ca843f172ca0c821e8e4338043f8434f8e420d3c82e472187920f8482f46b588561ad421241c989661cf40e4471d8792412238bc3c921651c4e32a86de8e2341e4159907c8e1f413c25c90d488ab115487441c983922382385caa915662c5455c470395522a341b08ab8816758740598ed88e0300fc6dd46f78caa36ea37ac47f1e811bce468870a83934ff40e446e78ace3542239c56d08e51b863d2958c8c1f183c5f646df8c02598411246dd97ea0b745e846bd817e014a00dc68b00351ae630596008b5b18042d682208d6b102c2cb46b385ce1aba358c0ab2a4d1aae1f790988d53533cb3546818d0215322c4c5390b111a9e0f884bc8c4b507c31290d107be427a312c3ed07c24c82187d06307b64822181c6250605022e045830e8d3b1b9c2e686e08d2f159c58e45698c165bca12ec1050ad2097220bc41708651a4ea3993d88d0f06640924671a5ca4b8c34e92d28cdf12e4910465f86ea5be216dc24725d104460028110836300a43558b4c835706c40d581a0822300644b182db1351022e088808a8c97090c92945c18b82192a244c5450911170631e85c119f1192e2e08bf2858f0b1cad7464589725a2230cd44f17b5184e99091a909724e822f7c2f30bdd17e62fc8ebc8853386421445f9939238621b3c42506ce10aa140cbdf17ba0a045e141b7836e4fac1a345ef85e22bd22efc5f9174618f459e45c58aca11222e0c63b0c6e2fd2164d5f900c257dc06882c889e301b40aa448f89e2) (q (ReplayFast.packedGroup 6 0x1532066c0d101990be624e904c83b7001424141a7806e010482541358f3e116c5b240fb840e1292003c0072335027e29b880480670a7c3e64007800e0e948bd4007a33600cc1c890550c16001c320862307aa461a019d1b7233600cc1f491ac806700cc0b890548067076c8db4007874e41541d490eb01c600cc00291b90d32450412785a52dde1fb43fa87f101f61f2440482f9056200440d38007013e174c326915500fa09e413a8333026a0c1c04e43a9a2820e9c82a824f000a169401b82210fe222d48dc8699075250048c743a98752106c8bd43a9874e41541f0919a874f0e4435643a587c20f7c82a8391236d0e5600e807a872306a48bd919b00da0f248c341db87da466a053d03d014e44820ddc1e303b606ea0dfc1bf01f10e262aa8b9c870f15b434b437b96e61e4454a436d8032031a1a0c01906820e2406343418f0a13ba19bc019091a121ca47813d10f90cbe2f78b248567548c478429381320aba051d3f70fea1f243f6883f007a194c040840729fe028c29b8b1e82b3183426c831681cf12ac36c409da54a027495880e70032027495892a507be0f4c94d85ed2539039e1f69082813b039c84192a50526039c841809d254a4f0c1f592ac81cf027495280e72476478c79380190cfa0acc94d860b2bfa02a423e92b3025249bc197806302b10cbe33e869a85670acc04e430f80325bf2159d2a507ba0aca04ed2a522b20c3c248809d210657f494d84af065e4ab4b1283c925390276952829301ce48ec8f1824522b24a9419b929f013a4abc20f91072566039414f8340813b456419b929f01ce48ec02b91e3048a0c3c2488041254a581c88380e50102066404e87c30f7a1de219bc0e72476478c12292a50836106488392b3255e0394300829f28c90c3e073923b23c60014121830f0f9a4a6a187c33722b20c3c1b5c0190bd90c3e8f192a521060c3c94f92b30ca600321a0c3f30f921fd4af5430f81ce48ec8f18243000a106c88392b31b860c3c3fa4337a54a4a741e4929b07aa139c841430f883610648838687255d0a0e300800502920cda073c0e725620c3c841834105064a6a1a0c30f21060b96030804b00f50a0e8f18251000a0ff417287f5079a20ec94e862f02ce0a0a172c0e725620f8c956420d8fe222d4b1440e7800a478c1729107007a0d04841824f01ce0b9488383412106038c8f1824f0f7e083494e80590ef1083643287c905ca441c1a0908301c6478c12780052e4e10b495292b32dde263c351800d0fe2118432883eb101222d417d85cb06c208321a0c5f300da4a6c94e83c925490b96172830f861e4ee494e430f87aa4a92172d08305a30184166c04700f50b26030807a8567059c956429387c24a6a141d159078e12bc19783cd255a594c94e426f8caa194c941424d8f422eb2123c00508e9089e30484d5040a204a10ac08120365564aa742058e9e1d3410286a6842343e496f4209ac4e556442e4131824604c4a8941f5ab3212ea0f5c44500d20f841e48a11069d079605c861a8397236c43f884b039507761058531072903e600c80f883b31e4c3a541c78ee211aa0d8c26f050501ee00c807a835715ec23b81d90b861ddca6c418b8db631f4ae44123824609320c4c03d0441061e2ca81be827b005c00f807a81bf017406f410d87ca043207cc00501f1035e0f180d6821b0f2c85740f9908a2cba07bcb350c322fda041c0ab0106419a07ac5950eb503c620f875a81db03b41f683d3215903b69a683d521ad034606883ed078903469aa83d521bd0336863938907b64cfa058d22127160a7c89240a787b64452048cc7326dd020e1ec920a80f31a94b10405384220e9a00cc0190272014c0f280190c4e014c3d8822700320dcc0d8407789664652029c0910032057402980ed014e06ac0154053812205740b2807900ee006410484cb2b760dcc05840198412043400c87750b8e020c02980cd000a0d02066c01901760772034c13d20e1006600c8029027d0066048810d00a608240b2815d019a03c415880d1087e00640c380f900d205541d485d70bb2176c3069487042a0b34a158515064903c60c480cd8122014c10480f1075202ec2ec945501ee033447940f181220434278406986fa175c6e6837d0e2a17842f180f100d10246048802b01ea062c026861481230824086831d0121062e0868209012106260148b4c82271b9c59f41118c02044a086c1711dee043207cc693299903c602982090aa60daa070c65d2875021e150905a80a700a409f808700a605c4278405380a602ec07c40d3879e45f2062c5fd2ced024e8e882b32381014e04982af063e014c0b8816501260aa404384ed041203dc06983668127014c0ae802901260314015805302ba061c05840c580a601e403b815d02ca05c40438029063e1d1c06281f50125014e0a082092dba021c029820902be038407893ff1a2e0aa43b082af01a617ac25f847f0851038610480e0817337341be870716cd021e05c8079010e01dc0148189038e044205cc0870172021c09d96df010e134c9ff82e4811b1dac0464113822648c42fe9232822717ec2fb85f52469021e0a08113010e13040b8815f01764ffc1d282651a2e046c3b04113810e04360b880f9841200a4a178b4c81c300a4ab340ab861e0fbc1eb905e810f08240438091aa2603e2043c0870122) (ReplayFast.packedGroup 6 0xb7c12982e908960cd423f839d083212341b7447f893e06642ce859b0ae622543fb8dc306dd100e044859d0b36124426f84cd073a5ce419a41e187620fbc1d7408181120eec040956b06f210641fd839d033204fc002836f08320e7434c80890c1a16742cd81e10ae615d4248849f0e62590419a41e181121834445889110d222dc23585cb066a1cc40f0408187760de41a980892ad60fec0448005010257fc20140818112124426f808107390d2e3b6834a88d7127c7a543b38646042a175c6c1020e0eca111c59d0b3612d402185ff2dc50226175846b01120eec25684b905be05a41fd408981120de420f822288d7088c044837908d6107c1dd446b84460bac1b785fd01120de41c68045074220d441f8db7046310741a9422385d60dbc1ce822304620eec30b81b5912220e40da838c846302241bc839d04460dbc175841b110e0d4a111c36f05d61cf42fe808906f212cc25484b707760b7c1fd93c3075e106c1a9869f1b5d0226175836f09060e741c6829f01120fec25b81990446321a044c47f05be1cf411883bb01120cd4267848908d60ba223fc4a908fd122604483350e7a08c41dd84cf09120b7c1eb86b9075d12269e18167075e0f6c1d8448385d60dbc0448335095e0b7c25f838d09960eec24183fb021e12941a984890a020ba41e7848a8997106425283528907022419a84af05be12fc04c859d0b3e166c1cf84b9090615144478d20895f0e3425783bb095a00fc2fe952d074112be20c848d891a0d4a044c4af077612341a9808908320e72246c5a1091a0e32257c03f1bf911fe23f8616894b1684246c6bf16a2215a243c5a10b3e500a23fc47f27ed020604085a10b3a3ca4243448b82ce0ec2243c59d0b365caa234c839033211a2241c37906a60eec30184b9090508c62ce859b046212ccb7044038762020420193e70909120e201884d204111fe3fb889488f71a845f882d9192911de002965e840b5c94348802b10261824377820481e71cf425480f288eb194c217866d116622ec41f87f7279e088222bc041197906b602381ad03e5043661a845707c6043222bc45707b20f5c85044578d564bea05bc019016d015608e855b00a910fe1ba82c28877006456b8c8f05de2f22204c63100e90d96300836481f7102407d9077000d10c607193e4881f1c4421f418d831a1e1a17cd0c9000e0be4828440981f61294003849d233909c613885ca86830d04319408b8682022a102c3410409089e1a0822680d70d04035410986820422097c341025d0b8e1a082e282670d04099429186820a420f9c34103e50fd61a08eb083e30d040f8434d86821e8439181f0869756a423b96e4868f2aa42288be8861b0d2c22d967280c7018c166426ba5aa4b2c975843b23e10976348881281cb0d04072410584ba40140828d2f0ada34a20fdc56d03f63f5ca18826683b312d40ec424b89b255020f3c54f1566117460c41df85de0bc4566802918fd05864e0863e804b0d040b081e6802b005401241cd8dfe1dca012c02504d502f62b680bc81cb0d140ef8408818b12b4257800680eb415c0368075018a0fd41e88672818b192c90540758496094482b806d07ea0f5c8df400d8e7e0312004d167226200248b0807501ca457c32982d1001a4112072c30d22b6106c0044075a28644c4121830d22b600248b091672262106c21d915e801307348b2830d22b6438c00481a92089002689891672dde1fd43e4916722c244c414f940f001200f407287bf00ea093c89841cda2c20d1c8b0830d22b600642f681cc868f0fb4822430d861a41140b8916300da0f2c8ae432b851259b2186c3e122c107662598006839b0f4c8ae41a584d20c320c6c4510319003e0079563039e05ee00c834c801f06040e780190eae0694aee81cf001e117469c400f834a07dc0e7800f02f634dc670878d06c20e2a0bdc45d0349003e0d2832b039e003c22e81a5039e34ac77884511a05003e41588bd105e212c3f088290032003c0bd87190ace540cb5e971b07f24f6422b878d08ba29246708d0306fe0d840e684312b4a22a437d85a2834b00640e781d9161657745898181152e0cac3c393d907f25414444883100322c4c54b8759034907660e780191de21e1a0d2c01915de07e447341a38ace1c640bd81f9105e20ac3f0884b117a068c0d295030a8207640818667081d0cae0e7801906550ace134834703c60aca235d6010bb61312230c0190dd5114e280815688971404b2c443fa0fa43648668589217110a607180e9224510361c186ff0f890fa6848841921110c160718304840f4ba49d3873f274903ee07d8207096e127c9c843df85b23264640844b19290f7664d8bf705b22bea1afc2ef06bd0f261e4836315220b5c54643c996e22cd454a8b7508962d6a1b1c2ef06c50f1e05b801b06990a562198295082e12d49ce40c5878e174c06240d387920f8406943c98e3a412a1e3c5fd0dca453c7de42eda8e619a44e482ec80ef01dc8b741a7834e44dc01a9060810f40dc04390688483178c12040db81b62c0a1e2c5790bae594a1dbc01f002e01ea1d4c0b70f5a1df21d3c7ed0fe61eac46483b70ba24f321d2c7f500821b121c8c5ff28010c1e3d293e2835714b40d5415b80ca056a10bc2410bc6085c2eb850d0475086610080190f51052e0a5954280d7086403540d18a42))))) (q (q (q (ReplayFast.packedGroup 6 0x531c5b0934b0a66124a0bac09d00620f54305949d298e4954122920e814711f4221409d813a06a4870841b2176194c0028007006241ac02086a30dbd02760a096068063581c0a09607000e00c49108041271618040d48311218e027423b8101045900c69c59221000e010496d829d083e106c9c2963d26c1007634582b10d3205940d4801d01f209ec0f782010a7600c4023869106220dcc18f96b5191203840fa80a302ea030c11287ed0ff2091c8b5971f2289091e11287f1116a091c24882a5051a12c4139932d28024c2a0bac0c5079609848ed920f0c8a44d2051c0e104f60ac4126828b044a1fb43fa87f910760e84ab1849102fa11540ba82ab0102237405184b923190aae934971f26950a2e89d922b0c8a477a126d2f723fe49241ac832680b7016c30e824304bd091e11287ed0fea1fe4a2c9637020248e4b8f9296840300a409e41ef81f21a2c1ca81df808e0aba0edc38306fe0e04659416184a217ec0b041c180322a720cec2e500e9062e31194e082db0b2403a414d8c02067207cc01901f1043e293818a81f359ac5d680f90d661e9400282c7055503e607c8517071a18c45d680050d6609343d2814d021e315c62c8abd18a607fc1da818b02da313a087c517000a0bbc0ef810f159608041da818b158605b62978246829b00145508baf03fa2ef407c8517071a18c45d68bb9071e4e4c21b852f06a222740ed88d5031605345df86d3042103e61c682e72cd602945d680050d6609343d281ef03822ebc5df8bb9017a03e409c816c838307bc1c68069175a050c173966b014a07049dc8512838307bc0e08bad0d661e9414541c1838248620f7c005071a18c45d686b30f4a050c173966b014a01b4289838f003a32240f79446871f2ebc5508bbd17722ed40fe83b4871b1ab45d6438788b251b2180c30107c21c5a1bcd3830e7e4e120f0d56d03c10b3e00c867d059e188c2d9437788f6198c55943658ca60e4c1108365188a1fb21b7c00509c10d4e0028430842f085c03a434b869640f41e8903a86970fac1ec911484e3410481b829d20710006000827085c700a417182e8866b44ec25c922a86471804315873d0e41061e191851f0a56061c58d82dd194d0c8e19185232cfd0c8e0c38b1705ba329218dc0372d950c0698a92ff07aa4292175c86908c505260a493e88543010415042e98dc60e1c591856116510b8e00280292a7e03045668ac50abe1eca16fc49d093e001a150c62b0fea51643f6886908020ee42b393ee852b180c8cf42538f225a82118c6dd05de160a111cbad018e09a4153418799ce14ac67540f58276048a059c0290cfa13f2044d6f7003209340448315185a04e407a83772dee00642ca81c72ab606f4059818681eb0ddc07a400380061032104c00311f107c600195f483c3000c3f341b5800622a20c3c6a91759043e56382ef177103d609c818681130ddc07a4081882e10cc14a81d9234d0096002848480070094001862329c20222012c3af021e020416f802507ce0eea0d5c4c30895042e081849f2c290096085802481030204087c3b1004a011c187800281030f941dd810f004a107c1ce85a1083602041b783531d5e2034235400380060ba2087c3fb06420222001c003021e0eec1e582de833b00dc12282208007043c04483bb000618240ce4003821e0eec00183cf076106761e683ae8007067442188510112000c19a84c3021e0eec01281672c820fec398836f044636dc118839c833b043c1dd8089090e0f340ce410f80060206044860d004a0c5c26683348007020416f80250006042e027824b0111000e00183ba8103042c24c83fb03560bac040410b8006042c4358841090e043c085886d10a2009420f839d0b42106c0da836e835721b4428886b1082000c01285a10356107c1b7839d083606d675783528357121c087cea9004a0f641688d8a8217000c0448f4b07f655ac1dd400387960b7c00184a302160bac43588410355020604080888217022404083fa8007000c41a87ab10d20f3c2438f4b0215000e2ce859f021e11bc23680030b9a0e82087c86b10820f3c243810f0217042c0d5c3cd090e02240d5843d1f0a059c70441ab890e0f3c6c181ab079a36b20d5cf850111043e4358841090e0f3c04483cd021e36b47c28d82833b0e6c7c283ae821f010c4358841090e009416888e11d99042e0128da105a23afa01fc1ab0ede0d2a012c089007e0fec012808186360e62012c37906de0094044808101fa041c19a8301091902061bc836f004a022401f83fb0646042c15080810bfe0e3470f87ed091a21a4087838f0669043e2ce859f2e59009601f83fb01120ecc012839d01020de42ce859b033a06d42b94025807e0fec0448323073a020424d8335094e0b7c01f83fb01121b1c26282e9021e13441cf802b0846104c4d283cf004a0ec201fc379010200fc2ce859b06de07841ce84b508d223820f0c08103e20ebc0f083e305bd07860f883af04120ba404481e1066a132404086c7073e1404a138424842b16e42dd82e284130f3404041f18112078419a84c906f202041b785ff0d8e00fc30496410e621d343a7875103e200ac08584bd032e0a841048215072e19841a941e186f202042518f4b10de20e47de836e81030de404483bb2ad6183404083fb075e100caff93c1076207841c6801707b6) (ReplayFast.packedGroup 6 0x17a09ac607053e4fdc22b87f500161f24aa7409b849e1bb2045d7251da102269c5912524420a649b04027826a30140138b3d030230640458c150aba006455a81ff17e6022461080b51fe2149c36d889d11aa06cc5ec4089804e0222045c027167a061404585871641022e0138b3d06e603e2013c135180a006455a898312fe07dc0458c0f016a14740d08be3004e30642b58ff111361f7404d8c2117e638bc07c80992d69009e05a8bf30f32064c0d091d317c6022c60786fd026a301428e8019156a07dc1c58803057620bc61086d3109607140138c14838b074c1ba80f883430684610808b181e02d437e8135180a14744018bf2834303e400c81a082ff07dc2a694310135022e05a8019156a07dc5f9808b184204d4602856f0db60d8408a87650a520aea045c1dd183204d4602808b0a4e02d2045c17f011630820d0d6bf018d022e60c8135180a00145dd83750ad600640c98223011505fe60c817f0a9a2294418817717e505fe60c81350a4a301209ac1cf183202d4295813502fe30845f981cf104e306209ac0f9167a164c09a41838032079a0bfc65f01f104d606081828113022459e412b8ede3152052c0a506f50466356836c81b3309c0aa40cf8b320a14af59176814b094c43c40378a020684b084031854e03e200ac2c701f2050c0f1868b014a0ac413d80290cfa12ec018801d0a26046400a93e101b2033c21c849326fe486485f9257266e4df42fe803724a216c208cc031003a12eca4e860b028d00c607c94252a8a078c018949d02fe0a42018c171097603e4a1295450286078c345829300524f8406c812b055e02fc29d80fd02d200c419281190dd2124409a8069038a0a6a09ac13502c50a6e00491eb00d205f4b0a412b818204aa0f1c293062a182434580a501f252749f0832103c6036415782cd00de125c08d80bf00350a4e21f80f8852305a4192428d82e24e2c9d183d100da4d5a145d043097241aa0a5c3bf0782178c0d04107ab2a1b5c083814a813715b4340809b04cd09c6b1c80f8847f0954128906883df07bc96d41e9852201d20d6ca55035a56ea02ec09900b906fe29782ce83731804195413189b206e2089c03708ed0376022831a807f14b401f40cf8a2e04c2041c517010502d60df8029156e02d460d9563046102d60f480b51846033c5f2812d167e0d6c5fa81bf022608fa067c0cf037e00a439640cf816a308c13481bf01ba533a05ac1c7025a2cfc5fa80b5019e2f941aa8112819f02d40f4872506e2033a11fc12d167e301c2b585ab06aa1cbca7540b58b561cbc0f48bf5025a2cfc603856b296a226c3ee898706ea161436880b517ca0a4c71740b586ea08fc3928205016907a60028bbc825b1a3c07c4113822600a455b86951836116cafd411380522adc11886951836145c608845b18361ab40a1801d2d1a025408994ca81bb2fd40968b3f00522adc06e8bff08a2558c05e8c1a825b03640f480f9130e04b41b995a0847b0aa407c41c78032213a0dfcc1f17ea0bd400c8ab683070dccb59408784e2021c14f829b212905f630286012715058692e928927e64d7a0aec4c910c5048e5538bdb05ea2f8a082c17d0ece45e4258932c81eb03d4022803d222103d63a491fa817322d41b740a98e7e506ca11408b98322fcc8e994ea80bf381c11e844880bb04742ad8199037d00ae00c802b015203d402e84cd2c1a02e40e7808b00bd03d60b2801900ba073c0b8802b01520174248808b00121ee48f592db25ae1e24020800502c21744b05408b8d5a2c0a02fd2d701164b4a015c02b08361374166402b80ba0e8c0b8804b020a102c20c805d005606a41b5807b0822017c03087710d12071c2b28f0d0b7e05740918c9301ea4b0a0aed2e105b63042091c3890d6219c2082c04b09ba01ea045c3d72581017600c816500964f042ed95ff02ba05ac0b8836b00f607cc02e832501164fac2878105083e0ab407c4105831e060c3ad972902460414970413389860a2a033c4bf0a0237642a4961100ce04ca145d4e104ba218c1a6813e803f1404b08801f0d2251ea0dcd4e10c4618840dc95dd0dd1036e03a80db29a50a2610c80ff16e10a0609e82c4812f025c479403f8af600fa09dc3012d390256101813b012909ae18f824d855e03e2123ceb90c5508b6223960f280a1a7c9c582a126e9080615180f8834b0b7c9cb84b72345068600f947a81ab0a2438940a38a3616da018c0f9055e0086010841b0c16531c051402181f2182c3238621027e531c0d28019293a00c406a83510042581c20f80992dea030415183690c861abca2983c90f160ddc2d3958b050230440fd81a0834b035401082008217181408540318062035630f83c28063107c05480210062581c248841b0402035409f802902861abc3c587a50c165274a63841f0eb60084b03804f0c6203e40608703038a06941188481043214ac2db889d11aa562c1da91cb17ad080609f80290d5e1e9424940d5a5b247ac00280d5211609ac96480372c7d07be96c873d25a905d600c8b02804300840d4809d8be601a2010d607028206a401896070c16106c20f80f92dea0304a4e813f298e191c051861f0c4202ec13d8643004243e42da873d0e825744151958b013a130421c94630aae1ac204ec551081e01cc174403182ea0274018960708360fac1ea8019027e)) (q (ReplayFast.packedGroup 6 0x4c888824b002e06ac88d8103015e448487a960d02ae40f2009d0f5224a004c0b59120802744448928605041e01949e190e70efe448c1e18611002612dc88f8419223259bc1b2401381ae439c892815b222205ac890961f002e019431587830fea516476a911b002651ec2f183c28027035c873912500ca181427980130e6a4412009c06501ae439c31587ed22221e0c0ad87f528b218143f988c91daa446c0b59121224657f481e961f0026584488a8059112620fc3678537030a446420c911f0e7a091c1d38fa30aee1a7435b9552830b14dc8918805001658520b5d12302d6019406b90e70c5644443f988c90fe222d4b1491190832447c39e82470d3a174c31b832282d7035c8739111096e447c89180650c561064106911882b7019488884d30982064c88f4157a22203f40328783112e1fc445a863100e2029c12580170356446c24f911f08324464b14912281df444408180ef2236055c0ad911d015e1404053415ba07a0fbc017912082af35ec88840fd80ca001419f40ef81fa040c2e4911a8167161c61b8fdb01de56cc213833108260e8c25e80b30eda13fc7a084cf1e5e06ec35681a90bc902ce61b80b30d5d02b638d80ac826719dc86d41318ae206c2097c39f01ad04a6057922081bf047c06f824f0252429482384b1213d047e08f817101be04bc12880c58c260314395412f825e0314a649100825f04bca649246825f5324926411f8486047a094c0c50e1d047e06f81710492047a06fc0df066a47fa08fc28b20b9046e99a84a1267d042629b946b08e615845a0408d8e7a0232072c23f2b9d02ae31b863b0169020e0558083244d035e02b8065063a05a406b40dd8cae0de206bc1410d721ab407c8027055e526c20f97290e5d031e356956f004d02762fa921e80cb015c032809d29a501960328057051e0672032c05700ca06a400c86ad0dd50196a69947500d1016e8259137048a452202bc057058e016c02b80c7097604fa02bd1fb018e00bca1b805b00da426c08987f50f7e381c92280570ebe18c41d580190ef2035c98783f1109202d444f8507027e01b40b48377060e01940ab40d780b6381c03680c70ebe006428b813f08f20ddc29580b480b7016c063d3110d5a2184013825123f5016e00c805b018e016c00c814301ae4c3cacf8479030d035e0b8909b02d245bc01a92f300b2145c0179437262a18c4989805b003219f407c800528ea491436682490c3a47ec05a825f1d420adc16e83dd17aa1cdc399800280b7016c84d931325e647ec300811307b64c44158824f0fda1fe4631924501ae03e409f868b284a1e9400a82a30605016e8fd93130c020ac4979800502ca45bc02080dd00b6491206ec2d101af47ecad7801901f24444215842505520abc13b8e1906a2152c06b824f0486426c922815b0681035e98995af05624bcc00c8dc30fda1fc43fc880918c649140ad80190682426c071811f156657ec17b400d8972003205dc0190ed1023e07c84910a2e0a9405d80dd011e58cc188826504fe09b406b81b68177145c05d80c501ca0fac82340e5818a145c25890a507d602ea06fc0c5226612c490240dd81f20c941b482a501ba0a8c2128367058e3af206ec32506a203e428b8105018a105c00282a901ba4f148a88655083a02ec35181c50dbe0944094917681bb12c4902927900820354351931481af086c02384e302d60392065c1b3232d02ee38681a1262a12c48b7403181ba0892017c13f015e00bcb9980bb05260c8418a831f00321824b92949d04ba06fc248800501f200c415786c903c609e40c383770792272406582e30b5215b41af40cba44a4aa48d3858d0a1500be057831506420a4c304867f063e032c102849101f209ec00c949d0c8e188c2c086c9005e04f405d80df03220ccc06180d70b165c940df81e3030d035eb0c80d681bf02bc18a83210526182433f949d063e032c323862301f21b24017816b0032077c0f940d784c24c8c98b92990c020ae2017d4632a261af400c867d005e13dc08d40bb863e02ec101829306420c7c0578609164252440de9463030a191c12e81a90b5e04ba065c4df040902ee2c98204815f182405794e101765c9409f80190cfa187c348822701960c7c18a84970642062c210842b05da02fc0f185f901ae1712065c61f0c4207b421595611da1032659a82d9152902ee07c831f054d02be1258131002e04ca040c31d015e0c7415180bb028a011c00c8021027a05c4b748081078d02eea64804700320a02057c0bf015e02eca64802106d20dcc1ba82a306a2026420e82810ab619f427b830f018e032c5b080df021201c40ca80c917ee074c3c680b481930b740fe8363178e2f0c5e9826701921f7a0e9c1db166a2fdc5e28be917aa2f6c0fb8267016a1a0c38d87db0dfe06d20cac19505ba0d1a0cac451178d032e06381db061e2d842ad819515522a345528aa3154e2ae455581f90e3638bc0bc879301961a0c3ed81e1103a0ca40da4195861e031c5b080df0cfa13dc084c0c702e205ac1a08479021206442c08549069104261fa81090b2d04a601082a304f60114020831d2be603748bc806d22d610748b6916f085e04a436181952289071645886a3275506ce90e938926e6042c9c0414b898214040a541a1818a1c320c9c10b22350196105853110f9017e163823b00ca) (q (ReplayFast.packedGroup 6 0xdc009800d005e000c90f921b20c2488420a845f11721f2441d829506a60092001c6ad006e00bc006801301f209ec001817d00ca06243fa87c9001600940cc80a1057e12dc092400b81f209ec01b801300060194356802f02fa06243f888b5003a1a649c1940126ba00dc00580f903aa08f201bc043006e03e400e827b017e01dc9c1807d218a0c3c044814f02ca466203ec6ad01f209ec12783e50f9a4df425980af271501de01b8043008a03e4151801d0d5a09ec34c807700fa020483d824f07ca16b494280af2515020602286ad01f209ec34c86550dee00440e484a7218e02bc85f407da18201f4943407782e203e405f830f006e010c02282a30d32035494283cb24f5010e01b839f01f20a8c00e921f2436474432a80bf00860c3c03b913702ce030a021d21f073e1ab434c906100720724094965a806f03e4151801d0d5a09ec34c805700ca010cb998037243e486c060841b2422020422f802f244102068e88093116500de040801d00865ccc35680f900ae06a418e81a700ca0a8c13d80c1083600dc8cc93830956142c9518097063205f204bc03725124d7c07c827b04421fb4049c83f2c9e0a4c084403781f209ec34c86010bd200da040c0430d5a03e402b81a905461a649be9219217e4a1403ec6550021010e032805701f20a8c00e86ad04f602bcb03841b09820094021821d243d010e07c827b0d3205f49f487ed0fe221a445a803726be4e2c9c1846326e9009635680f900ae06a418e81a700ca007413d8699232a44dc8cc85ad000d0076012807d01f200941518043003a181c04081130fda1fc49ea88b5083a181c1cf80f904f61a6401b8ecb0be20582040c043008a009407c82a3003a09ec34c90c50e2641ea03ec41f00ad009602180250d5a03e413d8699002600bc001803d02fa015c032831d044246643f888b5280210648c44043804a0c7489b401d804a1ab407c827b0d3200340d482a300ae010c90f913723a2059c20e801d242205140498508808703e400686ad0352015c1518047061e009420e804300fa0224369808080fb1ab40d48057008a01f2021c6ad0352015c34c928922a649fc0b38283003a051491b40258d5a03e413d8025001a06a4023830f0546015c03b814f0112010c017928a81131ab49c5933d015e0f2c9be40438d5a06a402b804300fb1a6406a40778d5a0034023830f0352474490f805700861ab407c827b0d321bdc25c81290185009608e80f904f61a6401282a3034e107c20e805700ee487c90891d10a120ac40498e07069d01de02b80f904f61a640a78077218a035483d407780ae181c35680f904f61a6408987f1116a00dc9c580af0425009635680f904f6004c0178025218a487c9c580031182015c3fa84190f924d7c21483f2804b4eb4356802f0016004c07c869900ee015c03284190112025c2748dc30c9a194c3fa90b50f92009403e88f2812f17f49d6801301f209ec34c9061060a484203bc6ad005e002c00980f904f61a641cf8003084a488425c87010dee193404b91d080b703740f74059808e5bf406c4037a80206e493f403385d622ca001c6ad006e000c006800b2cde00cc0a780d31c0e016a019c0372cde000c34c8013016a00cc0a791988067181c0c487f1116a00cc36d85ca806f00bc001839f001a002c0098007218e4e2c09d83e50d22381c9bf925f048a00cc24884a3006e4dda001c39f001a002c34c801300b21ab4318802f218e02c49c5813b07ca381c92f8245029a13a405a87ed0fe2173c328864f0ff222d418e82390b964b6c39d800280b31ab4348966f0c0e0e7c009803d001a1a641308225092212b425087f1116a0c7402c81af1d96084c01b937480b34b4c0b184c525a100a636d821e801b059402c80290d5a5c94348813d061606a407a8057005e002c34c8013001a44dc003919904c21b7c24884a100ee194c8c882732311003634c809b243e488400684b9024247ac37b810123a2477419e827881371a640a7938b029e098411786df0922128c9c2865326ee09cc9b040598d5a5c94014830b001609ec13a8286802f17ec04e400b8d5a002c0b8801c8017005c032839f0d5a59bc0054017aac61ab405a86310d1600a407c824d047a19ac1a8825904d2005c5f88ab3183a2f840fe88e7105a20a446a881d04b60ceca8c8c03167602cc609401786a203e405a951f06e603da005c0f92ac25094b1c87a500ae00bc3488017079e004c071943701ea1a6402c826107420d3cb2d921f106a07d40e195790e021d8c434921709e6174c005847080b310ac02b802f09220a5c35a84bb0235005e07a80570d32431483090c70dbe09840a78653094212cc82590b5217a0bfc8604013802e1ab4009802f2249004e02c903d002643d404f80a7046a004c04d90f4814f004c25c831d21cd027e00b91230d32004c1cf80f521ea442484080a880b3004c87a816521ce00140a74017802e004c1cf813f01b1005e0368013073e04fcb0240138026447400b91252222016438491210352531c1a54059a246035c8738017224a019487a862b0fea5164009911d096258dc080910500161fcc46487ed107e0e9488d91110d3a1cf488f8419098e446404f86ce802f00bc87a80d721ce4484077911101ae439c009911d01fa1244aff83ef2079004e06b9111002602bcb0680a721ce) (ReplayFast.packedGroup 6 0x2f3406b845b00ba2cc401d8189178a035c01c8bcd03fe02d429595d9113a229443d88171062080c09c8bc12b7e36d41ab843b1786041c0ad80950309017601d8189178a00e405e8bcc80770db400c82c28073035c02e836c8033006401c80d706da00ec5e6805d8f4a058c001403b803203e401c8375031203cc4b4896501ae038c068803b016900e606880e300ba00e416e80f906ea04a2071c01901f20dcc06340d1803203e41b4818680bb006401c82e105ba02d44b9896f00ba00ec09e405d803200e4170802705ba0c1c09880028073006407c8373018e030c0fc80b50f320dd40c48369030e0d4401c88292b7d00e605a818d0dfe034a00cc0f908c203cc1b9836906ea006401c82ef04622d4c0948c8500ba04f403fc3070316323202ec9bb136e00ee295817e8073006407c837506d20dcc2308351014e027404f80ef00b6038c3cc817703f21c6c0bc882d105e20a441587fd11421f8440e88bd06760ce4056843b00ba00e409e856d2a8e15348158e8d01d60454a2487090076235c03f810111be195436a93fb0456095a02ec09d02ee20bc450882903f2016c3cc805d0dfa07c433a80d101365c543188684803303e41b982d700320da416c80b106ea04a401e878d08c20d4402b86ff031a226447180ad01ee1a5409e852b0a99063638d8385103a06d415a833a818f2cc459a82dd018d062e228800283132fdc5e982dd00b1061e5ed8bc305ba02a20c2c60f01b905f65f682f501b902361de808d01c905ae01380c705ea2cd20b1c451284a4f8c5e3411d80120954008405183fa0142081c11d02062912048c091252903263568447004d006600c80c882c300642da415b803206b20abc0190c91048e00c8122829b006414440db8032036a0a2c019044504f600c8376826f00640c6413180320d1a097c019061904a600c83dc824b00641d440a580320292090c0190ef9047600c832e8237006427d410980321c2a081c0190bdd03fe00c849281fb006407f402d803200b207bc0190e3d03d600c823281e7006409b40ef80322b42071c019121d037600c8aae81af006455140d380322a92063c0191519030e00c8aa88173006455e40b380322ba2058c01915cd02a600c8aa6814f006454840a180322b3a04fc01915c1027600c8ad28137006456d409780322aaa049c019160d022600c8aec810f0064556408180322bba03ec01915ed01de00c8ab280d30064572406780322c3202ec01915b1016e00c8ade80b3006455c405780322b8a029c0191529014600c8a9a809b0064596404580322bc2021c01915e900f600c8af88053006457d402580322ac200ec01915e5002682d908b008600748428045212a00bc84b800921220a5405c88368013010c00e9085005e425c0148087029e002413084ad0942058c012908e8053010c00e9085211642540179097083a42240028045029e002423384ad02d2423a012c0672119007684a8043005e425c0269039053e422c300803d003a00244608c4300520fa200ec04d0086422c9e1908f062640e483f801d08324fdc84880250fe50136021804d005e425a026c6d30041010e0088251018d00a60149038807314b43704037807247bc015803720b500e601c90ef083647a420f91f123ea05648fb80430022182cb0384c123da191c2f9861100a646ea021d1eb0056177201cc099049900de1f591ea80530abc02e4025919203ca008c24d002200ac00c805880234bbc012909323e61ee407c8011055e194c20d92cc804b4aec849401da12a40e42ac908880172d7c2268b5c800700a401b801d0016019400180f904f61a648959221243e47ac012873f0e5100a601b8029003a002c032839f01f209ec1308171034100de0b280298016000c35690f9028601a4a3a800d87fe0052005c00b0d5a00bc02b80f904f600dc3e684910d5a00340d081710052053c393801f027500a607c8057001a09ec01b87cd016a1a648cc8029000d00de90f86ad005e015c00680f904f61a6401b922100721cfc89587288073000c8f5403780ae0034012c66f226d003600180f9055e00dc09786ad004a02bca1b80f902ce015c006800304f600e445d88b70fee23241fe921b23d6488426b873f0f5e0d3c00f92168073000c07c827b0d320e442e5805b083a014201bc0f90d5a00940b380af025e015c006827b2706487c9c584d70f9a3b2c250801f26e900960978057009a00949be821307960c3c99e4025825e015c012841d009a03e413d8699006e0e4445d87f707fa596c18780c2806f4d6c1f283cb216a0c3c9974025825e015c026800d26f20f941e590c1061e4ce2006c00d00ae002e00586ad002700bc010400d8ab6000c35680f904f61a640068013005e016c0ec87cd22561ca490f4013801a156c00186ad01f209ec34c802f02ca016c00987cd243e418401c87288027156c00186ad005e1d6c09c800d092204c2006c55b000603e413d8699001a0114009801d00b6059412790c5218e12cc394401d805e1ab2009c013001a011400186ad01f209ec34c800923321d0c39484a703b202bc8c94013801a03e413d822e801b156c00180f904f61a6490f85d5002644ac006913680271a6490f80f904f6000c8f585e7117220ec356816520c200bc01c82952441003625a8728801703e415780038d5a03e413d8699003a)))) (q (q (ReplayFast.packedGroup 6 0x212c45e802b00fe0b845f78bdb178a15f4011405b8186009c22e80bf00164dea027c0270032030c22e80bf001614c49bd40338a62082c0a985131fba186c382857d0b160cda010c0c3004e117405f800b270d006601380bf018611740059387000a2ebc00c868f166900665f88027015a14ac06182e1178a00145d781ff0e621174051889b117a1f7444c897300325ae45ed40198ada199400c8547004207ea015c6fd0a3a0742011c2690685008637d86f921b5006640e879b04ce1c6c19c8b8f03e20d6ca27850528d21aec09940178dfe18e433c4015a0a6428425c90de801b18f403d4007818a1a7c082400389aa06ac28081170a6a10d410a4001873e000c032841b083e001400680150922136426d84c10196005c02d80070002486c9c193d326b900061cf8065083600648c491372332464439e85ad0a72000200cc39f00ca106c00c921f2422485c019845e8033010408585ad26e9001e9b09221271605240034015801a0e7c001806501f2009c0ac962b01a20dd407840038006106c05393d90025000e0ac85332bba106c18b80190bae008406b8169001a000c20f80cd07a60fb400a814b06fa0be200ac00d0006107c055802b011e025400a934e80430c5c2eb841f083603a2006c0af0041000e0ac8021009e106c006800301b602ea006c15901f203041518005083657740468167011e008c0068111002a006439e800704de19b445988bb27aa20fc3fb93e9242a5b6c8ec82b12c9e159c052401980324f6405e400d82b202340b3841f051a02140068091227d02160ac808d051a106c0b3841f2bba03e406082a3000a03ac1e980ed01de0214048929081df02449b540eda30a46c41e281a5001d02160428659118231cc13e87ed056220fc05e80a5080e10142b3842d269e5c9c93640eba74a46d4048c4b7001d008e00296ad280a1a94351960f089e4dbc94a80231181005620d841f002a0032046c41f083603e415181592bba05a400980c905620244046802681230014b5694050d4a1a8c048960e819b033410340e98a62140c3b896fe819b00443a08743275102ae0b780cd0e7a03b203dc0ab004d000e001807a804f000c01340e38006048a051c0030145036e00180da81bf000c0a240d7800604da068c0030249029600180a48193000c09040c78006040a05fc0030b8102f6001811a8177000c0c140b7800602ea059c003016d02b600181c6814f000c0ba40a18006520204fc003016502760018cda80fb000c03e409b80060702049c00316e501a60018cf880cf000c677404d8006013202fc00319d1012e0018cfa8033000c00c401b8036011e001804716e60bbc0e0404785e60bc4029401b800605aa00ac0030c021a8c0028421002a006c0d49369280222cc45d883f0fee08849f493cf235e10b40b380928037108430086a3000a006c1ea8475216d006e00180150036435c2b490ac803718043518113049e03a43f88809116a0bec20d86a301f2001400180c1280259b42e581c125020d8415192ca802b000c3518251004d003600681a9245e48b434f8003011e009a006d065001648b41f6921a801704fc001c01501420a4c006824d0026566404d8351001603fc001400b8026006c345806f0a2e5664096809b0812002c001401b802a0edc172804b0035005607c812d0006026c00a800d08561094023805f08160cc42a280ff055e055c097863d06a20c74005852b054a0bbc033405f801a109402f836905523af41638e1880bf0034157404786ea084200ac5bd001b003402382d1076e006a006c6ad21f200540a1800d002500563568015013604b41a88517000618c4149800b00be0272005c01f025e05840ab969700d2209c0054015813e028400a8146814317cc35640158026005404f97270402533204fc015013b004ca2680f8802b1ab423c80150025026eab18012812b1d0c3a0828c8037006c009407b80f613740ba4093ae5205d2047c1a90339022eb99813f273101a678e806880ff0d6c056405d8c061eba02dc631045901461b081a2807314bc0f2401f81fa0864028814c8033006402684511a39006622e844f0125004e08c813f007203e400c82a7055e004c189805b00fe007c16b82930c62017409e8129029a043c0a0817a80ff1e9432182d302d2075a00fc29300fd004e07c8019055e0a9c017832500260d14045401381f200bc00c82a7064a0bf414982590c62004c0bd801f0d2a01fe02d80c703120174318813d0a56209c084806bad062f5200fc05d00720b5c16c812900ae1e34114832d1032205440388d1057a472c044852b060e04f2009c019005e03e415382af2e4a3b44192830928ea0a4c009801f0ee21a24001806b023e0b5406f845303d501ae02e801301f2062407f86db18aa140c76b85bb027602fc0af806a80bb00e405a823105ae00f200fc013005e023c24894750526016c00186af0f4a04f422d8109023e0b5406f801f03d5016e07c8019175100ee0649380802703e400c82af0026046201cc03b06da00e400c80f900b6026c149809f055e1ab4017802128ea02743d2953f014e000c76b8361088a0f84004405b80760db400c805b0586027a02dc03b00b614ac3cb80390c7a006407c80a12396236c15788a10a9a0304053403b807200ec2d582ef07bd00ee01c82ef027a01fc1b640398072) (q (ReplayFast.packedGroup 5 0x57ac3fa945902e2526c00180b500da004c00c807b002a14ac29185292b5e5ae4080807702fa003c04380392c664a82010c02304b2008400180f905de0bc413882af06d25ad400e4023847a0086168804e803f0dd4b7a80550649007604d809f009a1b2c03e401985de0bd40134017abba016441688d503f20034346825b01ba0144043803f004900562949636800702b40018019018e005400c80730016110422d852b0756141c44e884707ee0e7c06c4015807a04b403e8003008614ac00c801f070e227446a801700ad000e00c80052bba008c00180710302082c0e7863b00e600a40408053017215bc005803d0a521b6c00a8045092a236c469887f109622f4015807f003a02c40c7863503d1005636d820b0a62054cb6893a08007000c011803d05e60062001c003002a012c1cf800b003214c406c957900e900560e78003009600540108033017e002c0118019000a012429482f30101012691391a922524e7c0a793a1063e00440cb813480430edc05f800b000a073c66e92272352053c9d0965904c64e3a00ac00300160064024816c800700540b48002802b002c05f805b21a20e7c32d4003817e002c829805f00420e7c29980b3002a12d425190d72196000c781405f817e002c02f90d721a2082c43e858b19b9017e00580bf21a2414c07c80190416544c0b9805f02a206640cd903f00120a8c10b405f8302082c43e852316d9016e005804b2ade008a025c019011e02fc005820b0042006499081650096337493080748067018c019404b82ca082c0259261009f002c03a404b801601d40b283b700c20b44120826b091d00860b885170046577400c863b0096013c2be858b0b1e0194227845d00520224040801d0a621e3c38c800b007a01140108da90db61bf433a8208809f002c86b404b8032008caee800b01ea18ec86e87430e7a047418f90de8047008c0338ef1013a15f403e801900e6577402581810126002c05f804f0a6214cc02f80b3075a15bc9a68dcd21ad013e01180670afa02fc00580690302024c778809d00fa006403995dd0096013c059803f00be148c1d690d11b9a4d1a027c56f0a52022a011c023039e02ca011d5dd0096158c248853700fa00640398069017e1e3436d85290046017c0508cc50dfa072a011c00b0a624e6486893a1076e0574095946680431e3c022801d007a014c37e851d004218e436d86f28043119428e8877110213e429f83ab07f2110a00cc0ad017e030c00c8bf72bba01ac5f84019803202b40108529039e2faa010c019009e016c5f680270042199c5d780ad017e1e540618181166a14cc5f586db0ade331446d88d310fe) (ReplayFast.packedGroup 4 0x27a00bc351000a003c1b9836906ea000c02380c900320bc40fc88e7013e0074417817904b21f841548099033e010406a800b01c90016003802700420abc15380c104b2000c3ce80050642037c00d8017003e038a002c021055e0a9c12c80c1000e003c192802f000a008c00980df021a005c9dc853d00dd008e01082af000e0c9436980b50006030428b80df0036006407181f901a60d5437f82ba800b009c002841f0002526cb0787b92bd61fd4a2c80e700f200ea010c02101820a8c1ba8369016a009c001879d0026032400d80e3003253340bb80d3012e0734414402185520964b5a963906d2005e00180c900361b2c0714007862a001c00b80f906220a9c12c80132d72000c00c8001062658cc096841f01e213ac07d802d0039005e188824c800f002c00980072c665ae407c4007801e001c1ae8311023a039418a83bd0e7e0c4c00280e100621fcc464805d049e0944865400780160c44013801706260c5406f80072c6613b4016401781f2005c9dc80d8802f000c18a800f025a00140b480cf0fda1fe428b801305625ae4b19801701660064299865f0211005e8a58739046e4272006c00d0159003e0b2800f01f1005600180b5004e004c00d801900f65ae40fc80d301521bfc1aa968b2b7e005c03b400f80420014013800b2c1e))) (q (ReplayFast.packedGroup 3 0x149dc95130049003e003800b004e0026157800b02e2018c096802d02a9001e005831106e60dd40018015002602b400680c9003600240118007001e007c36d873d02ee00d4080882f10521f8440e8cd1024e38bc19d93c70f9d00561b9800b02e201b400681550042005c04783d100290096015927d004900b601680f101be02da002c0050105004e1588012805b001401b402bab32004a014d6b90025009e00282c0804b0b2c0094023800a4782010c0052415007e0029230802f0014913400f800a419a004c0052279001e919800581f2001c0078005002e0abc0608013049e0acc004801d8006006c00c82f106aa) (q (ReplayFast.packedGroup 1 0x4005831f00520044001812d0032007400d835501510006005800102d2059418e8625055e04e401640018016001c1578325001200a4b19800f0002) (ReplayFast.packedGroup 0 0xf9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34598 : (runProg 6 (evenMask 217) (s34598,get4 s34598 0) p34598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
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
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u84 := (R u92 (R u90 (R u76 Z1434 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,Z6674,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),Z4500,(R Z7254 u82 82),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z5292 u84 84),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2548 49),(R Z6102 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R Z6811 u104 104),(R u1 Z201 1)⟩,⟨(R u24 Z1079 24),Z4720,Z7464,(R u24 Z1079 24)⟩,⟨Z2121,(R (R Z5432 u91 91) u96 96),Z2121,Z2121⟩,⟨(R u63 Z2824 63),(R Z6214 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3955,Z6941,(R u1 Z414 1)⟩,⟨(R Z1256 u26 26),Z4879,(R Z7741 u104 104),(R Z1256 u26 26)⟩,⟨Z2217,Z5819,Z2217,Z2217⟩,⟨(R u63 Z3036 63),Z6346,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4242 u84 84),Z7140,(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5170 u124 124),(R Z7827 u104 104),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u102 Z2379 102),Z5966,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3259 127),Z6571,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z6698,(R u65 Z26 65)⟩,⟨Z887,Z4622,(R (R Z7277 u82 82) u104 104),Z887⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5311 u84 84),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u113 Z2622 113),Z6135,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3762,Z6845,(R Z271 u38 38)⟩,⟨Z1096,(R Z4768 u84 84),(R Z7615 u104 104),Z1096⟩,⟨Z2144,Z5491,Z2144,Z2144⟩,⟨(R u24 Z2874 24),Z6242,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4020,(R Z7019 u104 104),(R (R Z480 u12 12) u26 26)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4896 u124 124),Z7760,(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2248,Z5838,Z2248,Z2248⟩,⟨(R u127 Z3152 127),Z6440,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z693,Z4294,Z7160,Z693⟩,⟨(R Z1737 u38 38),Z5189,Z7847,(R Z1737 u38 38)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6011,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z6596 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R Z6729 u118 118),(R u1 Z43 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z4654,Z7349,(R (R Z967 u84 84) u91 91)⟩,⟨Z2022,(R Z5352 u96 96),Z2022,Z2022⟩,⟨(R (R Z2694 u100 100) u124 124),Z6159,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R Z6865 u104 104),(R u102 Z293 102)⟩,⟨Z1168,Z4792,(R Z7698 u104 104),Z1168⟩,⟨Z2164,(R Z5659 u96 96),Z2164,Z2164⟩,⟨(R u49 Z2932 49),Z6276,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4138 u91 91),(R Z7052 u82 82),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1481,(R Z5072 u84 84),Z7782,Z1481⟩,⟨Z2318,(R Z5855 u124 124),Z2318,Z2318⟩,⟨Z3196,Z6524,Z3196,Z3196⟩⟩,⟨⟨Z723,Z4343,(R (R Z7181 u82 82) u104 104),Z723⟩,⟨(R Z1813 u100 100),(R (R Z5209 u84 84) u91 91),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2502 u104 104),(R Z6036 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3372,(R Z6624 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,(R (R Z6757 u82 82) u104 104),(R u65 Z117 65)⟩,⟨Z1044,(R Z4688 u124 124),Z7387,Z1044⟩,⟨(R Z2054 u38 38),Z5399,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6191 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3868,(R Z6883 u118 118),Z353⟩,⟨(R u24 Z1192 24),Z4812,Z7723,(R u24 Z1192 24)⟩,⟨Z2180,(R Z5735 u96 96),Z2180,Z2180⟩,⟨(R Z2988 u26 26),Z6316,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u76 Z602 76),Z4188,(R Z7121 u104 104),(R u76 Z602 76)⟩,⟨Z1516,(R Z5127 u96 96),(R Z7802 u104 104),Z1516⟩,⟨Z2352,(R Z5872 u124 124),Z2352,Z2352⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4448 u91 91),(R Z7224 u82 82),(R u79 Z747 79)⟩,⟨(R u36 Z1831 36),(R Z5254 u84 84),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2530 113),(R Z6076 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R (R Z6648 u104 104) u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z6680,(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4510,(R Z7260 u82 82),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1897,(R Z5297 u84 84),Z1897,Z1897⟩,⟨(R u113 Z2569 113),Z6107,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3741,Z6831,(R u65 Z225 65)⟩,⟨Z1083,Z4728,(R (R Z7472 u104 104) u118 118),Z1083⟩,⟨Z2131,(R Z5452 u124 124),Z2131,Z2131⟩,⟨(R u127 Z2840 127),(R Z6219 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3982 u84 84),(R Z6985 u104 104),(R u65 Z434 65)⟩,⟨(R u90 Z1267 90),Z4883,(R Z7746 u118 118),(R u90 Z1267 90)⟩,⟨Z2229,Z5824,Z2229,Z2229⟩,⟨Z3085,Z6412,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4248 u84 84) u124 124),(R Z7145 u104 104),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5175,(R Z7831 u104 104),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2384,Z5990,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z6576 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z6703 u118 118),(R u65 Z30 65)⟩,⟨Z922,Z4630,(R (R Z7285 u82 82) u118 118),Z922⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5316 u96 96),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u113 Z2633 113),Z6140,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z276,Z3769,Z6850,Z276⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z4773 u84 84) u96 96),Z7623,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2148,Z5499,Z2148,Z2148⟩,⟨(R (R Z2906 u104 104) u118 118),Z6255,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z484 u26 26),Z4028,Z7028,(R Z484 u26 26)⟩,⟨Z1357,Z4900,(R Z7766 u118 118),Z1357⟩,⟨(R u36 Z2256 36),Z5843,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3163 127),Z6447,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4302,Z7164,Z702⟩,⟨(R Z1762 u100 100),(R Z5193 u84 84),(R Z7852 u118 118),(R Z1762 u100 100)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6017,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z6603 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,Z6739,(R u65 Z63 65)⟩,⟨(R u24 Z976 24),Z4661,Z7357,(R u24 Z976 24)⟩,⟨(R Z2028 u104 104),Z5362,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),(R Z6164 u118 118),(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,Z6870,(R u15 Z309 15)⟩,⟨(R Z1179 u88 88),Z4796,(R Z7705 u104 104),(R Z1179 u88 88)⟩,⟨Z2168,Z5683,Z2168,Z2168⟩,⟨(R u113 Z2947 113),Z6284,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4148 u96 96),(R Z7061 u104 104),(R u15 Z525 15)⟩,⟨Z1495,Z5083,(R Z7789 u118 118),Z1495⟩,⟨Z2328,Z5859,Z2328,Z2328⟩,⟨Z3200,Z6530,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),Z4354,(R (R Z7186 u82 82) u118 118),(R u15 Z730 15)⟩,⟨(R u36 Z1819 36),(R Z5215 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2509 49),Z6044,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R Z6631 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R (R Z6762 u82 82) u118 118),(R u65 Z128 65)⟩,⟨Z1051,Z4696,Z7391,Z1051⟩,⟨Z2095,Z5403,Z2095,Z2095⟩,⟨(R Z2774 u38 38),(R Z6198 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u24 Z372 24),Z3876,Z6896,(R u24 Z372 24)⟩,⟨(R u24 Z1196 24),Z4846,Z7727,(R u24 Z1196 24)⟩,⟨Z2184,(R Z5740 u96 96),Z2184,Z2184⟩,⟨(R u90 Z2998 90),(R Z6324 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4195 u84 84),Z7127,(R u92 (R u76 Z607 76) 92)⟩,⟨(R u90 Z1531 90),(R Z5136 u124 124),Z7812,(R u90 Z1531 90)⟩,⟨Z2360,Z5915,Z2360,Z2360⟩,⟨(R u63 Z3242 63),Z6554,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4466 u91 91),(R Z7240 u82 82),(R u79 Z751 79)⟩,⟨(R u36 Z1835 36),(R (R Z5260 u84 84) u96 96),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2534 113),Z6083,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6654,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,Z6686,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4532 u96 96),(R (R Z7265 u82 82) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R (R Z5301 u84 84) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2594,Z6118,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z233 65),Z3746,Z6835,(R u65 Z233 65)⟩,⟨(R u24 Z1088 24),Z4753,(R Z7484 u118 118),(R u24 Z1088 24)⟩,⟨Z2136,(R Z5458 u96 96),Z2136,Z2136⟩,⟨(R u127 Z2849 127),(R Z6224 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3992,(R Z6994 u104 104),(R u65 Z446 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4887 u124 124),(R Z7751 u104 104),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2238,Z5828,Z2238,Z2238⟩,⟨(R Z3095 u28 28),(R Z6424 u104 104),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z669,(R Z4262 u91 91),(R Z7152 u104 104),Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5181 u124 124),Z7836,(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 Z2391 102),Z5996,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3267 63),Z6584,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3619,(R Z6710 u118 118),Z35⟩,⟨Z935,Z4638,(R (R Z7290 u82 82) u118 118),Z935⟩,⟨Z1980,Z5322,Z1980,Z1980⟩,⟨Z2647,Z6147,Z2647,Z2647⟩⟩,⟨⟨Z284,Z3794,(R Z6854 u118 118),Z284⟩,⟨Z1129,(R Z4779 u84 84),Z7631,Z1129⟩,⟨Z2152,Z5507,Z2152,Z2152⟩,⟨(R (R Z2910 u88 88) u104 104),Z6264,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z489 76),Z4036,(R Z7042 u82 82),(R u76 Z489 76)⟩,⟨(R Z1366 u28 28),(R Z5058 u84 84),Z7770,(R Z1366 u28 28)⟩,⟨(R u76 Z2275 76),Z5847,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3177,Z6502,Z3177,Z3177⟩⟩,⟨⟨Z711,Z4310,(R Z7168 u118 118),Z711⟩,⟨(R u36 Z1773 36),(R Z5200 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2476,(R Z6023 u118 118),Z2476,Z2476⟩,⟨Z3322,Z6610,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3665,Z6744,(R u65 Z70 65)⟩,⟨(R u24 Z983 24),(R Z4668 u124 124),Z7365,(R u24 Z983 24)⟩,⟨(R u36 Z2037 36),(R Z5368 u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u49 Z2705 49),(R Z6170 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3858,Z6875,(R u79 Z334 79)⟩,⟨(R u24 Z1184 24),Z4801,(R Z7712 u104 104),(R u24 Z1184 24)⟩,⟨Z2172,Z5701,Z2172,Z2172⟩,⟨Z2961,Z6290,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4166,Z7072,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,Z5090,Z7793,Z1500⟩,⟨Z2342,(R Z5864 u124 124),Z2342,Z2342⟩,⟨Z3222,Z6538,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z735 15),Z4368,(R (R Z7195 u82 82) u104 104),(R u15 Z735 15)⟩,⟨(R u36 Z1823 36),(R (R Z5220 u84 84) u124 124),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2515 49),Z6063,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3415,(R Z6636 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R Z6772 u104 104),Z141⟩,⟨Z1070,(R Z4704 u124 124),(R Z7437 u104 104),Z1070⟩,⟨Z2107,Z5408,Z2107,Z2107⟩,⟨(R Z2778 u38 38),(R Z6203 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3881,(R Z6907 u82 82),(R Z400 u88 88)⟩,⟨(R u24 Z1200 24),(R Z4853 u96 96),(R Z7732 u118 118),(R u24 Z1200 24)⟩,⟨Z2188,(R Z5746 u96 96),Z2188,Z2188⟩,⟨(R u90 Z3010 90),Z6334,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R (R Z4210 u84 84) u96 96),Z7131,(R u92 (R u76 Z611 76) 92)⟩,⟨Z1535,(R Z5144 u96 96),(R Z7819 u104 104),Z1535⟩,⟨(R Z2369 u38 38),Z5939,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3250 127),Z6560,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4482,(R Z7244 u82 82),(R u79 Z755 79)⟩,⟨(R u36 Z1839 36),(R (R Z5264 u84 84) u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2540 113),Z6091,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,Z6660,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,Z6691,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4544 u96 96),(R (R Z7273 u82 82) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1955 102),(R Z5307 u84 84),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2598 49),Z6130,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3758,Z6839,Z247⟩,⟨(R u24 Z1092 24),Z4763,Z7592,(R u24 Z1092 24)⟩,⟨Z2140,(R (R Z5462 u96 96) u124 124),Z2140,Z2140⟩,⟨Z2859,(R Z6230 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),Z4004,(R Z7009 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1321 90),Z4891,Z7755,(R u90 Z1321 90)⟩,⟨Z2243,(R Z5833 u124 124),Z2243,Z2243⟩,⟨(R u63 Z3127 63),Z6431,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z689,(R Z4272 u96 96),(R (R Z7156 u104 104) u118 118),Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5185 u124 124),Z7843,(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R Z6004 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3271 63),Z6591,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z6720,(R u1 Z39 1)⟩,⟨Z941,Z4646,Z7322,Z941⟩,⟨Z2001,Z5326,Z2001,Z2001⟩,⟨Z2665,Z6152,Z2665,Z2665⟩⟩,⟨⟨(R u102 Z288 102),Z3816,(R Z6861 u118 118),(R u102 Z288 102)⟩,⟨Z1141,(R Z4783 u84 84),(R Z7690 u104 104),Z1141⟩,⟨Z2156,(R Z5643 u91 91),Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z6270,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4046,(R Z7047 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1470,(R Z5068 u84 84),(R Z7778 u104 104),Z1470⟩,⟨Z2300,Z5851,Z2300,Z2300⟩,⟨Z3189,Z6515,Z3189,Z3189⟩⟩,⟨⟨Z718,(R Z4326 u96 96),(R Z7172 u118 118),Z718⟩,⟨Z1808,(R Z5204 u84 84),Z1808,Z1808⟩,⟨Z2492,Z6028,Z2492,Z2492⟩,⟨Z3326,Z6616,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,(R Z6749 u82 82),(R u1 Z92 1)⟩,⟨Z1023,Z4680,(R Z7379 u104 104),Z1023⟩,⟨(R u36 Z2047 36),(R Z5372 u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u49 Z2719 49),(R Z6176 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3862,(R Z6879 u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1188 24),Z4807,(R (R Z7716 u104 104) u118 118),(R u24 Z1188 24)⟩,⟨Z2176,(R Z5728 u96 96),Z2176,Z2176⟩,⟨Z2976,Z6310,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z593 76),Z4176,Z7106,(R u76 Z593 76)⟩,⟨Z1508,(R Z5100 u124 124),(R Z7797 u104 104),Z1508⟩,⟨Z2347,(R Z5868 u124 124),Z2347,Z2347⟩,⟨(R Z3227 u118 118),(R Z6543 u104 104),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4438 u91 91),(R Z7201 u82 82),(R u79 Z743 79)⟩,⟨(R u36 Z1827 36),(R (R Z5244 u84 84) u91 91),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2526 113),Z6070,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3427,(R Z6643 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3718,(R Z6777 u118 118),(R u76 Z178 76)⟩,⟨Z1075,Z4712,Z7452,Z1075⟩,⟨Z2112,(R Z5413 u124 124),Z2112,Z2112⟩,⟨(R u63 Z2814 63),(R (R Z6208 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3886,(R Z6914 u82 82),(R (R Z404 u88 88) u104 104)⟩,⟨(R u24 Z1205 24),(R (R Z4857 u96 96) u124 124),Z7737,(R u24 Z1205 24)⟩,⟨Z2210,(R (R Z5750 u96 96) u124 124),Z2210,Z2210⟩,⟨(R u63 Z3019 63),Z6339,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4232 u84 84),(R Z7135 u118 118),(R u15 Z621 15)⟩,⟨Z1546,Z5166,(R Z7823 u104 104),Z1546⟩,⟨(R Z2374 u38 38),Z5960,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3254 127),Z6566,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4490,(R Z7248 u82 82),(R u15 Z761 15)⟩,⟨Z1871,(R Z5287 u84 84),Z1871,Z1871⟩,⟨(R u49 Z2544 49),(R Z6096 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R Z6668 u118 118),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,Z6675,(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4502,(R (R Z7255 u82 82) u118 118),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1893 u38 38),(R Z5294 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2549 49),(R Z6103 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,Z6817,(R u1 Z211 1)⟩,⟨(R u24 Z1080 24),(R Z4721 u124 124),Z7467,(R u24 Z1080 24)⟩,⟨Z2122,(R Z5436 u91 91),Z2122,Z2122⟩,⟨(R u63 Z2826 63),(R Z6215 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3966 u124 124),(R Z6944 u118 118),(R u1 Z415 1)⟩,⟨(R Z1257 u26 26),Z4880,Z7742,(R Z1257 u26 26)⟩,⟨Z2219,Z5820,Z2219,Z2219⟩,⟨(R u63 Z3037 63),Z6348,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4243 u84 84),Z7141,(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5171,(R (R Z7828 u104 104) u118 118),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2381,Z5967,Z2381,Z2381⟩,⟨(R u127 Z3260 127),Z6572,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3601,Z6699,(R u65 Z27 65)⟩,⟨(R Z888 u26 26),Z4624,(R Z7278 u82 82),(R Z888 u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5312 u84 84) u124 124),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2623 113),Z6136,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3763,(R Z6846 u118 118),(R Z272 u38 38)⟩,⟨Z1110,(R Z4769 u84 84),(R (R Z7616 u104 104) u118 118),Z1110⟩,⟨Z2145,Z5493,Z2145,Z2145⟩,⟨(R u24 Z2875 24),Z6244,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z481 u12 12),Z4022,(R (R Z7020 u104 104) u118 118),(R Z481 u12 12)⟩,⟨(R u90 Z1333 90),Z4897,(R Z7761 u118 118),(R u90 Z1333 90)⟩,⟨(R u36 Z2250 36),Z5839,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3153 127),(R Z6442 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4296,(R Z7161 u118 118),Z694⟩,⟨(R u102 Z1755 102),(R Z5190 u124 124),(R Z7848 u118 118),(R u102 Z1755 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6012,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),Z6599,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3645,(R Z6731 u82 82),(R u1 Z44 1)⟩,⟨(R u24 Z971 24),Z4656,(R Z7351 u118 118),(R u24 Z971 24)⟩,⟨(R Z2024 u104 104),Z5356,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6160,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z294,Z3831,(R Z6866 u104 104),Z294⟩,⟨Z1174,Z4793,Z7700,Z1174⟩,⟨Z2165,(R Z5660 u96 96),Z2165,Z2165⟩,⟨(R u113 Z2940 113),Z6278,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4140 u91 91),Z7057,(R u90 Z502 90)⟩,⟨Z1482,Z5073,Z7786,Z1482⟩,⟨Z2319,Z5856,Z2319,Z2319⟩,⟨Z3197,(R Z6526 u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4344,(R Z7183 u82 82),(R u15 Z727 15)⟩,⟨(R Z1814 u100 100),(R Z5210 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2503,Z6038,Z2503,Z2503⟩,⟨Z3373,Z6626,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3692,(R Z6759 u82 82),(R u65 Z118 65)⟩,⟨Z1045,Z4690,Z7388,Z1045⟩,⟨Z2083,Z5400,Z2083,Z2083⟩,⟨Z2755,(R Z6194 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R u24 Z365 24),Z3873,Z6890,(R u24 Z365 24)⟩,⟨(R u24 Z1193 24),(R (R Z4827 u91 91) u96 96),Z7724,(R u24 Z1193 24)⟩,⟨Z2181,(R (R Z5736 u96 96) u124 124),Z2181,Z2181⟩,⟨(R Z2989 u26 26),Z6318,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4190 u84 84),Z7123,(R u76 Z604 76)⟩,⟨Z1520,Z5131,Z7804,Z1520⟩,⟨Z2354,Z5879,Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z6550,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4456 u91 91),(R Z7226 u82 82),(R u79 Z748 79)⟩,⟨(R u36 Z1832 36),(R Z5255 u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2531 113),Z6079,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R Z6649 u104 104),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z6682 u118 118),(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4512,(R Z7262 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1899 102),(R Z5298 u84 84),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2570 113),Z6108,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3742,(R Z6832 u104 104),(R u65 Z226 65)⟩,⟨Z1085,(R Z4732 u124 124),(R Z7473 u104 104),Z1085⟩,⟨Z2133,Z5453,Z2133,Z2133⟩,⟨(R u127 Z2841 127),(R Z6220 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3984 u84 84),Z6987,(R u65 Z437 65)⟩,⟨(R u90 Z1268 90),Z4884,Z7747,(R u90 Z1268 90)⟩,⟨Z2230,Z5825,Z2230,Z2230⟩,⟨Z3092,Z6416,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),(R Z4252 u84 84),Z7146,(R u79 Z658 79)⟩,⟨(R Z1629 u28 28),Z5177,(R (R Z7832 u104 104) u118 118),(R Z1629 u28 28)⟩,⟨(R u102 Z2385 102),Z5991,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3264,Z6579,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z6704 u118 118),(R u65 Z31 65)⟩,⟨Z925,Z4632,(R Z7286 u82 82),Z925⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5319,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u113 Z2634 113),(R Z6143 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3771,Z6851,(R u102 Z277 102)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4776 u84 84),Z7624,(R (R Z1126 u88 88) u118 118)⟩,⟨Z2149,Z5503,Z2149,Z2149⟩,⟨(R (R Z2907 u88 88) u118 118),Z6256,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4030,(R Z7029 u118 118),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1362 u28 28),(R Z4901 u124 124),Z7767,(R Z1362 u28 28)⟩,⟨(R u36 Z2259 36),Z5844,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3164 127),Z6494,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4304,(R Z7165 u118 118),Z705⟩,⟨Z1765,(R (R Z5195 u84 84) u91 91),Z1765,Z1765⟩,⟨Z2454,Z6018,Z2454,Z2454⟩,⟨Z3318,(R Z6604 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,(R Z6741 u104 104),(R u65 Z65 65)⟩,⟨(R u24 Z977 24),Z4662,Z7359,(R u24 Z977 24)⟩,⟨Z2029,(R Z5365 u96 96),Z2029,Z2029⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6166,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z320 15),Z3848,Z6871,(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),(R Z4797 u124 124),Z7708,(R Z1180 u88 88)⟩,⟨Z2169,Z5693,Z2169,Z2169⟩,⟨(R u113 Z2952 113),(R Z6286 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4160,Z7062,(R u15 Z531 15)⟩,⟨Z1496,Z5084,Z7790,Z1496⟩,⟨Z2330,(R Z5860 u124 124),Z2330,Z2330⟩,⟨Z3201,Z6531,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),Z4356,(R Z7187 u82 82),(R u15 Z731 15)⟩,⟨(R u36 Z1820 36),(R Z5216 u84 84),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2510 49),Z6050,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R Z6632 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R Z6763 u82 82),(R u65 Z129 65)⟩,⟨Z1052,Z4698,Z7392,Z1052⟩,⟨Z2096,Z5404,Z2096,Z2096⟩,⟨Z2775,(R Z6199 u82 82),Z2775,Z2775⟩⟩,⟨⟨Z375,Z3878,Z6900,Z375⟩,⟨(R u24 Z1197 24),Z4848,(R Z7728 u118 118),(R u24 Z1197 24)⟩,⟨Z2185,(R (R Z5741 u96 96) u124 124),Z2185,Z2185⟩,⟨(R u90 Z3001 90),Z6326,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z4196 u84 84),Z7128,(R u92 (R u76 Z608 76) 92)⟩,⟨(R u90 Z1532 90),Z5137,(R Z7813 u118 118),(R u90 Z1532 90)⟩,⟨Z2361,Z5931,Z2361,Z2361⟩,⟨(R u63 Z3247 63),Z6555,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4468 u91 91),(R (R Z7241 u82 82) u104 104),(R u79 Z752 79)⟩,⟨(R u36 Z1836 36),(R (R Z5261 u84 84) u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u113 Z2535 113),Z6084,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z6655,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z6687,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4536 u96 96),(R (R Z7270 u82 82) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5303 u84 84),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2595 49),Z6120,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3747,Z6836,(R u65 Z237 65)⟩,⟨(R u24 Z1089 24),Z4756,Z7485,(R u24 Z1089 24)⟩,⟨Z2137,(R Z5459 u96 96),Z2137,Z2137⟩,⟨(R u127 Z2850 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3998 u91 91),(R Z6999 u118 118),(R u65 Z447 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4888,(R (R Z7752 u104 104) u118 118),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2240,(R Z5830 u124 124),Z2240,Z2240⟩,⟨(R Z3096 u28 28),Z6426,(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨Z671,(R Z4269 u96 96),(R Z7153 u104 104),Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5182,Z7839,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 Z2392 102),Z5999,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3268 63),Z6587,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z6711 u118 118),(R u1 Z36 1)⟩,⟨Z937,Z4640,(R Z7291 u82 82),Z937⟩,⟨Z1989,Z5323,Z1989,Z1989⟩,⟨(R u36 Z2655 36),Z6148,(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z285,Z3810,Z6855,Z285⟩,⟨(R u24 Z1130 24),(R Z4780 u84 84),(R Z7632 u118 118),(R u24 Z1130 24)⟩,⟨Z2153,(R (R Z5587 u91 91) u96 96),Z2153,Z2153⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6266 u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u90 Z491 90),Z4038,(R Z7043 u82 82),(R u90 Z491 90)⟩,⟨Z1447,(R Z5061 u84 84),Z7775,Z1447⟩,⟨(R u76 Z2281 76),(R Z5848 u124 124),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3182,(R Z6507 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z714,Z4312,Z7169,Z714⟩,⟨(R u36 Z1774 36),(R Z5201 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2477,(R Z6024 u118 118),Z2477,Z2477⟩,⟨Z3323,Z6611,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3666,Z6745,(R Z87 u82 82)⟩,⟨Z986,Z4672,Z7367,Z986⟩,⟨Z2038,(R Z5369 u96 96),Z2038,Z2038⟩,⟨(R u49 Z2706 49),(R Z6172 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3859,(R Z6876 u118 118),(R u79 Z335 79)⟩,⟨(R u24 Z1185 24),(R Z4802 u96 96),(R Z7713 u104 104),(R u24 Z1185 24)⟩,⟨Z2173,Z5704,Z2173,Z2173⟩,⟨Z2965,Z6292,Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4168,(R Z7075 u104 104),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1502,(R Z5091 u96 96),(R Z7794 u118 118),Z1502⟩,⟨Z2343,Z5865,Z2343,Z2343⟩,⟨(R Z3224 u118 118),Z6539,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4422 u91 91),(R Z7197 u82 82),(R u15 Z737 15)⟩,⟨(R u36 Z1824 36),(R Z5221 u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2518 49),Z6064,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,(R Z6639 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3706,Z6774,(R u36 Z160 36)⟩,⟨Z1071,Z4706,Z7439,Z1071⟩,⟨Z2108,Z5409,Z2108,Z2108⟩,⟨(R Z2779 u38 38),(R Z6204 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z401 u104 104),Z3882,(R Z6908 u82 82),(R Z401 u104 104)⟩,⟨(R u24 Z1201 24),(R Z4854 u96 96),(R Z7734 u104 104),(R u24 Z1201 24)⟩,⟨Z2189,(R Z5747 u96 96),Z2189,Z2189⟩,⟨(R u90 Z3011 90),Z6335,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u76 Z613 76),(R (R Z4211 u84 84) u96 96),Z7132,(R u76 Z613 76)⟩,⟨(R u90 Z1543 90),(R Z5145 u96 96),(R Z7820 u104 104),(R u90 Z1543 90)⟩,⟨(R Z2370 u38 38),Z5955,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3251 127),(R Z6562 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4484,(R Z7245 u82 82),(R u79 Z757 79)⟩,⟨(R u36 Z1842 36),(R (R Z5265 u84 84) u96 96),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2541,Z6092,Z2541,Z2541⟩,⟨Z3493,Z6663,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,Z6692,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4548 u96 96) u124 124),(R (R Z7274 u82 82) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1957 102),(R (R Z5308 u84 84) u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2608 49),Z6131,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z261,Z3759,(R Z6841 u104 104),Z261⟩,⟨Z1093,Z4764,Z7596,Z1093⟩,⟨Z2141,(R Z5463 u96 96),Z2141,Z2141⟩,⟨(R u24 Z2866 24),(R Z6231 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z455,(R Z4006 u96 96),(R Z7016 u104 104),Z455⟩,⟨(R u90 Z1324 90),(R Z4892 u124 124),Z7756,(R u90 Z1324 90)⟩,⟨(R u36 Z2244 36),Z5834,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3128 63),Z6432,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4286,(R Z7157 u104 104),Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R Z7844 u118 118),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6007,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z6592,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z6722,(R u1 Z40 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4648,Z7331,(R (R Z964 u84 84) u91 91)⟩,⟨Z2002,(R (R Z5341 u91 91) u96 96),Z2002,Z2002⟩,⟨(R u36 Z2666 36),Z6154,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u102 Z289 102),Z3817,Z6862,(R u102 Z289 102)⟩,⟨Z1142,Z4784,Z7694,Z1142⟩,⟨Z2157,(R (R Z5648 u91 91) u124 124),Z2157,Z2157⟩,⟨(R u49 Z2921 49),Z6272,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z498 76),Z4048,(R Z7048 u82 82),(R u76 Z498 76)⟩,⟨Z1471,(R Z5069 u84 84),(R Z7779 u104 104),Z1471⟩,⟨Z2312,(R Z5852 u124 124),Z2312,Z2312⟩,⟨Z3192,Z6516,Z3192,Z3192⟩⟩,⟨⟨Z719,(R Z4327 u96 96),(R Z7177 u82 82),Z719⟩,⟨Z1809,(R Z5205 u84 84),Z1809,Z1809⟩,⟨Z2493,Z6030,Z2493,Z2493⟩,⟨Z3327,Z6619,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3683,(R Z6753 u82 82),(R u1 Z104 1)⟩,⟨Z1025,Z4682,(R Z7380 u104 104),Z1025⟩,⟨(R u36 Z2048 36),Z5393,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2739 113),(R Z6182 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,Z6880,(R u79 Z344 79)⟩,⟨(R u24 Z1189 24),Z4809,(R Z7717 u104 104),(R u24 Z1189 24)⟩,⟨Z2177,(R Z5729 u96 96),Z2177,Z2177⟩,⟨Z2977,Z6311,Z2977,Z2977⟩⟩,⟨⟨(R u76 Z595 76),Z4180,Z7118,(R u76 Z595 76)⟩,⟨Z1510,(R (R Z5116 u91 91) u96 96),(R Z7798 u104 104),Z1510⟩,⟨Z2348,(R Z5869 u124 124),Z2348,Z2348⟩,⟨(R Z3228 u118 118),(R Z6544 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4440 u91 91),(R Z7218 u82 82),(R u79 Z744 79)⟩,⟨(R u36 Z1828 36),(R (R Z5247 u84 84) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2527 113),Z6071,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z6644 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3719,(R Z6786 u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z4714 u124 124),(R Z7454 u104 104),Z1076⟩,⟨Z2113,Z5414,Z2113,Z2113⟩,⟨(R u63 Z2815 63),(R Z6210 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z3930 u96 96),(R (R Z6915 u82 82) u118 118),(R (R Z405 u88 88) u104 104)⟩,⟨(R u24 Z1208 24),(R Z4858 u96 96),Z7738,(R u24 Z1208 24)⟩,⟨Z2211,(R Z5751 u96 96),Z2211,Z2211⟩,⟨(R u63 Z3023 63),Z6340,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4236 u84 84),Z7136,(R u15 Z622 15)⟩,⟨(R Z1550 u96 96),Z5167,(R Z7824 u104 104),(R Z1550 u96 96)⟩,⟨Z2375,(R Z5962 u82 82),Z2375,Z2375⟩,⟨(R u127 Z3255 127),Z6567,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4492,(R (R Z7250 u82 82) u104 104),(R u15 Z762 15)⟩,⟨Z1885,(R Z5288 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2545 49),Z6098,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,Z6670,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z6676,(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4504,(R Z7256 u82 82),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),(R Z5295 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2550 49),(R Z6104 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3737,Z6829,(R u1 Z213 1)⟩,⟨Z1081,(R Z4724 u124 124),(R Z7469 u104 104),Z1081⟩,⟨Z2125,(R Z5443 u96 96),Z2125,Z2125⟩,⟨(R u127 Z2834 127),(R Z6216 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3970,(R Z6964 u104 104),(R u1 Z424 1)⟩,⟨(R Z1259 u26 26),(R Z4881 u124 124),Z7743,(R Z1259 u26 26)⟩,⟨Z2223,(R Z5821 u124 124),Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6410,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4244 u84 84),(R Z7143 u118 118),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5173,(R Z7829 u104 104),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2382 102),Z5968,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),(R Z6574 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3602,Z6700,(R u65 Z28 65)⟩,⟨(R Z889 u26 26),Z4626,(R Z7283 u82 82),(R Z889 u26 26)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5314 u91 91),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u113 Z2624 113),Z6138,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3764,Z6847,(R Z273 u38 38)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4771 u84 84) u91 91),(R Z7617 u104 104),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2146,Z5495,Z2146,Z2146⟩,⟨(R u24 Z2878 24),Z6250,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z4024,(R Z7021 u104 104),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4898,Z7762,(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u36 Z2253 36),Z5840,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3154 127),(R Z6444 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,Z4298,Z7162,Z695⟩,⟨(R u102 Z1756 102),Z5191,(R Z7849 u118 118),(R u102 Z1756 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),Z6600,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3652,Z6737,(R u1 Z45 1)⟩,⟨Z973,Z4658,(R Z7355 u104 104),Z973⟩,⟨(R Z2025 u104 104),Z5360,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6162 u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z300,Z3842,(R (R Z6867 u104 104) u118 118),Z300⟩,⟨(R Z1176 u88 88),Z4794,(R Z7703 u118 118),(R Z1176 u88 88)⟩,⟨Z2166,(R (R Z5661 u96 96) u124 124),Z2166,Z2166⟩,⟨(R u113 Z2943 113),Z6280,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z504 90),Z4142,Z7058,(R u90 Z504 90)⟩,⟨Z1490,Z5076,Z7787,Z1490⟩,⟨Z2326,Z5857,Z2326,Z2326⟩,⟨Z3198,(R Z6527 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4348,(R Z7184 u82 82),(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R (R Z5211 u84 84) u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2504 u104 104),Z6040,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3375,Z6627,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R Z6760 u82 82),(R u65 Z126 65)⟩,⟨Z1046,Z4692,Z7389,Z1046⟩,⟨Z2084,(R Z5401 u124 124),Z2084,Z2084⟩,⟨Z2764,(R Z6195 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3874,Z6892,Z366⟩,⟨(R u24 Z1194 24),(R Z4834 u91 91),(R Z7725 u118 118),(R u24 Z1194 24)⟩,⟨Z2182,(R Z5738 u96 96),Z2182,Z2182⟩,⟨(R Z2990 u26 26),(R Z6322 u104 104),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4193 u84 84),Z7125,(R u92 (R u76 Z605 76) 92)⟩,⟨(R Z1522 u26 26),Z5134,(R Z7810 u118 118),(R Z1522 u26 26)⟩,⟨Z2355,Z5883,Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z6551,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4460 u91 91),(R Z7238 u82 82),(R u79 Z749 79)⟩,⟨(R u36 Z1833 36),(R (R Z5256 u84 84) u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2532 113),Z6080,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R Z6651 u104 104),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3555,(R Z6683 u118 118),(R u1 Z13 1)⟩,⟨(R u79 Z793 79),(R Z4524 u96 96),(R (R Z7263 u82 82) u118 118),(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),(R Z5299 u84 84),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2575 113),Z6110,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3743,Z6833,(R u65 Z227 65)⟩,⟨Z1086,(R Z4751 u84 84),Z7479,Z1086⟩,⟨Z2134,(R Z5456 u96 96),Z2134,Z2134⟩,⟨(R u127 Z2846 127),(R Z6222 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3990,Z6989,(R u65 Z440 65)⟩,⟨Z1280,Z4885,(R Z7748 u104 104),Z1280⟩,⟨Z2236,(R Z5826 u124 124),Z2236,Z2236⟩,⟨(R Z3093 u28 28),(R Z6422 u104 104),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z659 79),Z4254,Z7147,(R u79 Z659 79)⟩,⟨Z1659,Z5178,Z7833,Z1659⟩,⟨(R u102 Z2388 102),Z5992,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),Z6580,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z6707,(R u65 Z32 65)⟩,⟨Z926,Z4634,(R Z7287 u82 82),Z926⟩,⟨Z1977,Z5320,Z1977,Z1977⟩,⟨(R u113 Z2635 113),(R Z6144 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3773,Z6852,(R u102 Z282 102)⟩,⟨(R (R Z1127 u82 82) u118 118),(R Z4777 u84 84),Z7626,(R (R Z1127 u82 82) u118 118)⟩,⟨Z2150,(R Z5504 u124 124),Z2150,Z2150⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6260,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z486 76),Z4032,Z7030,(R u76 Z486 76)⟩,⟨(R Z1363 u28 28),Z4902,(R Z7768 u118 118),(R Z1363 u28 28)⟩,⟨Z2269,(R Z5845 u124 124),Z2269,Z2269⟩,⟨(R u127 Z3166 127),Z6495,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z706,(R Z4306 u124 124),Z7166,Z706⟩,⟨(R u36 Z1770 36),(R Z5196 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2465,Z6019,Z2465,Z2465⟩,⟨Z3320,Z6607,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,Z6742,(R u65 Z66 65)⟩,⟨Z980,Z4664,Z7361,Z980⟩,⟨(R u36 Z2035 36),(R Z5366 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2700,Z6167,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z328 79),Z3849,(R Z6872 u118 118),(R u79 Z328 79)⟩,⟨Z1181,Z4798,Z7709,Z1181⟩,⟨Z2170,Z5694,Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R Z6287 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4162,Z7063,(R Z536 u12 12)⟩,⟨Z1497,Z5085,Z7791,Z1497⟩,⟨Z2338,(R Z5862 u124 124),Z2338,Z2338⟩,⟨Z3209,Z6535,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z732 15),Z4360,(R Z7191 u82 82),(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z5218 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2511 49),Z6058,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z6634 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,Z6769,(R u65 Z130 65)⟩,⟨Z1057,Z4700,(R Z7393 u118 118),Z1057⟩,⟨Z2104,Z5405,Z2104,Z2104⟩,⟨(R Z2776 u38 38),(R Z6200 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z380,Z3879,(R Z6902 u82 82),Z380⟩,⟨(R u24 Z1198 24),(R Z4851 u96 96),Z7729,(R u24 Z1198 24)⟩,⟨Z2186,(R Z5743 u96 96),Z2186,Z2186⟩,⟨Z3008,Z6330,Z3008,Z3008⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4204 u84 84) u91 91),Z7129,(R u76 Z609 76)⟩,⟨(R u90 Z1533 90),(R Z5142 u96 96),Z7814,(R u90 Z1533 90)⟩,⟨Z2364,Z5934,Z2364,Z2364⟩,⟨(R u127 Z3248 127),Z6556,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4470 u96 96),(R Z7242 u82 82),(R u79 Z753 79)⟩,⟨(R u36 Z1837 36),(R (R Z5262 u84 84) u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2537 113),Z6088,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,Z6656,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z6688,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4540 u96 96),(R Z7271 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z5304 u84 84),Z1911,Z1911⟩,⟨(R u49 Z2596 49),Z6126,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3749,(R Z6837 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1090 24),(R Z4757 u96 96),(R Z7486 u118 118),(R u24 Z1090 24)⟩,⟨Z2138,(R Z5460 u96 96),Z2138,Z2138⟩,⟨(R u127 Z2852 127),(R (R Z6227 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4000 u91 91),(R Z7002 u104 104),(R u65 Z449 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4889,(R Z7753 u104 104),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2241,Z5831,Z2241,Z2241⟩,⟨(R Z3097 u28 28),Z6428,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z683,(R Z4270 u96 96),(R Z7154 u104 104),Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5183,Z7841,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u102 Z2394 102),Z6000,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),Z6588,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R Z6712 u118 118),(R u1 Z37 1)⟩,⟨Z939,(R Z4642 u124 124),(R (R Z7292 u82 82) u118 118),Z939⟩,⟨Z1993,Z5324,Z1993,Z1993⟩,⟨(R u36 Z2657 36),Z6150,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R u102 Z286 102),Z3813,(R Z6856 u104 104),(R u102 Z286 102)⟩,⟨(R u24 Z1133 24),(R Z4781 u84 84),Z7688,(R u24 Z1133 24)⟩,⟨Z2154,(R (R Z5605 u91 91) u96 96),Z2154,Z2154⟩,⟨Z2912,(R Z6267 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z492,Z4040,(R Z7044 u82 82),Z492⟩,⟨Z1452,(R (R Z5062 u84 84) u96 96),(R Z7776 u104 104),Z1452⟩,⟨(R (R Z2289 u100 100) u124 124),Z5849,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3183,Z6510,Z3183,Z3183⟩⟩,⟨⟨Z715,(R Z4320 u91 91),(R Z7170 u118 118),Z715⟩,⟨Z1782,(R Z5202 u84 84),Z1782,Z1782⟩,⟨Z2478,Z6026,Z2478,Z2478⟩,⟨Z3324,Z6612,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3668,Z6747,Z88⟩,⟨(R u24 Z989 24),Z4676,Z7369,(R u24 Z989 24)⟩,⟨Z2039,(R Z5370 u96 96),Z2039,Z2039⟩,⟨(R u49 Z2707 49),(R Z6174 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3860,Z6877,(R u79 Z340 79)⟩,⟨(R u24 Z1186 24),Z4805,(R Z7714 u104 104),(R u24 Z1186 24)⟩,⟨Z2174,Z5706,Z2174,Z2174⟩,⟨Z2966,Z6298,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z4170,Z7081,(R u79 Z551 79)⟩,⟨Z1503,Z5095,Z7795,Z1503⟩,⟨Z2344,(R Z5866 u124 124),Z2344,Z2344⟩,⟨(R Z3225 u118 118),Z6540,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4424 u91 91),(R Z7199 u82 82),(R u15 Z741 15)⟩,⟨(R u36 Z1825 36),(R (R (R Z5236 u84 84) u91 91) u96 96),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2524 49),Z6067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z6640 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3710,Z6775,(R Z162 u12 12)⟩,⟨Z1072,Z4708,(R Z7442 u118 118),Z1072⟩,⟨Z2109,Z5411,Z2109,Z2109⟩,⟨Z2806,(R (R Z6206 u82 82) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3883,(R (R Z6910 u82 82) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1202 24),(R Z4855 u96 96),Z7735,(R u24 Z1202 24)⟩,⟨Z2191,(R (R Z5748 u96 96) u124 124),Z2191,Z2191⟩,⟨(R Z3012 u124 124),Z6336,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z618,(R (R Z4212 u84 84) u96 96),Z7133,Z618⟩,⟨(R u90 Z1544 90),(R (R Z5146 u96 96) u124 124),(R (R Z7821 u104 104) u118 118),(R u90 Z1544 90)⟩,⟨(R Z2372 u38 38),Z5956,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3252 127),(R Z6563 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z758,Z4486,(R (R Z7246 u82 82) u118 118),Z758⟩,⟨(R u36 Z1843 36),(R (R (R Z5266 u84 84) u96 96) u124 124),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2542 49),(R Z6094 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,Z6664,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6695 u118 118),(R u65 Z24 65)⟩,⟨(R Z885 u26 26),(R Z4550 u96 96),(R (R Z7275 u82 82) u104 104),(R Z885 u26 26)⟩,⟨(R u102 Z1959 102),(R Z5309 u84 84),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2610 49),Z6132,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3760,Z6842,(R Z269 u38 38)⟩,⟨Z1094,Z4765,Z7604,Z1094⟩,⟨Z2142,Z5484,Z2142,Z2142⟩,⟨Z2871,(R Z6232 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z459,(R Z4008 u96 96),(R Z7017 u104 104),Z459⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4894,Z7758,(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2245,Z5836,Z2245,Z2245⟩,⟨(R u63 Z3140 63),Z6438,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z691,Z4288,Z7158,Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5187,Z7845,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6008,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6594 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z6724 u104 104),(R u1 Z41 1)⟩,⟨(R (R Z965 u84 84) u91 91),Z4650,(R Z7346 u104 104),(R (R Z965 u84 84) u91 91)⟩,⟨Z2015,(R Z5348 u91 91),Z2015,Z2015⟩,⟨(R u36 Z2667 36),Z6155,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R Z6863 u104 104),(R u102 Z291 102)⟩,⟨Z1155,(R Z4788 u96 96),(R Z7695 u118 118),Z1155⟩,⟨Z2158,(R Z5656 u96 96),Z2158,Z2158⟩,⟨(R u49 Z2927 49),Z6274,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4124 u84 84),(R Z7050 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1478,(R Z5070 u84 84),(R (R Z7780 u104 104) u118 118),Z1478⟩,⟨Z2316,Z5853,Z2316,Z2316⟩,⟨Z3194,Z6518,Z3194,Z3194⟩⟩,⟨⟨Z720,(R Z4328 u96 96),(R Z7178 u82 82),Z720⟩,⟨Z1810,(R (R Z5206 u84 84) u124 124),Z1810,Z1810⟩,⟨Z2496,Z6031,Z2496,Z2496⟩,⟨Z3352,Z6620,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,(R Z6754 u82 82),(R u65 Z115 65)⟩,⟨Z1031,Z4684,(R (R Z7381 u104 104) u118 118),Z1031⟩,⟨(R u36 Z2049 36),Z5394,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2743 113),(R Z6184 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R Z6881 u118 118),(R u79 Z346 79)⟩,⟨(R u24 Z1190 24),Z4810,(R Z7721 u118 118),(R u24 Z1190 24)⟩,⟨Z2178,(R Z5732 u96 96),Z2178,Z2178⟩,⟨Z2979,Z6312,Z2979,Z2979⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4184 u124 124),Z7119,(R u92 (R u76 Z599 76) 92)⟩,⟨Z1514,(R Z5119 u91 91),(R Z7799 u104 104),Z1514⟩,⟨Z2349,Z5870,Z2349,Z2349⟩,⟨(R Z3229 u118 118),Z6546,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4442 u91 91),(R (R Z7220 u82 82) u104 104),(R u79 Z745 79)⟩,⟨(R u36 Z1829 36),(R Z5250 u84 84),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2528 113),Z6072,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R (R Z6646 u104 104) u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3721,(R Z6791 u118 118),Z194⟩,⟨(R u24 Z1077 24),(R Z4716 u124 124),(R Z7459 u118 118),(R u24 Z1077 24)⟩,⟨Z2115,(R Z5415 u124 124),Z2115,Z2115⟩,⟨(R u63 Z2820 63),(R Z6211 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z406,Z3946,(R Z6930 u118 118),Z406⟩,⟨Z1235,Z4876,(R Z7739 u118 118),Z1235⟩,⟨Z2212,Z5817,Z2212,Z2212⟩,⟨(R u63 Z3024 63),(R Z6342 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4240 u84 84),(R Z7138 u104 104),(R u15 Z634 15)⟩,⟨Z1553,Z5168,(R (R Z7825 u104 104) u118 118),Z1553⟩,⟨(R u102 Z2376 102),(R Z5963 u82 82),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3256 127),Z6568,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4494,(R Z7251 u82 82),(R u15 Z766 15)⟩,⟨Z1886,(R Z5289 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2546 49),Z6099,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z6671,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,Z6679,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R Z4508 u124 124),(R (R Z7258 u82 82) u104 104),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),(R (R Z5296 u84 84) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2551 49),Z6106,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3739,Z6830,(R u65 Z221 65)⟩,⟨Z1082,Z4726,(R Z7470 u104 104),Z1082⟩,⟨Z2130,Z5447,Z2130,Z2130⟩,⟨(R u127 Z2837 127),(R Z6218 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3980,Z6970,(R u1 Z426 1)⟩,⟨(R Z1260 u26 26),Z4882,Z7744,(R Z1260 u26 26)⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z6411,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4246 u84 84) u124 124),Z7144,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5174,(R (R Z7830 u104 104) u118 118),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u102 Z2383 102),Z5979,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3262 127),(R Z6575 u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z6702 u118 118),(R u65 Z29 65)⟩,⟨Z917,Z4628,(R Z7284 u82 82),Z917⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5315,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u113 Z2632 113),Z6139,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z275,Z3765,(R Z6849 u104 104),Z275⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4772 u84 84),Z7622,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2147,(R Z5497 u124 124),Z2147,Z2147⟩,⟨Z2880,Z6254,Z2880,Z2880⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4026,Z7027,(R (R Z483 u12 12) u26 26)⟩,⟨Z1355,(R Z4899 u124 124),Z7765,Z1355⟩,⟨Z2254,(R Z5841 u124 124),Z2254,Z2254⟩,⟨(R u127 Z3162 127),Z6446,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4300,Z7163,Z697⟩,⟨(R u102 Z1757 102),(R Z5192 u124 124),Z7850,(R u102 Z1757 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6602 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3654,Z6738,(R u65 Z62 65)⟩,⟨Z974,Z4660,Z7356,Z974⟩,⟨(R Z2027 u104 104),(R Z5361 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6163 u118 118),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R Z6868 u104 104),(R u15 Z308 15)⟩,⟨(R Z1177 u88 88),Z4795,Z7704,(R Z1177 u88 88)⟩,⟨Z2167,(R Z5662 u96 96),Z2167,Z2167⟩,⟨(R u113 Z2946 113),Z6282,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,Z4144,Z7059,Z512⟩,⟨Z1494,(R Z5077 u96 96),Z7788,Z1494⟩,⟨Z2327,(R Z5858 u124 124),Z2327,Z2327⟩,⟨Z3199,(R Z6528 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z729 15),Z4352,(R Z7185 u82 82),(R u15 Z729 15)⟩,⟨Z1817,(R Z5214 u84 84),Z1817,Z1817⟩,⟨(R Z2505 u104 104),Z6042,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3376,Z6628,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R Z6761 u82 82),(R u65 Z127 65)⟩,⟨Z1048,Z4694,(R Z7390 u118 118),Z1048⟩,⟨Z2089,Z5402,Z2089,Z2089⟩,⟨Z2768,(R Z6196 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z369 24),Z3875,(R Z6894 u104 104),(R u24 Z369 24)⟩,⟨(R u24 Z1195 24),(R Z4838 u96 96),Z7726,(R u24 Z1195 24)⟩,⟨Z2183,(R Z5739 u96 96),Z2183,Z2183⟩,⟨(R Z2991 u26 26),(R Z6323 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4194 u84 84),(R Z7126 u118 118),(R u76 Z606 76)⟩,⟨(R Z1525 u26 26),Z5135,Z7811,(R Z1525 u26 26)⟩,⟨Z2358,Z5895,Z2358,Z2358⟩,⟨(R u63 Z3239 63),Z6552,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4464 u91 91) u124 124),(R Z7239 u82 82),(R u79 Z750 79)⟩,⟨(R u36 Z1834 36),(R Z5257 u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2533 113),Z6082,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3462,(R Z6652 u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3557,(R Z6684 u118 118),(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4528 u96 96),(R Z7264 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5300 u84 84),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6112,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3745,Z6834,(R u65 Z232 65)⟩,⟨(R u24 Z1087 24),Z4752,(R Z7481 u118 118),(R u24 Z1087 24)⟩,⟨Z2135,(R Z5457 u96 96),Z2135,Z2135⟩,⟨(R u127 Z2847 127),(R Z6223 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3991,(R Z6990 u118 118),(R u65 Z441 65)⟩,⟨(R Z1287 u91 91),Z4886,(R Z7749 u104 104),(R Z1287 u91 91)⟩,⟨Z2237,Z5827,Z2237,Z2237⟩,⟨(R Z3094 u28 28),(R Z6423 u104 104),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R u79 Z660 79),Z4255,Z7151,(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,Z7834,(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 Z2389 102),Z5995,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),Z6583,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z6708,(R u65 Z34 65)⟩,⟨Z934,Z4636,(R (R Z7288 u82 82) u118 118),Z934⟩,⟨Z1978,Z5321,Z1978,Z1978⟩,⟨(R u113 Z2636 113),Z6146,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3774,Z6853,(R u102 Z283 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4778 u84 84),Z7629,(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2151,(R Z5506 u124 124),Z2151,Z2151⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6262,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4034,(R Z7034 u118 118),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1364 u28 28),(R Z5057 u84 84),(R Z7769 u104 104),(R Z1364 u28 28)⟩,⟨(R u76 Z2272 76),Z5846,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3175,Z6500,Z3175,Z3175⟩⟩,⟨⟨Z708,(R Z4308 u124 124),Z7167,Z708⟩,⟨(R u36 Z1772 36),(R (R Z5197 u84 84) u96 96),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2475,Z6020,Z2475,Z2475⟩,⟨Z3321,Z6608,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,Z6743,(R u65 Z68 65)⟩,⟨(R u24 Z982 24),(R Z4665 u124 124),(R Z7363 u104 104),(R u24 Z982 24)⟩,⟨(R u36 Z2036 36),(R Z5367 u96 96),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u49 Z2701 49),Z6168,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3854,Z6873,(R u79 Z331 79)⟩,⟨(R u24 Z1183 24),(R Z4800 u91 91),(R Z7710 u118 118),(R u24 Z1183 24)⟩,⟨Z2171,Z5698,Z2171,Z2171⟩,⟨(R u113 Z2958 113),(R Z6288 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4164,Z7067,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1499,(R Z5086 u124 124),(R Z7792 u118 118),Z1499⟩,⟨Z2339,Z5863,Z2339,Z2339⟩,⟨Z3215,Z6536,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),(R Z4364 u124 124),(R Z7193 u82 82),(R u15 Z734 15)⟩,⟨(R u36 Z1822 36),(R Z5219 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2514 49),Z6062,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3412,(R Z6635 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z139,Z3703,Z6770,Z139⟩,⟨Z1063,(R Z4701 u124 124),Z7422,Z1063⟩,⟨Z2105,(R Z5406 u124 124),Z2105,Z2105⟩,⟨(R Z2777 u38 38),(R Z6202 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z390,Z3880,(R Z6906 u82 82),Z390⟩,⟨(R u24 Z1199 24),(R Z4852 u96 96),(R Z7730 u118 118),(R u24 Z1199 24)⟩,⟨Z2187,(R Z5744 u96 96),Z2187,Z2187⟩,⟨(R u90 Z3009 90),Z6332,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R (R Z4209 u84 84) u96 96),(R Z7130 u104 104),(R u92 (R u76 Z610 76) 92)⟩,⟨Z1534,(R Z5143 u96 96),(R Z7815 u118 118),Z1534⟩,⟨Z2367,Z5935,Z2367,Z2367⟩,⟨(R u127 Z3249 127),Z6559,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4472 u96 96),(R Z7243 u82 82),(R u79 Z754 79)⟩,⟨(R u36 Z1838 36),(R (R Z5263 u84 84) u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u113 Z2538 113),Z6090,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,Z6659,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6690,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4542 u96 96),(R (R Z7272 u82 82) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R (R Z5305 u84 84) u124 124),Z1923,Z1923⟩,⟨(R u49 Z2597 49),Z6128,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z6838,(R u65 Z239 65)⟩,⟨(R u24 Z1091 24),Z4761,Z7588,(R u24 Z1091 24)⟩,⟨Z2139,(R Z5461 u96 96),Z2139,Z2139⟩,⟨Z2855,(R (R Z6228 u82 82) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),Z4002,(R Z7007 u118 118),(R u65 Z450 65)⟩,⟨(R u90 Z1320 90),Z4890,Z7754,(R u90 Z1320 90)⟩,⟨Z2242,Z5832,Z2242,Z2242⟩,⟨Z3124,Z6430,Z3124,Z3124⟩⟩,⟨⟨Z688,(R Z4271 u96 96),(R Z7155 u104 104),Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5184,(R Z7842 u118 118),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2397,(R Z6003 u104 104),Z2397,Z2397⟩,⟨(R u63 Z3270 63),Z6590,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R Z6714 u82 82),(R u1 Z38 1)⟩,⟨Z940,(R Z4644 u124 124),(R Z7300 u104 104),Z940⟩,⟨Z1999,(R Z5325 u124 124),Z1999,Z1999⟩,⟨(R u36 Z2664 36),Z6151,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z287,Z3814,Z6859,Z287⟩,⟨(R u24 Z1136 24),(R (R Z4782 u84 84) u124 124),Z7689,(R u24 Z1136 24)⟩,⟨Z2155,(R Z5628 u91 91),Z2155,Z2155⟩,⟨(R u49 Z2914 49),(R Z6268 u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4044 u124 124),(R (R Z7046 u82 82) u104 104),(R u76 Z496 76)⟩,⟨Z1464,(R Z5066 u84 84),(R Z7777 u104 104),Z1464⟩,⟨Z2295,(R Z5850 u124 124),Z2295,Z2295⟩,⟨Z3188,Z6514,Z3188,Z3188⟩⟩,⟨⟨Z716,(R Z4325 u96 96),Z7171,Z716⟩,⟨Z1791,(R Z5203 u84 84),Z1791,Z1791⟩,⟨Z2479,Z6027,Z2479,Z2479⟩,⟨Z3325,Z6615,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3670,(R Z6748 u82 82),(R u1 Z91 1)⟩,⟨(R Z994 u28 28),Z4678,(R Z7378 u104 104),(R Z994 u28 28)⟩,⟨Z2040,(R (R Z5371 u96 96) u124 124),Z2040,Z2040⟩,⟨(R u49 Z2712 49),(R Z6175 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3861,Z6878,(R u79 Z341 79)⟩,⟨(R u24 Z1187 24),Z4806,(R Z7715 u104 104),(R u24 Z1187 24)⟩,⟨Z2175,(R Z5726 u96 96),Z2175,Z2175⟩,⟨Z2971,Z6306,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z556 79),Z4172,Z7101,(R u79 Z556 79)⟩,⟨Z1504,Z5099,(R Z7796 u118 118),Z1504⟩,⟨Z2345,Z5867,Z2345,Z2345⟩,⟨Z3226,(R Z6542 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4428 u91 91) u96 96),(R (R Z7200 u82 82) u118 118),(R u79 Z742 79)⟩,⟨(R u36 Z1826 36),(R (R Z5241 u84 84) u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2525 113),Z6068,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z6642 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3716,Z6776,(R u76 Z172 76)⟩,⟨Z1074,Z4710,Z7445,Z1074⟩,⟨Z2110,Z5412,Z2110,Z2110⟩,⟨(R u63 Z2811 63),(R (R Z6207 u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3885,(R Z6912 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1203 24),(R Z4856 u96 96),Z7736,(R u24 Z1203 24)⟩,⟨Z2209,(R Z5749 u96 96),Z2209,Z2209⟩,⟨Z3018,Z6338,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z620 15),(R Z4224 u84 84),Z7134,(R u15 Z620 15)⟩,⟨(R u90 Z1545 90),(R Z5147 u96 96),(R Z7822 u104 104),(R u90 Z1545 90)⟩,⟨(R Z2373 u38 38),Z5959,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3253 127),(R Z6564 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4488,(R Z7247 u82 82),(R u15 Z760 15)⟩,⟨(R u36 Z1844 36),(R (R Z5267 u84 84) u96 96),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2543 49),(R Z6095 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z6667 u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z6696 u118 118),(R u65 Z25 65)⟩,⟨(R Z886 u26 26),(R Z4552 u96 96),(R (R (R Z7276 u82 82) u104 104) u118 118),(R Z886 u26 26)⟩,⟨(R u102 Z1968 102),(R (R Z5310 u84 84) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2621 113),Z6134,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3761,Z6843,(R Z270 u38 38)⟩,⟨Z1095,Z4767,Z7611,Z1095⟩,⟨Z2143,Z5485,Z2143,Z2143⟩,⟨(R u24 Z2872 24),Z6234,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z477,Z4018,(R Z7018 u104 104),Z477⟩,⟨(R u92 (R u90 Z1327 90) 92),Z4895,Z7759,(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u36 Z2247 36),(R Z5837 u124 124),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3151 127),Z6439,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z692,Z4290,Z7159,Z692⟩,⟨Z1712,(R Z5188 u124 124),(R Z7846 u118 118),Z1712⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6010,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6595 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z6728,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4652,Z7348,(R Z966 u84 84)⟩,⟨Z2016,(R Z5349 u91 91),Z2016,Z2016⟩,⟨Z2669,Z6156,Z2669,Z2669⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R Z6864 u104 104),(R u102 Z292 102)⟩,⟨Z1167,Z4791,Z7696,Z1167⟩,⟨Z2163,(R Z5657 u96 96),Z2163,Z2163⟩,⟨(R u49 Z2930 49),Z6275,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4132,(R (R Z7051 u82 82) u118 118),(R u76 Z500 76)⟩,⟨Z1479,(R (R Z5071 u84 84) u124 124),(R Z7781 u104 104),Z1479⟩,⟨Z2317,Z5854,Z2317,Z2317⟩,⟨Z3195,Z6523,Z3195,Z3195⟩⟩,⟨⟨Z722,Z4340,(R Z7179 u82 82),Z722⟩,⟨(R Z1812 u100 100),(R Z5207 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2501 u104 104),(R Z6034 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3357,(R Z6623 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3686,(R Z6755 u82 82),(R u65 Z116 65)⟩,⟨Z1032,(R Z4686 u124 124),(R Z7382 u104 104),Z1032⟩,⟨Z2050,Z5398,Z2050,Z2050⟩,⟨(R u113 Z2744 113),(R Z6190 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3866,Z6882,Z349⟩,⟨(R u24 Z1191 24),(R Z4811 u124 124),Z7722,(R u24 Z1191 24)⟩,⟨Z2179,(R Z5734 u96 96),Z2179,Z2179⟩,⟨Z2986,Z6314,Z2986,Z2986⟩⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z4186,Z7120,(R u92 (R u76 Z601 76) 92)⟩,⟨Z1515,(R Z5123 u91 91),(R (R Z7801 u104 104) u118 118),Z1515⟩,⟨Z2351,(R Z5871 u124 124),Z2351,Z2351⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4444 u91 91),(R Z7222 u82 82),(R u79 Z746 79)⟩,⟨(R u36 Z1830 36),(R Z5252 u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2529 113),(R Z6075 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R (R Z6647 u104 104) u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3722,Z6807,(R u1 Z200 1)⟩,⟨(R u24 Z1078 24),Z4718,(R Z7461 u104 104),(R u24 Z1078 24)⟩,⟨Z2116,Z5416,Z2116,Z2116⟩,⟨(R u63 Z2823 63),(R Z6212 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3951,(R Z6939 u104 104),(R u1 Z408 1)⟩,⟨Z1248,Z4877,Z7740,Z1248⟩,⟨Z2214,Z5818,Z2214,Z2214⟩,⟨(R u63 Z3025 63),(R Z6344 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4241 u84 84),Z7139,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5169,(R Z7826 u104 104),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2377,(R Z5964 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3257 127),Z6570,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4496,(R Z7252 u82 82),(R u15 Z767 15)⟩,⟨Z1891,(R (R Z5290 u84 84) u124 124),Z1891,Z1891⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,Z6672,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34598 ok34598)
