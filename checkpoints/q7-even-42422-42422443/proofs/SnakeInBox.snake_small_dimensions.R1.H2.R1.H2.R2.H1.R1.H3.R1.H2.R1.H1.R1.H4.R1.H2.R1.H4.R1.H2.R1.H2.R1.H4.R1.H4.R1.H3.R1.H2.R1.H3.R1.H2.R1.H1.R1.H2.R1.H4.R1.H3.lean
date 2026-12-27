import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s27481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 15302295724) (lf 7896071249239915102252) (lf 15302295724) (lf 15302295724)) (node (lf 118211393167559) (lf 1044940128856637490) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175194343) (lf 8707754996888236507156) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3539321) (lf 109960827576454) (lf 109960827576454)) (node (lf 11142328850567594852366) (lf 9298059832039456702516) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 1062977062656868447) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863540) (lf 1044932977064640562) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1543675923) (lf 819740897712603164) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 13825114190) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980353181) (lf 945830694041911304) (lf 16980353181) (lf 16980353181)) (lf 141304224719085)) (node (node (lf 15944730714125) (lf 810742494416699432) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064504349) (lf 990868890211549196) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642313) (lf 7305793435686459179020) (lf 66528037642313) (lf 66528037642313)) (lf 3490065))) (node (node (node (lf 873778601320824964) (lf 3162451) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 126455515504774) (lf 8043708252224643252268) (lf 126455515504774) (lf 126455515504774)) (node (lf 4899512329) (lf 1098983324787834936) (lf 4899512329) (lf 4899512329)) (node (lf 132507192107241) (lf 8707628905994274553894) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476885643) (lf 688163) (lf 11476885643) (lf 11476885643)) (node (lf 131954281660588) (lf 109963377180726) (lf 131954281660588) (lf 131954281660588)) (node (lf 5704818709) (lf 8559919828922833928200) (lf 5704818709) (lf 5704818709)) (node (lf 16577781943) (lf 1062950674377441336) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 9150359765465805717532) (lf 14161436819) (lf 14161436819)) (node (lf 3825655861) (lf 138555109113976) (lf 3825655861) (lf 3825655861)) (node (lf 1925349) (lf 9002920909869565952008) (lf 1925349) (lf 1925349)) (lf 115457138689183988937637950)) (node (node (lf 121506572230805) (lf 12080021544) (lf 121506572230805) (lf 121506572230805)) (node (lf 95509714830349899919687724) (lf 81370236289044) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1080992019110461640) (lf 6272640663966070390804) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 9297996778346138517550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519691862294538) (lf 945863680263340100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 801734196187250730) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 1116971880478474256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 102816485367955) (lf 131953878499386) (lf 102816485367955) (lf 102816485367955)) (node (lf 712789) (lf 6789149491433807593480) (lf 712789) (lf 712789)) (node (lf 141303956185273) (lf 1044942872669356092) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237015) (lf 9297978754052024352796) (lf 1237015) (lf 1237015)) (node (lf 8120705081) (lf 105012487749640) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 8707529812508821061644) (lf 16443580645) (lf 16443580645)) (lf 8657969217)) (node (node (lf 188431) (lf 1135012667535654952) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 860280998456541222) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 9002776801278559600660) (lf 16846250187) (lf 16846250187)) (lf 3309867))) (node (node (node (lf 13355901063) (lf 3375473) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 7379535397975390371892) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174932169) (lf 945866978798223434) (lf 16174932169) (lf 16174932169)) (node (lf 68727329169461) (lf 9002893906963499352106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9346855575561) (lf 102264245534736) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286613) (lf 113263120072776) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733373595) (lf 7231925392399170682888) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 8707773037675025088580) (lf 16846250171) (lf 16846250171))) (node (node (lf 466953) (lf 8855337961075482624028) (lf 466953) (lf 466953)) (node (lf 94905178124558541550665754) (lf 666609717040283660) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 7231925394598193938444) (lf 6912794663) (lf 6912794663)) (lf 3285391)) (node (node (lf 4362346525) (lf 7084333445201925619756) (lf 4362346525) (lf 4362346525)) (node (lf 11953868501719538221060) (lf 891817740988891178) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127639725) (lf 882786895388966932) (lf 139104127639725) (lf 139104127639725)) (lf 3506491)))) (node (node (node (node (lf 548869) (lf 3211591) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 7600959372857044434988) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 882810542673657912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 9002920916466635718676) (lf 16040911055) (lf 16040911055))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 16040452267) (lf 136351522422836) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1099008059235991647) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9002893911361545863218) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 10469310492) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 138552290541646) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1098953083654209544) (lf 778319) (lf 778319)) (lf 1153060609606975724)) (node (node (lf 33537319477261) (lf 11543085096) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570860061) (lf 1062926485121916940) (lf 68723570860061) (lf 68723570860061)) (node (lf 108807751488355205487820872) (lf 8707745985290935238668) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3277077))) (node (node (node (lf 4630585349) (lf 3178841) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 1135001672419541036) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012103) (lf 108864469516348) (lf 15638012103) (lf 15638012103)) (node (lf 16175177961) (lf 9002812839971183280166) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 16643981379) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 64327672045589) (lf 6272559592575707807752) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 8560172056890246201400) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5704491029) (lf 6715425576528734748700) (lf 5704491029) (lf 5704491029)) (node (lf 66524816023607) (lf 1117024657037197396) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887)) (lf 2105535)) (node (node (lf 121506840682637) (lf 900819985864507432) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 909832138022010900) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 7231871355800711905300) (lf 1925227) (lf 1925227)) (lf 3522847))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 96218878664843) (lf 11677630510) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053955576127045770) (lf 1062957277017636932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577896691) (lf 9002812842170206535722) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973579) (lf 774698306382430224) (lf 1140973579) (lf 1140973579)) (node (lf 837769598330101906) (lf 9150566947541339553850) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 696393) (lf 8707610875103090622472) (lf 696393) (lf 696393)) (node (lf 1121531563521933496) (lf 1098987168514752572) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 837755298235498524) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 891817738707189768) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906676933) (lf 747674507984289804) (lf 15906676933) (lf 15906676933)) (lf 17249050817)) (node (node (lf 1319063) (lf 1117002666804314152) (lf 1319063) (lf 1319063)) (node (lf 17248559289) (lf 882810541465698342) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 8560090972305744085012) (lf 1941613) (lf 1941613)) (lf 3457327))) (node (node (node (lf 1140924423) (lf 3482023) (lf 1140924423) (lf 1140924423)) (node (lf 1417387) (lf 9297996781644673400884) (lf 1417387) (lf 1417387)) (node (lf 1974473) (lf 1062960569982378058) (lf 1974473) (lf 1974473)) (node (lf 112434528969722038816768052) (lf 9002920928561263624234) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1224996691971784716) (lf 109960827043856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 12416622771) (lf 131954818023496) (lf 12416622771) (lf 12416622771)) (node (lf 1126020867820175514) (lf 828737102253850632) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68727732084845) (lf 8707854102468317904964) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959644179) (lf 10469670940) (lf 3959644179) (lf 3959644179)) (node (lf 138001260109995) (lf 765688908842614796) (lf 138001260109995) (lf 138001260109995)) (node (lf 15638257831) (lf 9002812825677532119052) (lf 15638257831) (lf 15638257831)) (lf 3178761)) (node (node (lf 10805813393) (lf 7379508371979579588652) (lf 10805813393) (lf 10805813393)) (node (lf 125357748953282) (lf 1044928579018416170) (lf 125357748953282) (lf 125357748953282)) (node (lf 9298240007368016167084) (lf 990873288056471572) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3326269)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 9150485875051465343020) (lf 56628540137479) (lf 56628540137479)) (node (lf 1646665) (lf 909828286174543928) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 8707854076080038838292) (lf 1974385) (lf 1974385))) (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (node (lf 12953444525) (lf 1135006070466052148) (lf 12953444525) (lf 12953444525)) (node (lf 5704933397) (lf 6567671468958578475016) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 8707908135768241799218) (lf 7986667575) (lf 7986667575))) (node (node (lf 10134659219) (lf 1134992876326158364) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 16643981396) (lf 100617327796375) (lf 100617327796375)) (node (lf 843877) (lf 8117450172732132589576) (lf 843877) (lf 843877)) (lf 1153060609204256988)) (node (node (lf 51131384569877) (lf 819750793317302312) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 860280997248581652) (lf 35738221912093) (lf 35738221912093)) (node (lf 108807751488355205353373736) (lf 8707773006888699510796) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408153))) (node (node (node (lf 9463472261) (lf 3359067) (lf 9463472261) (lf 9463472261)) (node (lf 1333122668064743462) (lf 98967723868206) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 13490495625) (lf 129755190755388) (lf 13490495625) (lf 13490495625)) (node (lf 17248952553) (lf 9002839861568947552294) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652997285959254020) (lf 7084252365015470014480) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 63225878437907) (lf 105565599039546) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426781003799) (lf 7231790284410349322248) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121032761) (lf 9002956965054864048184) (lf 8121032761) (lf 8121032761))) (node (node (lf 99516339626131) (lf 98966515908636) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542185) (lf 860268901815189512) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (lf 2023663)) (node (node (lf 990879889489084564) (lf 1135007169977434152) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1564859) (lf 990896931314827284) (lf 1564859) (lf 1564859)) (node (lf 8255266891) (lf 6567806583544469602324) (lf 8255266891) (lf 8255266891)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3211625) (lf 4765048839) (lf 4765048839)) (node (lf 102816082649227) (lf 7084369478396991160372) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339913230) (lf 909835982755938374) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 8707691958588081111082) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 7379508356586416799760) (lf 3154239495) (lf 3154239495)) (node (lf 1089973376620322962) (lf 113262583201856) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 7231889363602151653384) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 1098993765584617532) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 7379562406379015110684) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475188) (lf 990866691188293640) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876165) (lf 6789167508031340363788) (lf 1876165) (lf 1876165)) (lf 2105585)) (node (node (lf 1269903) (lf 16107044904) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1062954526560845862) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 7231952420594004721684) (lf 68727060930661) (lf 68727060930661)) (lf 3277107))) (node (node (node (lf 4899086345) (lf 3195253) (lf 4899086345) (lf 4899086345)) (node (lf 15906218155) (lf 7896071253637961613364) (lf 15906218155) (lf 15906218155)) (node (lf 50033618231379) (lf 1044950569250971730) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641320629) (lf 828760191998033970) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1187983) (lf 9664364560) (lf 1187983) (lf 1187983)) (node (lf 134702322573461) (lf 8043708267617806041160) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725718605853) (lf 7748461248061741924360) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329235005) (lf 9003074065242245660740) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 138548935098396) (lf 12550643867) (lf 12550643867)) (node (lf 1126004372998078634) (lf 828739303625916428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16577781927) (lf 8560117989505461846028) (lf 16577781927) (lf 16577781927)) (lf 3244301)) (node (node (lf 1319057) (lf 7379517379178834346028) (lf 1319057) (lf 1319057)) (node (lf 125357547602052) (lf 860288695843356722) (lf 125357547602052) (lf 125357547602052)) (node (lf 1135039063399366828) (lf 7305793440084505690132) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3440961)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 131952938975276) (lf 127005875364007) (lf 127005875364007)) (node (lf 7047028807) (lf 990893079467360312) (lf 7047028807) (lf 7047028807)) (node (lf 1657386792662171752) (lf 9003074038853966594068) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476770955) (lf 548904) (lf 11476770955) (lf 11476770955)) (node (lf 16174817455) (lf 7379562420672666271798) (lf 16174817455) (lf 16174817455)) (node (lf 6241820741) (lf 7305541231908302716936) (lf 6241820741) (lf 6241820741)) (node (lf 16712130743) (lf 891813885987225656) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 7084324429206577840156) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 136353804124246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 8560181037701221892104) (lf 942183) (lf 942183)) (lf 1007727)) (node (node (lf 85837127663781805736280076) (lf 819754091852234792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570810925) (lf 860288693830090772) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835899593) (lf 9003001976861882023948) (lf 136904835899593) (lf 136904835899593)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 6863008546213539004462) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 891820484734795844) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1098969576328626214) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 774698303698042896) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031319405306755432466) (lf 9298023806540972556346) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211594469526) (lf 8117233999950018412552) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775456441) (lf 9003056044246666379320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 98966516703378) (lf 9297969746852769595420) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279119913) (lf 860285394489851912) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 7231790286609372577804) (lf 7852630117) (lf 7852630117)) (lf 8658067569)) (node (node (lf 270363) (lf 900825483422728232) (lf 270363) (lf 270363)) (node (lf 35738222010401) (lf 1062930883168165908) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906726091) (lf 7453250299084138692628) (lf 15906726091) (lf 15906726091)) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3260781) (lf 13355786375) (lf 13355786375)) (node (lf 1053937981860438154) (lf 8855256909476329340980) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714439) (lf 1044943972181205062) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 1098971775351881770) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 9297969740255699828752) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864371) (lf 136352327729216) (lf 64325255864371) (lf 64325255864371)) (node (lf 121510733439179) (lf 8707628889501600137224) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 1099008059235991612) (lf 16980599019) (lf 16980599019))) (node (node (lf 188425) (lf 9150449837458353291292) (lf 188425) (lf 188425)) (node (lf 33539064487979) (lf 1062924286098661384) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 8707628891700623392780) (lf 7047274567) (lf 7047274567)) (lf 3187075)) (node (node (lf 1564815) (lf 117653516222504) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 860288695306485802) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314407980) (lf 8117396136133673811988) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3424567))) (node (node (node (lf 79174032212100) (lf 3342709) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906218125) (lf 7600959377255090946100) (lf 15906218125) (lf 15906218125)) (node (lf 102158438002440724053245970) (lf 1044956066809110620) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 9002839868166017318962) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187981) (lf 1080943082922999824) (lf 1187981) (lf 1187981)) (node (lf 16443154581) (lf 1117002666804412488) (lf 16443154581) (lf 16443154581)) (node (lf 12839492372788973043740) (lf 9002839845076273135624) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 9003002015344788996178) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12550627467) (lf 1134992876326518812) (lf 12550627467) (lf 12550627467)) (node (lf 35738222026797) (lf 882782499154460684) (lf 35738222026797) (lf 35738222026797)) (node (lf 62129454243881) (lf 891789696731414540) (lf 62129454243881) (lf 62129454243881)) (lf 3375377)) (node (node (lf 417827) (lf 102266124582956) (lf 417827) (lf 417827)) (node (lf 98530627489893313900199942) (lf 909832140035276850) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 15302230148) (lf 8043645201829859950636) (lf 15302230148) (lf 15302230148)) (node (lf 127008023060679) (lf 1062954527366152242) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175194287) (lf 9002902902068126203924) (lf 16175194287) (lf 16175194287))) (node (node (lf 109960827576452) (lf 3187075) (lf 109960827576452) (lf 109960827576452)) (node (lf 11142328850567594819598) (lf 113261777895476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 1099005865245966440) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1117027414004498612) (lf 1062947375842558002) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1812111379) (lf 837755296490520604) (lf 1812111379) (lf 1812111379)) (node (lf 93694038668630720082395158) (lf 119860592590926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138553297944732) (lf 990866690986704904) (lf 138553297944732) (lf 138553297944732)) (lf 141304224719069)) (node (node (lf 33537051025421) (lf 819749693805658152) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860085) (lf 1044940126306500620) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642281) (lf 7748515293456293724172) (lf 66528037642281) (lf 66528037642281)) (lf 3522833))) (node (node (node (lf 1089541) (lf 3195219) (lf 1089541) (lf 1089541)) (node (lf 126456052375686) (lf 963864884029325356) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259970569) (lf 1098979471933562936) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194349) (lf 6789203551122010554406) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624369291) (lf 688195) (lf 13624369291) (lf 13624369291)) (node (lf 131953073684624) (lf 113261912113206) (lf 131953073684624) (lf 131953073684624)) (node (lf 7852433429) (lf 8707493781512778776584) (lf 7852433429) (lf 7852433429)) (node (lf 16577650871) (lf 1098979471933276216) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 9297933718055750565916) (lf 1220629) (lf 1220629)) (node (lf 66524279136309) (lf 981897974504915022) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 9002956938666584981512) (lf 1990885) (lf 1990885)) (lf 2105595)) (node (node (lf 121506572230797) (lf 98961684070440) (lf 121506572230797) (lf 121506572230797)) (node (lf 95509714816837451367415836) (lf 882810540257738772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1117020816129425608) (lf 6567788569145960087572) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3408159))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 90068884532266470469812234) (lf 109962840309806) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233317385788735498) (lf 990899676537126980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 7231925411090868355114) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907278172292) (lf 7084324422609508073488) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 133603213615283) (lf 136351925076026) (lf 133603213615283) (lf 133603213615283)) (node (lf 712777) (lf 747672308961034248) (lf 712777) (lf 712777)) (node (lf 1153058410315284712) (lf 1062957271447273532) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 450583) (lf 7084387479601361141788) (lf 450583) (lf 450583)) (node (lf 8120639529) (lf 74773166522376) (lf 8120639529) (lf 8120639529)) (node (lf 15638241477) (lf 9002677717688710758412) (lf 15638241477) (lf 15638241477)) (lf 17249050873)) (node (node (lf 778255) (lf 13422362664) (lf 778255) (lf 778255)) (node (lf 11806492703664705601568) (lf 860285396503117862) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 6789203541226405904404) (lf 16846250155) (lf 16846250155)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3408241) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 102266661453876) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893181585) (lf 990902975072010314) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582389332) (lf 8560181056392919564330) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 18143082815497) (lf 9297996761853464100880) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524332597) (lf 13422461000) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 7748434226463977652232) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 8117513256112264724548) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450144256008) (lf 9150485866255372320796) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 94905178124558541550600218) (lf 860278797688422412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040927463) (lf 7305712370893166362636) (lf 16040927463) (lf 16040927463)) (lf 3293443)) (node (node (lf 270353) (lf 7379481350381815316524) (lf 270353) (lf 270353)) (node (lf 11953940559313576148996) (lf 891806191083634730) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 139104396091565) (lf 891794094777925652) (lf 139104396091565) (lf 139104396091565)) (lf 3522875)))) (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 30239724216359) (lf 900814489111822380) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 882806688410271800) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911023) (lf 8117513229723985657876) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885787659) (lf 3473789) (lf 2885787659) (lf 2885787659)) (node (lf 11745419407) (lf 138550545711156) (lf 11745419407) (lf 11745419407)) (node (lf 6241820755) (lf 5460866824533992112136) (lf 6241820755) (lf 6241820755)) (node (lf 8121147447) (lf 9002902918560800620594) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422773267) (lf 85767544438812) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669491) (lf 14362001492) (lf 135802102669491) (lf 135802102669491)) (node (lf 2105565) (lf 7305793433487435923464) (lf 2105565) (lf 2105565)) (lf 1153060609606975708)) (node (node (lf 51129505521677) (lf 94563637493800) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977645) (lf 1098983321835044876) (lf 35738221977645) (lf 35738221977645)) (node (lf 108807456308923179341512744) (lf 9002893890470824935436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293461))) (node (node (node (lf 1409392645) (lf 3211609) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 9150666019036560490540) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512009) (lf 111057050353724) (lf 13490512009) (lf 13490512009)) (node (lf 16175177961) (lf 828753594928267302) (lf 16175177961) (lf 16175177961))) (node (node (lf 24740957921293) (lf 16644595832) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284424723) (lf 138550679928886) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 6567707497755597504520) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 8707746009480191049784) (lf 8121131113) (lf 8121131113))) (node (node (lf 5704687637) (lf 6862999529118679597084) (lf 5704687637) (lf 5704687637)) (node (lf 3825655849) (lf 107764958093380) (lf 3825655849) (lf 3825655849)) (node (lf 1990891) (lf 9003056017858387312648) (lf 1990891) (lf 1990891)) (lf 2056439)) (node (node (lf 121506572181645) (lf 12214255656) (lf 121506572181645) (lf 121506572181645)) (node (lf 516151) (lf 909808494965243924) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 8560036929110215540756) (lf 7449976939) (lf 7449976939)) (lf 3162407))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 129204361732267) (lf 131953073193006) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173196812426) (lf 1062957271447494724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16846332147) (lf 828755793951522858) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973575) (lf 6641611572038928285712) (lf 1140973575) (lf 1140973575)) (node (lf 1089973376620331187) (lf 109964048269376) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 991317) (lf 6567806576947399835656) (lf 991317) (lf 991317)) (node (lf 1153058410315186360) (lf 1044946171204288572) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159251) (lf 7896044218846057807900) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184565) (lf 891787499385962504) (lf 136902151184565) (lf 136902151184565)) (node (lf 1941733) (lf 8560036924712169029644) (lf 1941733) (lf 1941733)) (lf 17249018097)) (node (node (lf 1319055) (lf 13825065000) (lf 1319055) (lf 1319055)) (node (lf 1153027620231119008) (lf 882796792805621798) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 68727060930667) (lf 8707664924895688933396) (lf 68727060930667) (lf 68727060930667)) (lf 3506479))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 22541129293831) (lf 22541129293831)) (node (lf 11611234445) (lf 7379562419573154644020) (lf 11611234445) (lf 11611234445)) (node (lf 1646737) (lf 1098989372571549770) (lf 1646737) (lf 1646737)) (node (lf 112434676543674628493180980) (lf 8707908131370195288106) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784712) (lf 900799095949033488) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 136352864600136) (lf 134702591025331) (lf 134702591025331)) (node (lf 1126020317460381850) (lf 7231952413996934955016) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 70926889558125) (lf 9003002007648207601732) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 117658213859356) (lf 6107389979) (lf 6107389979)) (node (lf 138001260109979) (lf 860285394758287372) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 828739301277106188) (lf 16040911047) (lf 16040911047)) (lf 3211529)) (node (node (lf 12953329821) (lf 98967589650476) (lf 12953329821) (lf 12953329821)) (node (lf 109964384813188) (lf 1062954526829281322) (lf 109964384813188) (lf 109964384813188)) (node (lf 1080994218402152620) (lf 1044916484390223892) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9298059827641410191404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 945860937456959544) (lf 4899528773) (lf 4899528773)) (node (lf 62129856946281) (lf 9003001981259928535060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 11745468561) (lf 7084387493895012302902) (lf 11745468561) (lf 11745468561)) (node (lf 64327135158341) (lf 6789032397843495747592) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 9003056040948131495986) (lf 16712130803) (lf 16712130803))) (node (node (lf 10403094675) (lf 6641602571436743295004) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 16912449620) (lf 135801968418983) (lf 135801968418983)) (node (lf 876645) (lf 8560172030501967134728) (lf 876645) (lf 876645)) (lf 1056887)) (node (node (lf 51131384569869) (lf 837765192095219752) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 765693306889125908) (lf 68723839311917) (lf 68723839311917)) (node (lf 136905372803303) (lf 9002920912068589207564) (lf 136905372803303) (lf 136905372803303)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3391835) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 7600869301964008489006) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 128106595131529) (lf 134153237332028) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248952553) (lf 882796790993616934) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887652997286160605188) (lf 7379400270195359711248) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 92484965266054652776169490) (lf 864793388674187322) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164807) (lf 7305577260705321746440) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943288) (lf 8707854095871248138296) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626117) (lf 810733700471226396) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543157) (lf 666607518017028104) (lf 4362543157) (lf 4362543157)) (node (lf 7315726437) (lf 6567707499954620760076) (lf 7315726437) (lf 7315726437)) (lf 2023615)) (node (node (lf 990879889489084556) (lf 864793387331960872) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564855) (lf 990873288258060308) (lf 1564855) (lf 1564855)) (node (lf 7181262891) (lf 6789167512429386874900) (lf 7181262891) (lf 7181262891)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 129205167055019) (lf 7379517383576880857140) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 945864779774967878) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 882798990016872490) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 98965710602256) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 12885590080) (lf 1482805) (lf 1482805)) (node (lf 67626206978123) (lf 7305676339897124077576) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615675) (lf 1044956066809086012) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (node (lf 136352328261814) (lf 1044940126038065160) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892455) (lf 765688906493804556) (lf 1892455) (lf 1892455)) (lf 17248952513)) (node (node (lf 1564827) (lf 16643981352) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 1098983323579875366) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 7305739396888977145876) (lf 68727060930605) (lf 68727060930605)) (lf 3309875))) (node (node (node (lf 40134926016521) (lf 3228021) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417357) (lf 9150449850652492824628) (lf 1417357) (lf 1417357)) (node (lf 63227757748243) (lf 1062964973599031378) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104664576181) (lf 7231952437086679138354) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9731940489) (lf 131951059927056) (lf 9731940489) (lf 9731940489)) (node (lf 12416622741) (lf 963880277192114248) (lf 12416622741) (lf 12416622741)) (node (lf 68725718556701) (lf 8117396129536604045320) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8707908146763358076998) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 9298086840443081441308) (lf 14698127515) (lf 14698127515)) (node (lf 1126004372998078618) (lf 105012756185100) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15503777959) (lf 8707691942095406694412) (lf 15503777959) (lf 15503777959)) (lf 3260685)) (node (node (lf 1581217) (lf 9150404810258172526636) (lf 1581217) (lf 1581217)) (node (lf 1630279) (lf 882810542271004722) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7453367392674450538516) (lf 1957999) (lf 1957999)) (lf 3473729)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 127005338427527) (lf 136350985551916) (lf 127005338427527) (lf 127005338427527)) (node (lf 4899528713) (lf 1044940129259290680) (lf 4899528713) (lf 4899528713)) (node (lf 1657395039200723052) (lf 6789167522324991524902) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624254603) (lf 837765192699297838) (lf 13624254603) (lf 13624254603)) (node (lf 12953428113) (lf 105565330604086) (lf 12953428113) (lf 12953428113)) (node (lf 7852499029) (lf 7453115184498247565320) (lf 7852499029) (lf 7852499029)) (node (lf 16577880279) (lf 945857082320977976) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 7379472334386467536924) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 136354072559706) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 8707754990291166740488) (lf 942187) (lf 942187)) (lf 1007711)) (node (node (lf 85837127663780156267462668) (lf 837768490630152232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570810909) (lf 828743701672427540) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803273) (lf 8707908114877520871436) (lf 136905372803273) (lf 136905372803273)) (lf 3440925))) (node (node (node (lf 1155205) (lf 3244381) (lf 1155205) (lf 1155205)) (node (lf 32438747488267) (lf 100067235512366) (lf 32438747488267) (lf 32438747488267)) (node (lf 12175328519692063694914) (lf 909834889686761540) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986913395) (lf 8707745999584586399782) (lf 7986913395) (lf 7986913395))) (node (node (lf 6346382602072256233604) (lf 810727101253877776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816619602099) (lf 109963645616186) (lf 102816619602099) (lf 102816619602099)) (node (lf 135254360342678) (lf 8559955857719852957704) (lf 135254360342678) (lf 135254360342678)) (node (lf 141303956283625) (lf 9003074058645175894072) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 98966046916740) (lf 6863008536317934354460) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639541) (lf 860288693024784392) (lf 8120639541) (lf 8120639541)) (node (lf 7315693637) (lf 7453151215494289850380) (lf 7315693637) (lf 7315693637)) (lf 8658067521)) (node (node (lf 270351) (lf 12885426216) (lf 270351) (lf 270351)) (node (lf 70922862567481) (lf 1062954525352886292) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906726059) (lf 8117333085738890510356) (lf 15906726059) (lf 15906726059)) (lf 3162411))) (node (node (node (lf 11208351879) (lf 3309933) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578930204810) (lf 9150404814656219037748) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893165199) (lf 1062958370959122502) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 7305793452179133595690) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 100065222246416) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 138551351017536) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139091) (lf 9002776794681489833992) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8560181070686570725444) (lf 16980599003) (lf 16980599003))) (node (node (lf 3825377289) (lf 9298023790048298139676) (lf 3825377289) (lf 3825377289)) (node (lf 67624059232307) (lf 1098983321566609416) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274535) (lf 9002776796880513089548) (lf 7047274535) (lf 7047274535)) (lf 3195139)) (node (node (lf 855771900466610318) (lf 131948912214056) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1728707) (lf 105014769451050) (lf 1728707) (lf 1728707)) (node (lf 13429788191944845590572) (lf 8560117993903508357140) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359035))) (node (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 900818887158333492) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1062970465587028060) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461493) (lf 882803388063383602) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715081) (lf 1116971880478834704) (lf 10805715081) (lf 10805715081)) (node (lf 1098979476296319124) (lf 9150548940839411433544) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1567320846287716380) (lf 882780298319200264) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067245805) (lf 9003074085033454960744) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 9150666010240467468316) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026781) (lf 891789698409218060) (lf 35738222026781) (lf 35738222026781)) (node (lf 66527500755017) (lf 1044912086343712780) (lf 66527500755017) (lf 66527500755017)) (lf 3408145)) (node (node (lf 12148121733) (lf 9150422824656682041388) (lf 12148121733) (lf 12148121733)) (node (lf 98531217785703672605851654) (lf 909824987639660594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 8707745989688981749780) (lf 7584210991) (lf 7584210991)) (lf 3178821))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 15302295684) (lf 9150449846254446313516) (lf 15302295684) (lf 15302295684)) (node (lf 118210990497927) (lf 1098983324385181746) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943823) (lf 8560199058696801173524) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 11745452199) (lf 12080283700) (lf 11745452199) (lf 11745452199)) (node (lf 1089988771729391762) (lf 1099005860212703327) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 1098976173398392882) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3422724115) (lf 864776894657396764) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 131955220676686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1044909887320457224) (lf 778331) (lf 778331)) (lf 141304224653533)) (node (node (lf 18143888187405) (lf 864785690750451752) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064438813) (lf 1044912086343999500) (lf 33539064438813) (lf 33539064438813)) (node (lf 62129453998121) (lf 8117450174931155845132) (lf 62129453998121) (lf 62129453998121)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3227987) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1080958476085788716) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028745) (lf 107764957872188) (lf 7047028745) (lf 7047028745)) (node (lf 16175194345) (lf 801731997163995174) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624500363) (lf 1597524) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 12214501430) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 9002641686692668473352) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 7305793459875714990136) (lf 2039929) (lf 2039929))) (node (node (lf 1946329107) (lf 6862972507520915324956) (lf 1946329107) (lf 1946329107)) (node (lf 35737953558569) (lf 1135020364117213262) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876163) (lf 8707854069482969071624) (lf 1876163) (lf 1876163)) (lf 2105591)) (node (node (lf 88521223348365) (lf 837769590141796392) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 882786897200971796) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465800) (lf 6789149498030877360148) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3473695))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 7600959373956556062766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 1044942878508122180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255332403) (lf 7453286339975785627690) (lf 8255332403) (lf 8255332403))) (node (node (lf 774704907479523460) (lf 7379472327789397770256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133602945163411) (lf 138550948364346) (lf 133602945163411) (lf 133602945163411)) (node (lf 991319) (lf 7231871349203642138632) (lf 991319) (lf 991319)) (node (lf 9445854497302812360888) (lf 1098986069003108412) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 712727) (lf 7379535384781250838556) (lf 712727) (lf 712727)) (node (lf 106115288719541) (lf 882810539452432392) (lf 106115288719541) (lf 106115288719541)) (node (lf 1908965) (lf 6272640659568023879692) (lf 1908965) (lf 1908965)) (lf 17249050865)) (node (node (lf 86441664369572614215221262) (lf 109956800512040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 860288695038050342) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 801722101559345172) (lf 15772246187) (lf 15772246187)) (lf 3359023))) (node (node (node (lf 7305658333200028598407) (lf 3441009) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 7896044232040197341236) (lf 59926403964941) (lf 59926403964941)) (node (lf 1974479) (lf 1044946177043005514) (lf 1974479) (lf 1974479)) (node (lf 112434676557187077582389300) (lf 8707755008982864412714) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10035172900632860393480) (lf 105562780467216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 8707664918298619166728) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 8707809066472044118084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959660571) (lf 9298059818845317169180) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 747674510333100044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16577798375) (lf 8560090967907697573900) (lf 16577798375) (lf 16577798375)) (lf 3326211)) (node (node (lf 532513) (lf 6862999537914772619308) (lf 532513) (lf 532513)) (node (lf 97926681115941660810297348) (lf 909820589593149482) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 909808493555843092) (lf 139104127590573) (lf 139104127590573)) (lf 3178813)))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 7896107278036934131756) (lf 56628003282983) (lf 56628003282983)) (node (lf 8486466154191170060422) (lf 891817741928415288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 8707809040083765051412) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033271307) (lf 3506557) (lf 5033271307) (lf 5033271307)) (node (lf 16040452263) (lf 8855364995867386429492) (lf 16040452263) (lf 16040452263)) (node (lf 5704933445) (lf 6124949611188743929864) (lf 5704933445) (lf 5704933445)) (node (lf 7986896983) (lf 8707773027779420438578) (lf 7986896983) (lf 7986896983))) (node (node (lf 5570453523) (lf 1080949679992406044) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 14630469716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810593) (lf 7453367386077380771848) (lf 1810593) (lf 1810593)) (lf 1153060609606910172)) (node (node (lf 33537050976269) (lf 1080958476085461032) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 1098955282677751820) (lf 35738221977629) (lf 35738221977629)) (node (lf 108807751456828358694338600) (lf 8560181039900245147660) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326229))) (node (node (node (lf 4630618117) (lf 3277145) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 9298276000423524368428) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147913) (lf 127550328660028) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952557) (lf 7231952430489609371686) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887580933094851559428) (lf 6641530507245635469328) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 1116992771199762486) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 9002893914660080746552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 860264503768612872) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851)) (lf 2056431)) (node (node (lf 720662262378037388) (lf 100061195714600) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516143) (lf 945860935041040404) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 8707610881700160389140) (lf 7315742795) (lf 7315742795)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3342691) (lf 2617368583) (lf 2617368583)) (node (lf 102815948431499) (lf 136351119769646) (lf 102815948431499) (lf 102815948431499)) (node (lf 1695823) (lf 1098986074036666436) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 7231952432688632627242) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 95667175669776) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177462849682) (lf 9150485886046581620800) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 991305) (lf 6789167505832317108232) (lf 991305) (lf 991305)) (node (lf 1153058410180968632) (lf 1098989367538040892) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642899) (lf 9150422815860589019164) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897460) (lf 909801897895477256) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443547845) (lf 8707610877302113878028) (lf 16443547845) (lf 16443547845)) (lf 2105593)) (node (node (lf 1564833) (lf 688168) (lf 1564833) (lf 1564833)) (node (lf 565315) (lf 990883183862710310) (lf 565315) (lf 565315)) (node (lf 62129722712109) (lf 9002812830075578630164) (lf 62129722712109) (lf 62129722712109)) (lf 3162419))) (node (node (node (lf 40133315338247) (lf 3539313) (lf 40133315338247) (lf 40133315338247)) (node (lf 15906218155) (lf 105565196386356) (lf 15906218155) (lf 15906218155)) (node (lf 1974417) (lf 1098989367538212938) (lf 1974417) (lf 1974417)) (node (lf 112434676557187076642734132) (lf 9003056036550084984874) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1224996691971768328) (lf 7896107262643771342864) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12148170901) (lf 138551887888456) (lf 12148170901) (lf 12148170901)) (node (lf 1810525) (lf 7305739390291907379208) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8707908145663846449220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 131951865233436) (lf 10537361555) (lf 10537361555)) (node (lf 138001260044443) (lf 801717705861644300) (lf 138001260044443) (lf 138001260044443)) (node (lf 16040911015) (lf 7231952416195958210572) (lf 16040911015) (lf 16040911015)) (lf 3293449)) (node (node (lf 1319069) (lf 7896017206044386557996) (lf 1319069) (lf 1319069)) (node (lf 1026930679425286276) (lf 1098983323848310826) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135039063399415980) (lf 1062930883168141332) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3375425)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 113261241024556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 945857083193573432) (lf 57729259987013) (lf 57729259987013)) (node (lf 70926084186217) (lf 8707908119275567382548) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 16174669997) (lf 102266795671606) (lf 16174669997) (lf 16174669997)) (node (lf 46734814781461) (lf 630578718649188360) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 9003074055346641010738) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 6715389547731715719196) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 119861129461846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 8707745983091911983112) (lf 942181) (lf 942181)) (lf 1056879)) (node (node (lf 85837127537679366701088780) (lf 864786790262095912) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 860285395295158292) (lf 68723839311901) (lf 68723839311901)) (node (lf 136904835915977) (lf 9002956940865608237068) (lf 136904835915977) (lf 136904835915977)) (lf 3473689))) (node (node (node (lf 1122437) (lf 3440987) (lf 1122437) (lf 1122437)) (node (lf 1333122668064743432) (lf 8855247898978539700270) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 15638012041) (lf 134148203995196) (lf 15638012041) (lf 15638012041)) (node (lf 1974505) (lf 1044926379994873894) (lf 1974505) (lf 1974505))) (node (node (lf 95118293049483) (lf 85771570872336) (lf 95118293049483) (lf 95118293049483)) (node (lf 92487031319406406334308386) (lf 7896071256936496496698) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164759) (lf 7453151213295266594824) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 9003002001051137835064) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 810733704834072708) (lf 7896017197248293535772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 747672311309844488) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852597349) (lf 6789068428839538032652) (lf 7852597349) (lf 7852597349)) (lf 1958079)) (node (node (lf 990878240020267148) (lf 12482723880) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564847) (lf 1044940126843371540) (lf 1564847) (lf 1564847)) (node (lf 16040960235) (lf 765693304540315668) (lf 16040960235) (lf 16040960235)) (lf 3375401))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 837765199746654346) (lf 100067638165556) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16040714443) (lf 990900776048754758) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 909820588183748650) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745239183) (lf 7600869285471334072336) (lf 11745239183) (lf 11745239183)) (node (lf 33538930286643) (lf 117660629778496) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398212635) (lf 8117333079141820743688) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 1062977062656868412) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 864776895999770652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261812) (lf 1044909887320743944) (lf 136352328261812) (lf 136352328261812)) (node (lf 7449944167) (lf 7231889365801174908940) (lf 7449944167) (lf 7449944167)) (lf 2105537)) (node (node (lf 1237135) (lf 16912449576) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 1098969576328912934) (lf 1614019) (lf 1614019)) (node (lf 13429788193594314408036) (lf 7453313349478921994260) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259))) (node (node (node (lf 4899282953) (lf 3277173) (lf 4899282953) (lf 4899282953)) (node (lf 1941677) (lf 9298023803242437673012) (lf 1941677) (lf 1941677)) (node (lf 102158438020456222141603906) (lf 1062964968028889170) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 8560118010396182773810) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940489) (lf 136349106503696) (lf 9731940489) (lf 9731940489)) (node (lf 16443187381) (lf 981894675970031688) (lf 16443187381) (lf 16443187381)) (node (lf 1567320846287716436) (lf 8560117987306438590472) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658419804) (lf 9003056051943247773766) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 1080949679992766492) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 76972189777932) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908841) (lf 9002839847275296391180) (lf 1908841) (lf 1908841)) (lf 3293453)) (node (node (lf 319523) (lf 7084387488397454164012) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 882803389875388466) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211051) (lf 7748515297854340235284) (lf 7584211051) (lf 7584211051)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 100067236438150) (lf 138550008840236) (lf 100067236438150) (lf 100067236438150)) (node (lf 57729259986953) (lf 1062954527768805432) (lf 57729259986953) (lf 57729259986953)) (node (lf 1657395039200723048) (lf 765703200144965670) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476787339) (lf 12080021539) (lf 11476787339) (lf 11476787339)) (node (lf 16174817453) (lf 864791189650931766) (lf 16174817453) (lf 16174817453)) (node (lf 6241820693) (lf 7748263089678137262088) (lf 6241820693) (lf 6241820693)) (node (lf 16577880247) (lf 990893079265771576) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 94568469331996) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 9002902895471056437256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 974959)) (node (node (lf 85837127663781805736230924) (lf 864790088797028392) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570745373) (lf 81368088805396) (lf 68723570745373) (lf 68723570745373)) (node (lf 9150666052579048063176) (lf 9003056020057410568204) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 7084387489496965791790) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175256455500754599946) (lf 909834883244310596) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255348851) (lf 8707908129171172032550) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 9664004112) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617462112403) (lf 9298059835337991585850) (lf 100617462112403) (lf 100617462112403)) (node (lf 135254360244374) (lf 8707529810309797806088) (lf 135254360244374) (lf 135254360244374)) (node (lf 141303956283577) (lf 891820483057057852) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 810733704834072708) (lf 7084369465202851627036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543145) (lf 828737104602660872) (lf 4362543145) (lf 4362543145)) (node (lf 7852564549) (lf 7748299120674179547148) (lf 7852564549) (lf 7852564549)) (lf 8658034801)) (node (node (lf 778273) (lf 105558753935400) (lf 778273) (lf 778273)) (node (lf 11806208975238779568160) (lf 1062930883168428052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 8560054943508725055508) (lf 16040943819) (lf 16040943819)) (lf 3244331))) (node (node (node (lf 13355835527) (lf 3342701) (lf 13355835527) (lf 13355835527)) (node (lf 1053944579064422538) (lf 9297978767246163886132) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071970524325265550) (lf 1098987173548294214) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727329415221) (lf 8560172049193664806954) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7600842263877932630150) (lf 7084387473004291375120) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299827) (lf 1116998268757901376) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439131) (lf 6789203534629336137736) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 8707755023276515573828) (lf 16980598971) (lf 16980598971))) (node (node (lf 172041) (lf 109961632350236) (lf 172041) (lf 172041)) (node (lf 32439015923739) (lf 1098953083654496264) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449927719) (lf 6789203536828359393292) (lf 7449927719) (lf 7449927719)) (lf 3219847)) (node (node (lf 270365) (lf 136347495596072) (lf 270365) (lf 270365)) (node (lf 1613893) (lf 882810541734133802) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314358828) (lf 8707691946493453205524) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3391803))) (node (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 25841409253391) (lf 8043681235024925491252) (lf 25841409253391) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 1098999268176199772) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 891810587452342322) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187977) (lf 774704900767809564) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 9150666034429723279432) (lf 1499191) (lf 1499191)) (node (lf 16980353243) (lf 891787497708158984) (lf 16980353243) (lf 16980353243)) (lf 139105067245789)) (node (node (lf 8043618171440365453450) (lf 9298239962830412316700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311931) (lf 909804096918732812) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500754985) (lf 1062926485121630220) (lf 66527500754985) (lf 66527500754985)) (lf 3440913)) (node (node (lf 15369412781) (lf 7379562415175108132908) (lf 15369412781) (lf 15369412781)) (node (lf 98531217821732469624815622) (lf 945860937054306354) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449731119) (lf 9002893894868871446548) (lf 7449731119) (lf 7449731119)) (lf 3195205))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 286725) (lf 286725)) (node (lf 125356406571140) (lf 109962706092076) (lf 125356406571140) (lf 125356406571140)) (node (lf 8486466157489772093634) (lf 105015708975160) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943791) (lf 8707773011286746021908) (lf 16040943791) (lf 16040943791))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 11745452175) (lf 131953475846196) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 1099008064269221996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982748852) (lf 8707746006181656166450) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5570207763) (lf 900805692213231644) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 136353267253326) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1062924286098374664) (lf 778327) (lf 778327)) (lf 139104664527069)) (node (node (lf 33537319477269) (lf 900814488306286632) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723570860077) (lf 1062954524816015372) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500509225) (lf 8560172032700990390284) (lf 66527500509225) (lf 66527500509225)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3277139) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 1116987273641623596) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490512069) (lf 107758515421244) (lf 13490512069) (lf 13490512069)) (node (lf 1974511) (lf 8707664934791293583398) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281644176) (lf 131953610063926) (lf 131954281644176) (lf 131954281644176)) (node (lf 51132995510293) (lf 6124985639985762959368) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 7748515317645549535288) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3557007381) (lf 95667980976156) (lf 3557007381) (lf 3557007381)) (node (lf 4362543159) (lf 1117010363385823316) (lf 4362543159) (lf 4362543159)) (node (lf 1925351) (lf 9003001974662858768392) (lf 1925351) (lf 1925351)) (lf 2105583)) (node (node (lf 121506840682645) (lf 864791188308672552) (lf 121506840682645) (lf 121506840682645)) (node (lf 532543) (lf 891794096455729172) (lf 532543) (lf 532543)) (node (lf 1117024664621449416) (lf 747678906030800916) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3490079))) (node (node (node (lf 1543577607) (lf 3195235) (lf 1543577607) (lf 1543577607)) (node (lf 102816082665643) (lf 113261375242286) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 1044942872669577284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7718199347) (lf 8707664936990316838954) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 94567664025616) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 1135009369000935482) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120868937) (lf 8560036922513145774088) (lf 8120868937) (lf 8120868937)) (node (lf 1153058410315284664) (lf 1044943972181000252) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838659603) (lf 102265050841116) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297269) (lf 882780300131205128) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443613413) (lf 6789149493632830849036) (lf 16443613413) (lf 16443613413)) (lf 2105597)) (node (node (lf 1319067) (lf 963880277192015912) (lf 1319067) (lf 1319067)) (node (lf 12953526433) (lf 105014501015590) (lf 12953526433) (lf 12953526433)) (node (lf 9224444023324234301610) (lf 7231925398996240449556) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3440943))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (node (lf 59927477723149) (lf 8855274923874838855732) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695889) (lf 1044946171204460618) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582258228) (lf 8707773023381373927466) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1224988445433233416) (lf 9298023783451228373008) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 119860189937736) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855771) (lf 9002812823478508863496) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 9002956971651933814852) (lf 2072701) (lf 2072701))) (node (node (lf 6107144219) (lf 113260167282716) (lf 6107144219) (lf 6107144219)) (node (lf 102816351084699) (lf 860280996711710732) (lf 102816351084699) (lf 102816351084699)) (node (lf 15638257863) (lf 8707664920497642422284) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 4362346513) (lf 7084360466799689891884) (lf 4362346513) (lf 4362346513)) (node (lf 11953940565910645915652) (lf 1044940128319766570) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 945837291111677972) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3277117)))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 56628540153895) (lf 8855337969871575646252) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486466157489704943750) (lf 909832140437930040) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855513644349823500462) (lf 9002956945263654748180) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 1080962874132299828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7852433491) (lf 6272523563778688778248) (lf 7852433491) (lf 7852433491)) (node (lf 7986798647) (lf 9002920932959310135346) (lf 7986798647) (lf 7986798647))) (node (node (lf 82814444134824463330082835) (lf 1116978477548240924) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 16107044948) (lf 135802102669479) (lf 135802102669479)) (node (lf 17181671584) (lf 7748515291257270468616) (lf 17181671584) (lf 17181671584)) (lf 1139548161054703836)) (node (node (lf 51129237020685) (lf 1116987273641295912) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 860278798225293332) (lf 68723839311925) (lf 68723839311925)) (node (lf 108807751488355205487591464) (lf 9002902897670079692812) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375385))) (node (node (node (lf 4630683653) (lf 3293529) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 7379508373079091216430) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 15638012101) (lf 127556167467068) (lf 15638012101) (lf 15638012101)) (node (lf 1974509) (lf 8707691956389057855526) (lf 1974509) (lf 1974509))) (node (node (lf 9887652990688889487364) (lf 6862891436130552741904) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 63225610002451) (lf 7379562422871689527354) (lf 63225610002451) (lf 63225610002451)) (node (lf 5839151175) (lf 666607515668217864) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 8560181064089500958776) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980840616371454885892) (lf 7379508363183486566428) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120639543) (lf 630578720997998600) (lf 8120639543) (lf 8120639543)) (node (lf 1089999768121016514) (lf 6124985642184786214924) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2056383)) (node (node (lf 8117288054694580748428) (lf 1116992771199516712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1581247) (lf 945837291984273428) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 9002758786880050085908) (lf 7315742763) (lf 7315742763)) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3178857) (lf 2617434119) (lf 2617434119)) (node (lf 129205167038635) (lf 6863008549512073887796) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 1098986069003329604) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 8560118005998136262698) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 6715425569931664982032) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376486105234) (lf 9298059838636526469184) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1549304248285167688) (lf 765686707470549000) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 8389615731) (lf 1044950569250865212) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 9297996768450533867548) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780468) (lf 945830694914506760) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2007269) (lf 6567806579146423091212) (lf 2007269) (lf 2007269)) (lf 17249018049)) (node (node (lf 1269911) (lf 14630469672) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1044940128051331110) (lf 581699) (lf 581699)) (node (lf 68726792478765) (lf 828743699323617300) (lf 68726792478765) (lf 68726792478765)) (lf 3227955))) (node (node (node (lf 2751602697) (lf 3178869) (lf 2751602697) (lf 2751602697)) (node (lf 11611234445) (lf 864790090139303988) (lf 11611234445) (lf 11611234445)) (node (lf 131955221397648) (lf 990907373118521426) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028083) (lf 9003074050948594499626) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 9150485859658302554128) (lf 9731956873) (lf 9731956873)) (node (lf 16443154611) (lf 927851480038883400) (lf 16443154611) (lf 16443154611)) (node (lf 51133398294557) (lf 7453313342881852227592) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366077) (lf 9003056050843736145988) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 136349911810076) (lf 10537361547) (lf 10537361547)) (node (lf 855786745484361882) (lf 860288693293219852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781959) (lf 8117396131735627300876) (lf 16577781959) (lf 16577781959)) (lf 3178765)) (node (node (lf 12953329809) (lf 7084369473998944649260) (lf 12953329809) (lf 12953329809)) (node (lf 1026930679425286276) (lf 1098971775352168490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135037413930598572) (lf 1098959680723976212) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 11543412780) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 990896933730746424) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161132323242088) (lf 9003056024455457079316) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 327715) (lf 10403029131) (lf 10403029131)) (node (lf 12953444497) (lf 9297996782744185028662) (lf 12953444497) (lf 12953444497)) (node (lf 64327135158293) (lf 7231754255613330292744) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 882806686598266936) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161191059) (lf 6862963500321660567580) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 9002893888271801679880) (lf 876647) (lf 876647)) (lf 1056863)) (node (node (lf 85837127663781805736280084) (lf 11677319208) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 828743699524943892) (lf 33538661785629) (lf 33538661785629)) (node (lf 136905372803301) (lf 8560280119092047478796) (lf 136905372803301) (lf 136905372803301)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3539291) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 9297969756748374245422) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 891820491177246788) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2105585) (lf 1062940778772791334) (lf 2105585) (lf 2105585))) (node (node (lf 95118293082253) (lf 9297861653864642740240) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 9150449853951027707962) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135254360342726) (lf 7748299118475156291592) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775554745) (lf 8707908139066776682552) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85771907383428) (lf 8855247889082935050268) (lf 85771907383428) (lf 85771907383428)) (node (lf 3825639465) (lf 860280996443275272) (lf 3825639465) (lf 3825639465)) (node (lf 7047258181) (lf 666609714691473420) (lf 7047258181) (lf 7047258181)) (lf 1153058960071049406)) (node (node (lf 990879889489035404) (lf 1135009369000722472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581121) (lf 1044916484390510612) (lf 1581121) (lf 1581121)) (node (lf 16846266603) (lf 7231889370199221420052) (lf 16846266603) (lf 16846266603)) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064430763) (lf 7896026217641687826484) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13893197967) (lf 1044943978019749958) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 1044928579018129450) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 8855247882485865283600) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 131954281152576) (lf 31339638579221) (lf 31339638579221)) (node (lf 104576584825608357357961242) (lf 8560054936911655288840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 1099005860212703292) (lf 16980599027) (lf 16980599027))) (node (node (lf 1543675913) (lf 7896071240443822080028) (lf 1543675913) (lf 1543675913)) (node (lf 1531963) (lf 1062954524547579912) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 8560054939110678544396) (lf 7986815079) (lf 7986815079)) (lf 3162371)) (node (node (lf 1564823) (lf 113255335444520) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 860285396771553322) (lf 1630403) (lf 1630403)) (node (lf 13429734148749317144620) (lf 7748461254658811691028) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906218125) (lf 109963242962996) (lf 15906218125) (lf 15906218125)) (node (lf 102157552558725185994768402) (lf 1098993770618060882) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028021) (lf 8707691962986127622194) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805715085) (lf 138548129792016) (lf 10805715085) (lf 10805715085)) (node (lf 134702591025301) (lf 1080973869248577608) (lf 134702591025301) (lf 134702591025301)) (node (lf 1567303803656110108) (lf 8707691939896383438856) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 114852675792889672658288700) (lf 9003074068540780544074) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 1116978477548601372) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026805) (lf 882810539720867852) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642343) (lf 882782497342455820) (lf 66528037642343) (lf 66528037642343)) (lf 3326221)) (node (node (lf 352291) (lf 7379535393577343860780) (lf 352291) (lf 352291)) (node (lf 98531217821735768226848834) (lf 891817741525762098) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584211047) (lf 8117450179329202356244) (lf 7584211047) (lf 7584211047)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 126456052433063) (lf 927836086876094508) (lf 126456052433063) (lf 126456052433063)) (node (lf 7047028805) (lf 1062950674377728056) (lf 7047028805) (lf 7047028805)) (node (lf 1657395039200706664) (lf 8560054953404329705510) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624270987) (lf 12080144436) (lf 13624270987) (lf 13624270987)) (node (lf 105564794618000) (lf 9150449851752004452406) (lf 105564794618000) (lf 105564794618000)) (node (lf 7852433477) (lf 8117197971152999383048) (lf 7852433477) (lf 7852433477)) (node (lf 16577781975) (lf 1044936275599523896) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 774704903452196892) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 138554572243056) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 8707773004689676255240) (lf 1892581) (lf 1892581)) (lf 909407)) (node (node (lf 86322065875085) (lf 900818886352863272) (lf 86322065875085) (lf 86322065875085)) (node (lf 95507501207548606221221916) (lf 105013293056020) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117024664621465828) (lf 9003074034455920082956) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490077))) (node (node (node (lf 1220741) (lf 3293533) (lf 1220741) (lf 1220741)) (node (lf 90068884532267570048622626) (lf 102266258800686) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 12175328513094792527882) (lf 945863686705791044) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 9003074048749571244070) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 79170474672144) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133602945179827) (lf 12482936890) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108003719927611542) (lf 9002677715489687502856) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 945863679390810172) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 98966516703364) (lf 100066027552796) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524816023593) (lf 74771019038728) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906709733) (lf 8559955859918876213260) (lf 15906709733) (lf 15906709733)) (lf 8658034753)) (node (node (lf 221199) (lf 1116998268757737512) (lf 221199) (lf 221199)) (node (lf 11806492703664705601592) (lf 1098983322371915796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 8707628896098669903892) (lf 16040943787) (lf 16040943787)) (lf 3260715))) (node (node (node (lf 11208417415) (lf 3285391) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 7084387492795500675124) (lf 1417261) (lf 1417261)) (node (lf 1695945) (lf 1098987168514957382) (lf 1695945) (lf 1695945)) (node (lf 68727597867061) (lf 8707746001783609655338) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187857) (lf 7379535378184181071888) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 1135012667535818816) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 801715504489578504) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 9002902928456405270596) (lf 16846315707) (lf 16846315707))) (node (node (lf 466965) (lf 900805693018800156) (lf 466965) (lf 466965)) (node (lf 67623924949035) (lf 860268902083624972) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798631) (lf 801717703512834060) (lf 7986798631) (lf 7986798631)) (lf 3227907)) (node (node (lf 2214830097) (lf 1117010363385823272) (lf 2214830097) (lf 2214830097)) (node (lf 11953940565910847266882) (lf 882798991828877354) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 139104396091627) (lf 9002839851673342902292) (lf 139104396091627) (lf 139104396091627)) (lf 3440955))) (node (node (node (lf 109960357789828) (lf 3473785) (lf 109960357789828) (lf 109960357789828)) (node (lf 61026049810471) (lf 8855337974269622157364) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410953375891) (lf 1062977068226936936) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 909824986230259762) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1204243) (lf 810733698323644444) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 9298276015816687157320) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832853149) (lf 909801896486076424) (lf 14832853149) (lf 14832853149)) (lf 139105067180253)) (node (node (lf 1286173) (lf 783720896249823272) (lf 1286173) (lf 1286173)) (node (lf 33539064504365) (lf 945832893937762316) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454227497) (lf 1098955282677465100) (lf 62129454227497) (lf 62129454227497)) (lf 3457297)) (node (node (lf 12081004676) (lf 105564659515436) (lf 12081004676) (lf 12081004676)) (node (lf 98531217821735768159698950) (lf 990889780932476978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194347) (lf 8560181044298291658772) (lf 16175194347) (lf 16175194347)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p27481 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f541f250418a82167c294867e8f6f21f43db47d990fa1f627a5cf4b056d40fe123836ea07b05c40d6503b843a087c81cc0130a3e081281bc669206b0f94819c80310ed40c6143902f813a0962816c78b10ed40ae02b8063086d14960318573081d035e06c80d700410f961e683e48033006429282029533123c251849f1be926a654c833d064e26a254cca99065626e2242c3db0909403601a900d0a3e080a814c5691e52004c111502783c20dec812c165032d408e29f85a2a0431b741b8501f84a60dc21f7c03707dd40762b485a28bff18042ff852ea0330d0c1a0832f134d32e66828ca1031a32ea64fd019193e06440c98c8a993f32e40c68c9ea03715a42cf5019995e32540c78d029fa7152c13a820292b315447e9494d9bfa124477344858cb21212490ca9f12b225341bc8920a02f1d142f18708890b048424248fb93ba01bc47d48ef80de23ba55bc43708a6103a54fcab7140a0dec4fd4279807609e4101437387620dca4dfc03500ae01e23e1c7eb0f8526be4df833d064e26ba4dfc9bf06562a7a80ac04307e1404e08b8486a02300cc09b900f803a01e2128c2d1004209440bc8374a01b015c111500b8ae215b439b5009848e0dc215bc1f9056d2ade1c28391156d401e1ed81170909401636e8372a0072b644b7837b15853e363a28f8c87971d241e5500187b612127ffc54b04061784297476d90a621043b64ffd806601fa7a3c569043d1f167a387c48abf033414143018abe190c180851d042a1d9c426437587620dd27fdc3b10dba0dd27fcc5c5014a096a7fbca731fe13fd629b858c847b07dc045823c9fe7182c303852e87c30f341f04ff183ee022c1214fef91d225740558a069fc309947f04f09884614dc1f24a739e721dba52dcf0914e629441a08a5a94e70c9c1978a729fdb00fc09a4feb8e561c8c3654fe9805a3f8a7f3c3b10c96193c1b84fe583ee024c1214fe38a760f9a7f0c53b0b5e0f340fb808b005a090c3dd83e6900721044014fdf8aa2010c1024fdd8a9e19fa3c5c8410f153f6e31986250e6d3f6601d81fe9faf0f340c78f5b1f123f56402878d8fd61e327e9c04304053f4629385290dc93c2e2b98f0a9f9f1cbc396872b04320c740ea828e9f9b0ebc3aa81f307953f2e3a4870c910f17ec1d680cd0501218e443888910c53f2617c8fb8847f07dc3208359056a3c4c11f4fc784e635da7e2c5390dde176a7e1c7cd0f0d3f0606287430e6d1b0635c86c10e6d3efe04982409f7b190425181050cd63d2c15c47cd91061f327ddc2f31f7300fc1024fb78a5e19bc2f34fb5824212223b5c76b0ff93ece01483e29f630f5c02e80db081d3ebe031828d04413eb61838f0a858b008478782c506313eae2a28fa984de3e3a7d3c09b088d3e9644887c48f3322243cc4fa39e8e2072062c6d90dae14ba060c0c1002a03127d0c3af07953e7e2a086bf0b3d3e760df80e89f3717ec30e4f998bf6082c1414f978136112a7cac53f0b7217aa7c9c5451f2309cc7c7c03b04053e362ff87369f170ec43718736836f196409082cc836b06d40e381b69ef314747bc85da9f130b7c2558105025d3e1e19e832b15353e162b0805107f91dae442876a9f0703d421a807c8d9b1b7439b46c98d9a1c943644f818dda176a7bfc7590ff53df6292851f0856102a7bdc51d1ef3215444188449edb00c47b64f7782fe04ba7bac5af04ca175a7b9c0351ee303f403c4f6f81ea01e27b6c0f5017d3dae1f185db1ed31ffc42bc87b10ad3d9e377866a9ec303f423747bb9ec21eea7aec0311eb91d863b088750cd53d96351815306313d8e07e807c9027204c7b0c8830ff53d7e00d801500f93d7607a807a9eb714f401784ab07cd3d6624b8107025d3d5e351815309751dee37b80eb110e22243bd478990be1e227aac6b50d761cda059c18f016504fe2a28200827304fc00b81388107026405d40818106004c0404f4f87b23d3a7a9c30d0bbb017c11145d98bba144c2ec4f51822604d27a7c5c5014a11227a6cdef05ea373a78ec2731e393cd63708370800f001c0028f348227044c08881da9e971f34441886e9e7716343d5cf3b0f551c462a5820288bb183422e470f8e1e1c8c3884f358c820ada3d9c2631e691d9e3b387b2901f21044074f1f9e3e1eea7a4c7210c3a223c7a3c89110c13d164418812900f153c10247598eb2201a7a1c11502753d0600380010ab6084a797c007000a0b747974f3f87aa15441f84f3d900e3cee441884e9e73220c3dd4f379012205279ac007000616bc12048278ec2209a428c55907f51d763ae88509e67045c09b4f31803e04da797c3590c820ae23e8c7610fa120263ae880887d70f541f54f2d85e607fa795c81710f62092794c54504053c9e1ea83ee9e4b10a42d04f2387aa0fc2790c5db10263c7e44188549e3b09d46c44d7d84ea35f278dc7390c391eb644287ac87db150c1ea842f07d93c661ea854d07e13c5e31a85a09e2b220c3d54f138f9e1ef643d87bc9e23156c2c6477f90d21dfa2f8c14d02a200822f6c5f10a4217b2787c14f02960082786c0cd01d53c2e031822287870e9c1e14687822a0b32072c0ab01c91a0634385230d013c2619d833306422a7a783c64f05993c160e481cf03653c0e394872302e20dca780c05b00be076a77fc03d07e1382e24684991c153bf61e684a107c1) (q (ReplayFast.packedGroup 6 0x43c600b8204a1df0ecc1da8057043903a63a081e701d12a064978a8107122982329c6570ca543b62dd85e6889f034c22750eb8e9a1b1a874c74d21c9439e83083c486c305943698360a1cb07b428746918d22052418250e38bf2186a870c32f02861a2c18250dfa1be3adc3578efaa1bf1aac3588ebaa0a7160c82946f98ba61be208fc153097d046e0b681ac80ff047c08d81da806f10c401b807e8f2310c43c850dd876205c40ed509782e20dd23f7c2ed212d0d8e1b187dd0fdd430686083e2a14f05c480245a7908e429a2d2c5a50a3e169a844c5fb019a1e5c3ce8fa50efe21348444f9d83be1e043cf8f9ca1b7091c1ba50d980920852867d0cf032d435e019807aa1ab045416450d382a612f2868c0ab1f6d414682880eaa19f1e7c3f047998f32065a866c16709ad432e3ae8844a1931e2c3e050c7815e43163bb8804a1871d8c3e050c18b1a42fe3ae87fca17b1b841278374a1773f5c03c4791806e0faa0cac791032906ce0b984ff036542e6290852b0d0542de2a78200a16b07fc10080150a420962859c5410d0542c64268618a15f1e7c3fa50ad8a8a168a842c165210942ae2fd8f990f8a186a854c16d02de0082842c38921090c460ed8311051d429e430861aa14b1614039904aa147098476a50a18bb6427e3bb885ca13b045c09d509b8d361cda227c5fd089d194e3298736a13317f41405097807e081a84ac02d0161221e7d28886a1271b6c27e870ca1230cf41e2508f8b0a08d2846c0cd0bf63eda838c39520e1422e398828ea1133e6c2af822b01d5421e0b290858da60d8a841c5bb04ad420603880eaa0ff3e943bc507d9e1e0c6a83dc0d308a113ae37184eaa0f300e405e40e98786418407447998f321e8a83bc057044141d62b48220a0e715241f450718e760f0a837c54b040141b60b984e8a0d717e422750698ae61032833c17b0dc613a230fc129032d186630f87150c3141960f090638e820f0a830c7810fe9417e01a8204a0bb213430e505b8136030a82cc7f710d9415e01a90088f231e643c850558b0a414e2fc861c8f071e0c0755051903a1de2827c0fd010141362fe8282a09703ac3c1861ca07f209c40050218da2135a80fc7c30f4d406601f90098a8a08127f1c06f015603b27ebc05300aa076a7dfc7630f493ef602a83149f3b3e740cc4849838a21227dbc0e90c361e0e3c1886c9f6700c405d8f8d803601e27c4c53d206d3e0e06780ea9f0300d40ff4f6b846e0d8a784c1210cb20b3a55bc013003a04f21ecc3d9156d0b161d982c49dfb151c7db49af879a3daa180c1f5060125360fc8fbc847f0b7411f489595322532059c02b0165224e29c8f8081cb077c0724891876240fa447c3b5203d22260148f08910b1b647c643f187b20fc22afc3ad0abd220e1da900890f740644d74875879a3f8a434c3cd1f65219e0178fd690bf16cc7df4851879e2142421c02f1f1121060188f82856707e415943c5874e0f12140c3ad0501090e0fb8242848b07dc122424183ee0902221c3d10885207e0f38f0c87ef0f3c1fb43fd879e0ff2182c3ab060908560fa8214842707d41094283875a0a0a21fc3d1087d0c0e1d58302857307e415c42b583f20ad21e0c3a707810efe1d383be877b0e9c1de43e3879a0f8a3fcc02f1df90f7e1e683de87cf0f341f3447987a611e21fcc3cf07f10fee1e783fa87ff0f3c1ff447587a611d223ec3d308f911de1e98476889f142422747858ff21e123fbc7f90fed1f8e3fc87e28f071fe43c141c5908607123cfc8430f3d1fae421881e8f03210c3c040118fd600423f4c7eb0fd11dde3f587768fab1fac3ea476390821d8a41fc841107d20be420882e8eeb21043ba484d90d2219a3e4c8690f911ee643487b8821f22240874833911220ca3eec8890fb9211e44888468ecb22443b24831912220c240ec89110391f6e44887da8faf22443eb484b90be21d241ec85f107920b642f882c8fcf217c3f3483b90f620ea40bc87b102d1dc643d87709057221441547a991061ea23abc8830ead208644188208e43224c3904849912a1c82423c88f0e411476424851c908b211c28e47a9908a14723d3c84d0a391e96425851c838b1e9c0e247a18f4a07123c2c7a903891d963d081c4821f1e1408740118eca00423b1c76300211d7e3af80108eb71d6c00847578eae00421d4c0411e450d961d4836486c30ea41b0436387520d8a26bc50509ad11462848450887b0f4421e444187a2110221dc3d1087511ee1e9847a9c17128470543ef876240821eac3d507dd0f2e1d783ca9dff0f5477f501587aa4052802c3b12009404e1ed90129f5b15cc7d64fe58b663f927d3c3d91f4d3ed632c8fb49f2f0f647cb4f5b879a3d6a7bec0591ef93e161e78f849e6b0ec479a4f2d807e3cb2147c3b5051d0fa61ea83e8888f0f64223444587b2111218bc3b3062d0c6e1d9831a863b0ecc18e448187b612021b8c3b106e10dbe1d8836e89130f6c244448387b6120a206c3d708190c561d9831486330ecc18c440f87ae103a205c3d70815101e1eb840688130f5c204444987b21122225c3d90895121e1ed84868a4b0f5c29242798a9609e27e4c54f1f913d961d98f64a09300f41f6487d80823c6209ac033201e04d23c9c87d0f25411e78582230ad210da7d7c5731f5d1e8e3d181c4a08b00bc1f25043825e) (ReplayFast.packedGroup 6 0xd6463e8c7708e6121c26c8c6a9753097c42881f9079a0ec41da825d05a60ecc1d7864117f20d4c3529037095612942498b9f17622eb424384d917522e441ac847297f3196c17d485183f20f341d883b504ba0b4c1798fc9181a2f646108c070c820d642398c0f0892112c226885110221d643ea87fb05720f9408684a5182626c626c8c1688e716cc80f8fe4855700a489590ef055e455c1e683b1076a0ecc10f8527043a006c12e85530a52147c00e8045228a08ec5278bf717e22f5c7dd914303ee2e5460284ab07ca1fec3ac83fb07fa1134256844917f216cc04987a90eae11cc5fe423ba24e0abc52790ef22561ca41d98733076a0ebc18f915b043a087c81d9145008a006c293855304762ce40ad887b22b22e5211dc3b1076a09748ab915f045a26c4116802903f20f3418f83b10e520ecc39983b5075e056c197832710f63fd44ca89b30d8a213c15582f90eae08ec5c849b1863e0ec439483b30e660ebc4d289a710f61b1433b815b05f226c41be8b9ea2c308b43fe875d065e3fd28afc25f166e09cc596802d04ea2d5c5a0910b22bb1eec1f1515ba1de2d1418f872907661ccc1d7815b10f62e8c8accfc90d89449e1d983b5224d455e20a8423169144f62a782f9040d0abe1d983b5055e449e89e83b3076a087462bc01304050abe157827518fd0abe5278c45224e2f9c8958c5721de2d4c20b804b00520ecc1da821d043e451400d85270aa630041578c65089211341fd87590ff60f8a893c26907620ecc1da8257224e0952527d157188a14f429d8c8318fe450c5278be7210709c4841514387660ed417a903a949f455c622853d190643bc60d9159228630045278c2ea2b3306c5a982f902b62ed28abd0ef07660ed429b8535189a2d1481d8fc905ea2e8c0ad8c08949f0b5452751558a4e179a8a9c4c507f945460868756a29f151c33e852b0bcd2ab61928aaca29b151c383867ca297212c334514989b212024cec7290e661b2a4ccc99d1331293e1d883b3075e0d6452f8327149d451e009801d02750d3e1d983af069d45064079141089145161d883b3076a087400e82d10a52087a8a1c3b107660ed416582c90a520074112511387620ecc626911317e5450622683fa8563022c05742af8b5e0f340fc83b10766024c1f187fb0f521d5c15882af152944fe1d883b50b8a029412e512d91fa0ecc1da912d227b147c10f50cba196163289dc5af0f5144e61d983af10f544de169834ca26b149c224512da25a23f2897c53505be44ba899c827101944c628480d303891d6e404875aa25f19045e94bfda0022ff2896c3b3076a3c8c009821ca2570ecc1da857300c60892894c3b3076a3d1a893c52700360892892c07b2247006c05e5121a15e065a88fc4531e9d44762ac83f6a23713647cb511980b2103288bc08d016143f61bd8395158d43de31585ec9dff15341eac43107a92f4e35584a30cd12f462a68efe979f10bc1f44bc98a860fa25e3c3b107662f16090865905a12f0e2dc85e6978318ac1504b8f89b2140a5b1c8610c3923f688b88fc93e7153c101494181e60a7a48ac3b1076a43f247ecb6317862f144a090f7076207340e983b3075e2f1c5e088fd05f22e3c0d6818d122a245c48c832906fa248433b892291fb25045b18bc717822f0c5e281cd03a60ecc1d789f3171e06b40c6891512320c9447e49f397a625045b18bc117862f143948733007e2f245e786c50d5a27ca5e4c9411e512f061338261178127ce1d983af140a0c9c4f94bc3928243dc17a82e905e62f1c5e98bc3171e445c5b18bd112b22f225e8c18d0c82041487b82d3079a12ac42187870f121f3440082b91fd20d645e0cbd121062f0288bc941076a0ebc88ac0f9053d420e1d883b52105250687b81fd1f2244545c78b6321ee07ec39783b10e5207340e98fd304d22f445e381ad1782063488b8941178a0bd41748bd30e122f0c3778359129d445e5e38bd121ee1cbc1d88729075e250c1ac8bc305de2f4c38486ef12b525065e390f70e5e0ec43948941064a240c1ac837d1786445c4884941978e43dc39783b10e520ecc49d835906fa2f0c4a0911785de1c2288ad0f703f61cbc1d8872907660ebc17c82f305da2f4c5e28bc3178e3f4c1348bd10e122f043778359152e26dc1928ab8a227193c1654a6986f629a2888c08b0161442e1ac85af1fe1441e1ac82b8a1ff24b4495837d127143f604c8254a1f710742ac804b07f943e620a85591fe911e6323810d08f143de87d83b1076643cc5e190f70a9e43e41008a4f04d22f1c1ac8bc0a1ef43cc5e18fdf1792441c87d83b3075e2f4c87e8b8f221612ac87f8a510c820adc3e6886f0cd20d0487b50ffa1e60b7c5e150fd97a60ec41d983af21aa00fc87f8bc3040a0b642a28bc5069f43f41a751078a623f7c1008bc90a7609d45e844338866441a87dc3b3075e0d3487d510f8c8219a2886c0fd053d442e1d883b301fe04141648bc2a21318d415050fba1f60ebc4ce8bc4a20f150c1ea5105876a0ebc07e86350549440e3269012933b0cac193899ca2030ecc1d7834ca1ff2f4c1d983af007e08142a28bcf21fa2a241a786ad178943f639483b30e660ebc1a686c4a1f743cc5e183b3075e43e45e982d921ed43e68798bc307660ebc7e48b8f05ae43de1a68bc4a1eb00d440350f387620ecc16582c90a46))) (q (q (ReplayFast.packedGroup 6 0x472e2a791caa3a3153c7c851cf895e2bca8e6c00107c93d2e08286411e9644ba80ac5512029472e17a8204a39303f44df51638f9a07e43d482b90b52458a8e3c2f521e9471602b80311edd470e00e82cc860f0c1c166801d2251470617a8fdea37f1ffc42b85d4a37b06ac09c51bb8a9e0bbc82f47699e2a1da28dcc09904b144ee0fb8533227546de08a82ed059e148c10251b5821a191c60951b384c2064c05851b1a17e3fd28d7c6ed0cc5430620f90c0a35b0f342528b311ed23fa28d5c54f1f7546a640287770561469e08682b8a18b0f9c86280b0a10f421c3fe51a581fa468e019900f027546862118868a33f156c024822b04253cfe01f8f3ea2c3108c8b0519d84be25628cdc03f1fa545b620f83e289ab43141f1418b8aa2010c8c740ad805a062c07180ac89a713542698848a1c316ec2f450878eba162241bc64f022a0bc41674835a222431443a47e38fc60cac19e8a9c8fc726f419389ac8f0b01442b083fa8cd3037c03c404d8c821e3429e83cd05be210c082866b0cd207740b3916d05720adc27884d70712050c41a88370fb21f8c3c290e1009a421a8ccc52104b51d863b08800a32f15241d451958a520b32598c2651661464e32782cea3231bb44bc518f884e3c9a8c6d03307cd40b6816866aa317193c342509981a6426289ec03f227946261398f2ca30f20ac3fe51858e8217e40f39183878a460682e87f2a2ff015c0198f70a2fb04547f6517b8a9609d41004fb587b63ed28bcc54b20bd45de01a8fd2a2eb16e422251738e8e140487251718dc605ec1ba516f8a220f9260bc53b182d45b632286d3057141a60319068a2d71d2c36546cd8e8a1b327e1cfc3057145a685f858aa2cf107c29b86b1045216325e9c53517a5459643b866aa2c70d5c12d515f80a2084a8adc5692251456615c8f132255455e2b3840aa28b16ec2f551438c5e17aa8a0c5c5089544fe04680ae887f02342d6843ea25b156420e804b07f53d661738c0d031a21dc3c58f58a25716bc1328ff0a2530c1c11151278dba1c22892c55b21b1444e2ac841d0b19441e18382cca1df104c1f150d58e561c9481bc67b0e11047e351811ea03f148428f84530816006c2244f21811a16b4790843e849b09340bc836e9f2f13648094f678572210c1c4866a965b44145964c7d81f20302639c10d0c8e11ea635c7070a8e1a12610c5ad0bb5220600782b88fef1fdc4404c1385721f543d347e58f9a1f9249dc93b0416240a5e3c7f707892eb639f83c4811f114c04d84d9088d01360fa808f009a00425afc521153f14ac33e494187122aca48ac7570f0d21468798851178231ac5e382d305d2250448a8c091732304c6038c0d10ee200c7ad491592820b4c4288bc118d62f1c11d81f5153e2ddc61f8ba3184a24541e9863f181a2f7443785af0f52156c7c98c44953f0b4c11d81f5079a057c5d68b5f173e18fc24989150dde2e4433585af10de1ea47c9855b17692506174892117820ed41d78bbf17163084139815b12822d6a428c92110a22e2c13c8c8692430ec41d98c7c90a32f046358bc707621ca439983af0cb621444908bbb170e31cc01784ab020e18fc63b8c1d05ca30c47c982730d8a2a7c63f491584de2452490cbc104f224845b78c7785d243ca5e0c3b107660bb486a4921839a074c5b981ad04ea0c7c32d83b10e521ccc1d78bc117061b14356892097830ed41d78bc0953f1ab454f8669205a04ba428c85116ed31ae63585350a7a31147c98b7698d70ec41d98c6b0a6e31dc63ec64f05de0b2a63bcb8b1f26320a635c2a922260bbc6264c658b5e175a62ec01b017d30ee29485230b4530de01891249867005c00f80bc982f0f9c7b485d6981f16bc2ed83891fc9303624b863f1ecd2ec620f83e49753016403d4b318b5e224a527c41507c526c62d785ad17ce44fc63248fd8aa23e42428c279189111ce88587c10eea4442157c35917b908ee47e912904750976295825c8557022c0468bdd227e30ea11dd12d11fa08ec89382af149e43bc89583b3076a087410f903b228a011400d801d0a3e149c294855305562d1459d8b3922ae3eec8a18b3116b600bc5d442ab87620ed41d9821f0a4e087400d825d20760b4c2a9851f008a451411d912704be0abc527912b055630dc6048bf317ba0f3c20e8fbb228607e45d18c4d184a0414320835908e60ae461d91410fa50aae1d883b50766087c293821d003609742a98529003a01148a2903b0476449c12f82af149e43bc895915700520aac4288ba91762146c3238c33181a2f645cc8c13180e0d6460b88110eb21f0c3fd8ff11fca0f945b78c0f094e26c47cb4c3387620ed41d9821f0a4e087400d825d0aa614a400e80452256450c5df8c5d17da30cc63b8359182e20443ac87c30ff63fc47f283e5171631ac2538f9709b231f260bc3fd17fb12b48004bb183f20f341d883b50766087c293821d0036097481d82d30aa601148958bb107ca1fec3ac87cd0f522ff48a18bbf17da30cc082910697fb0ec41da825d181a2f641fd85b3089a11246074bb183f20f341d883b50766087c293821d003609742a98529003a01148958bb1181a2f645cc84a7092a305c6099001090e13642568c0f07fa16cc5fcc80f0f492ec60fc83cd07620ed41d9821f0a4e087400d825d0aa614a400e9143177e2fb461984a7092a) (ReplayFast.packedGroup 6 0x3236650822919194bce4dd832713554ad695a82a099934bcc694822919914bce11682271c794bc667b8e2f1d561da475b52ef8a8a49a292ec72d0e4e4972976cce925d738ac1158e9ea5d315ac22c860ea5cf186c8314c99993210546504ef58846105c77a50598a96182230dd0590c354b960f783ca9f7f01447df52e393a60d044dd52e18456369296fcdd11bbe124c6eb52178052485a96ec0291f111da61158768a5b74b6c25584951d614b6e75684971d4d338e31f864119c54b6696c8cb1196e124c65f52d9a5b212ac24a8d22a5b3345c24b8d0e807300e479952d78c7e19aa96ac56325a714fc2d050378e5a1c9c38490370ce617fa968c33d15954b3e4e484cb13894b3633b91dca597161c2c28b1c87b747bc1ed801d090d4b2601784ab1f114a9e32c92a6a14316bc132808b214202ba963cae309962baa4fbc9f712a227f41c28aae95f32c9c57c52c58e5a1c9c38651818e82460483249f7a58a0e441bd89f6a58b246c1bc8944a5870dec1c889f8a5830e14558529780fe120a11cc23921312bee2c0861c95f34a5c57c84c115f50f6e398856b07b64a5295fc7410789186e3a0861a9b1b105c6c652bd82ba373a95dc6770d894ae633b86c6a56f091c84b52b58e5a1c9c38490370ce63fca925c56b2495239e45788e6a5671c9c28788dd89fa22c62de84550889085602882148c3f13cc30f48af915e22c41c488dca563072428752af87020e0c4ad506d89fe41b2457c37d072a22ba956c1e503ba22c2955c5b50bcd299e1b88a66a553179429752a78242121a93ec2bb24fa0dca924c051249101ee018807aa54b4a941c7839511594a9645b838d11b1448e0099122a5470e0c4a252a183920c6a8d3c641234d4a7e1c08aae87eb0fd456a529d86fa251a181c14306054a6e2b5840ea5334a6420f842519f54a6676084211a094a5e26584c515e52c9e26184cd09922c9a94ac56b080d4a4e0f8850ea517147c945529185b639e2947cea31b9e0b7c738525587ae4952946c377071a0e3c4a752638a7e498a945c5210c1d4a267f38fdc9593059c0b28ac8a50f14ec3b5497d871a0e3c4be52858b7a1122941c013002a0372940c0a103b549fe15d900524fb073c18c527b82a6496418e52798b7e095a4d1c1291345020e01d8082a4ef1fac3fa52758ac61682939c20b198d2796294852b0c1d245e1998a888fcb1f941d14913922e244c1bd89e4922f0e341bb8916a4e30c6418b814f044143060fc90c0a4df16d42f4526d8e5a1c9c384526b90661c82934c5630b3d499e279926586c20e240b290cea4c7158c2ce46098b6a17aa302c6090c094986706848d1bf5497e92f8a110992289a92fc4cd0996282a92ec2f50e11496e01c813687b712ec25b815108150f5e1ed83d7096d49661ed86590a5d495e0d180c28dab0afc18c44d79eae0d320b5c6d502d6135a4c6c5810b0e263292ac5f10979493e25e924f096d494e095890aa4a31e043f04b29803e007406e4a8f85763d924bac153063924de5478975126d2a3e0938129151d25d6095897495fb1c9c39886c292ef049c4bb4af795ee2bf42648b2895ef13342658af6a49f053424344e989fa13a2926c423199d492e200860e9d6b1bcc3778eb4a49315841ff524782f605d4243524582a60c6a921c01d00f53bce6948eed082e3bca8afc56122bd3b7603f8486837306e468d84131a2906e6210841b1db9067609381628337066c0dc819ca06f1cb43939036a17f3fd485f83dea4833c2418e523f961e174c589523d8ba62bb291dc063044148e62e989d4a46f01243b547ab8ab6467c3d5858a9a3b347469584151a2d48d63458143109148ce02b8055063948c63d8880f1f0948be20e84231db948b600f80baa45701fc2444a73856229cc885476b80521daa914c42d00b2455a913c43501011dae03b876b10d148960b88372a447026405f5221943a27e41be89fea43f2454097521d82320b323b4c029084601248cf876900ed486e0f481aca43300bc25592178c823e2290ac27b233d484e02c840aa4231f3415c520f8c82041415c5169a2d20f8a906c9c1073a2412905c12f001e02c2904c10523b146d600d8258a1830f4c8da4fe38a6e4302239c26708e514b60ef8fe2858b14b416249af8a7626ba8d9c08b236546be29c91aea2db00b48b650ef805a43ba606c2e718193d6629c8f588df31ce437c494d85be25328fec49f23f9481e29d83dea3af14dc8eb4f4b85be3d2a366c3b10d99459e2ad9166a40b00b41f34c218a763082898c3ad2261442e131910a9f330eb47cc51ff84ca47fa1a7c2f3069d480e1c89064a24b08ac892436187120d82838c1e120e106ce0f681b2911f1b844474fe9879a3fa2444c3cd1111217e0fb885ea40300d479451a18a6e46828ffc08b0b5e09028fec53d08420f928fdc4d90895434e35190d2a3f3158c2b28736a3ef193c1758682a3eb091c8b851f3803e005c07b81a9017947c60308408a3df15ac20551ed80ba076a8f5c55b04250d3e7e48fbb0a8a0d3a8f4c653059d25de0958976a3cf479c094812714dd479e496812b12a924d61bb837b12691816302852ea3cb174c39c861aa3c7033c2fc8450a3c307cc3aa850ea3bf026412d51dd8e861b0a8edc1eb1f41476632082b6a3af1054822467f8c9e19fa8eacfd5025d474e2a782f50401)) (q (ReplayFast.packedGroup 6 0xd0c4d04995866e0cec4e949178682245a15bc10d056d264e2dc844a9323264450e837d13f126461c98379158925fe29d85370a7a3bea49dc67d0a52167a492d2cb13a616044e846458d563e221ddc48d093e36521dcc3b90996130458c43b99616131458843a58a4e14842cf434f93fe0d0450d42d58a4e14842ce42b39eae3c2a157d0d324764912155c699063109fe85481ac847b0aac5f9823d165608ec1d883a507660ed41d7834f18120bfc44d8b77124a09d413482af184a31245ee8a9305aa442c1dc83bb04fe09f43df87d105660ad408581090c8a190c4244925875e0aac5f9823b069e302417f83b1076630fc4d289a71472260a44dc27322290d3e1558bf3076a0ebc1a78ba3020a440416982f5189a190444d829f01f20aac5f9834f1746041488082d305ea3134320889b184a08f43978729039a074c5bb81ad031a24941ac8bdd2106312438486ef04ce2872492c23b07620ecc49d489b85562fcc13a826904e60abc6248bdd22b22dda155ca3d18ee302211ec991047a31dc5f9423d876a0ebc11e8b45221a2644612834f17460ec40e681d3076a09cc157892516ed08f64c8834f1746041411d81f507620ed41d78049004e25fc44d8993045631147c98b7705561d8c3e0910904be09a411e8bdc92ff08ec1da83af055e0a8431a8c45045626544bf8a3986f230924c8c23b07660ed46048a39147a2fcc17f82af132230fe11d822704522d149008c44855f09a41578c24947b21445e08ba302b62d148bb8c49187e309251ccc0907620ecc1da83af147228f41928992a453114c9145389805606340584c3f87620ecc5e28921178230fc6268f5917454e1e1c48ab0924b06b40c68924a70b156c2c55261a4c212842488ee4a7074aa438453818b5e176a9bfc03f1e514df60fb808b0ead4dee02183ea9f7f07d47df5379a18e21a29bbc4af21f54dd607e82a288f7041c24b863f08f54dce0f581b0a19b13bc86653718d2e12da9b7c34b1f41182e1da860b0e6d4db62b38406a68700c49a1536b907613da9b4d2a71ead1b8e1a491da89d70d147e6417b82f613ac24286e2a6cf05ec371c6e306e51fde0408b468a9b1fdc35943e98a9a0fa2795c5410cf911f62828507187a31045bc810d08fa3cac21e535789364d5a9b2c49f0936123c62184d918810f0685783c09e6700cc7995363893e311a275c17b09d54d8601c8c60a68f14f49a34f31802a3cc29afc03f04054d7601d80baa6b710f40c78819107a13da9acc1cf09754d5e2518bb2a6ab00b421e881307c51fbe3f78baa9e870bb47a153538a12141404985b308854d4629385ea82d310ec0b49340a69f1d2c9a6c6970d8504de00e8136a69731d401c8bbca69309ec151443d8a12141421e53418a0a4d029a3c493268d40fe81f83e4a68f0f9481f93458a0a141c31f8474a687026c010533f8a0a141c249863f267e21d29a0c6ed09e94cfe81f8474a67b20b4406443b8a1214142d6843aa23b1424283911c887b023421e533b831e13da99cc5050a0e041c23b5337887a05a67a2883881233ce4048824302d21d5a15bc647056d45862d6844080ef009403b50d98ab61fec8b08f1521b1113e069844ea66b417c28f9076a66700d402b807ca65f19bc33a8604a2830ecc34c87369cbb02948a0459780c64cba2c9c5970b2614ba72dce5b1cba1074668533180e222ea468c06f11a14cbe2b9840aa65b1a7c25e532b8ca60b2a994c06f120d433e0b290cf2109194632a86510e6d4c9e2b482228c9723a403789c28c93192c3248736a64b153c34250d183be4342991c1310266035a826c0d320994c8629f859ca63f1a54349852ea5531784954531d8e9e0d2c8ed50e783ce439a98dc69902a6491425d831d068e3c2298cc1e700de439e87380eaa62b165498a5317807e07fa98ac59901894c4e2fc80cf20954c462158ba8a61f19bc8ee530d8d2e12f2985c53d1086190481653098bf6033485253078ade1cda97dd1f90b39422e845831c80bb01742044ab387060e3c55943c383ce0f0a57dc73d15f5113e2fe844f25f60a0a54fc547153e17a2982c64d09014b9e2fc92e6a6073f34153404180820faa980c5c1088949060a990d31eae48ec92052ff8b2e164c06252fda132113c97dc7eb0f954b8e2b3842d0b414b5629f85270b6e1b042cf49c184da4512481c37d120526ce48289c1071226ca966c5850c3145b629b916ca1df14ec8774c0d8a7230327acc02b1eb100e60d58038a55b078c956517d85da45f2274c6db09d1498e31092628dab1a7436a507b8bfa41ea8fec02923f949163519244a47715cc91d44d38a0a134a609c1f91825303e1318c0ea1570eb48554311876a0c428f7c45923dd4b0e31092d4a56b4b8c1a1833d15b146a68d483e2a51700d4388423384661edc3f8527ba4f62422560cad715820dec4b6527b936a0dec4dd503593fe4b0c48e4a99a4f63d5a2b1c5630c1d225644a8a9909421234707483b90761ffa6c1c4971b0526b6569839112d10f6e29e802f095640d433640198c4e0062194c3291359006600c829308ce279494587270e6211ac949927509fa4b341ed924f15f115b62b6821ea4bb06342394bc793720d044e4461b8c364afa436c74103ca2f1c436505985760fba00cd05924ba4b9400c92b4a5f3158c97bc5450b414bd626184c91445) (ReplayFast.packedGroup 6 0x17e42e98fb6922f245c56c833b867629b203ec03118ba01f2a06c52b0a4617aaa05c01318b94f661359222a76f004c28f840a97e718341da8bf2a4fb0d149db927d06321c8c9ec540986964b927c6c0151f19501e01890ba8cf319e4338852ea80b48ec86954038c8214e437785af0cd621bc79c87cd10c53cf687d822d1e79500629e84a50dda1d8443a4bf997f2053425c467f8a821afc33f53a58d2e1b1a9c1ce0b1bed47b62fd918280c301848f653438b32165429740a5814a171412c52a9a552093c86a852ea60f02e405a85f0a4631934923900497f312dc869869b05990fee5fc83fa80cb15a42b3806500412bee36d87088f07078c038878315f543c691882148b2315a42a086bb1eaa19242e1852e8b1f0bbc87891928a231644288858e8ad715ac98343d787ae4e92954c3d725514cbe1eb9342a6470f5c9c1427f87ae09fa854c3d721514c561eb9314a5ff0f5c97f531f87ae4c7a83ec3d7264540de1eb907c9fff0f5c997459387ae164a7f9c3d7206d18161eb86049f830f5c7f945ff87ae17fa128c3d704a13c3e1eb8ffe9dfb0f5c7e0489387ae3bf2062c3d7018921761eb8f0e8be30f5c2f8402187ae0082297c3d70a5d1dce32a84db091102ce05986ed0ee61ddc425885d0cd6146c44953ff83a61cda548c49b152129a61db8a68856b0b7415a4b778e6a2dda86cc22721b12a4e32a8a92a0a314f482853fd806a080a987c693261d3c9e2138f2681af0f5c06b404d8a0a013291ac3ab2469187e0ee861e858b1a7416252af86ee4aba38ac1e70ef21dfc7d287f30abe1c541e250938e8e424a9fdc02d22214fe63f5907aa7ef033c87353f583ca0cf48c153f3819e4fa2858c1e7257d21fe858887ea7e30cfc2c19182a1a31cf486853ef83aa0a3a973c1e725cd4c6619e93188e171b6c38553ed83c601bc0b153eb8c6a167a303c607051d3a9e753848d09223742753cdd709423a9a9f4c73f21cd4ede3958725276e0dca9f3c129025624c29f2c5f9230546fe14282a0a0f306ac04d90788a2f145c8df53e3871e25c27dfc3d70dbe1b842c94ce399c6339c3238d229dcf15847df4ee3805226ba548c49f091e3b8a245c49b0932122c7734a75871229d2499c933071e0e344bc493395220e5449951838e82460a9f0c53f0bcd4f7e9ef8cfb083a3b029efc417082a34129eec53d07c94f6e3bf87f307794aee3a192baa7b307247d04e638846398a9ebc6990635444e0f292be9e7b3cf488953d3904221bc96b539d8ea6476a812c38920493ac63a6850e9157124477148a7891637d2452d39d093e123475843d7a7a622941eb88a6914b22ac45253d58e76439a768ced1091a3b125d1c1e300de2e8a9e9c4c11149448689083c29157132c45553d183c2059c0cb53cf8d3243aa9e6c62f054d4f2e34c83169e270d6415c8f131fc94f260b8836ea51b18bc2f34a69a51a29a29e3c5ad0bad4f1629d8868a7873dfc1f253c18a7609942eb8f6910d14efe39587230d8d4ae63a192b8a5434a847d053bd83ca0cf495f42158ac208529ddc72b0e11412e39e80cf0bf2160c82553b9861e088a9dbc1c71f414ed63c080eaa7670d2c7e643d78d2e0f5a22ec1cb051d06c606d845c82db05b409881b0a51b0e548414a69a1064a345344a8f868e2a3a9d8c6db090d138e39b84e308ad4ebe38286ff0e6d1b9626d86e4934f0ccc19089a6a75b16d42db87368807100c54cc6a315314eae3a186caa75304847ab53a78e621c9c36553a58cde19d42974b2b8e9e2caa9d1d3a31bc2127c6f753a38942128c76253a187362ae29cfc6970d460d42893c749224d4e76753848f1d594e6e6fe849b1bed4e66250849f1c314e5e2a782f90d094e562b78697081d3f8e0168fe2a18f3fa401690c6a727146c15c44bb8d2e12ea9c8cdf909463bba9c6d38d093e4e4417a84a11bb54e462508e16a71b0bcc17c938ca71f00bc1f1538d893e3ae28eec641057146e629b855b22d1220613791b890c70d644408242848300b404580af0ede1ddc79c88050482144c1f146f58e861c2439591dc8c2f1bd44318616918b231445cc07100ea22e2462c98700de23124bac6a312e946c621191b123414e2e26c92a6a6df0bd41778f6485670acc292530184d23cb296fc5451f754b6e270817ca5970a941538269051d4a0601a8078a19b01fc86651d9806a09a44f951b58b82137c22544578ca2121a04fc09f08ae111a88ac4df2601443631a85a4a21315a480fc5451e2d3c9e80f84531e4e004c00a9135081543fe229840aa19b193426c848688e311c438c90cca0c341840734f1f84c6176c78f8fe4979f148429586848a87150c5e75083a1fe4a349578942a0ff03fc24350658a7e18a42f35051894a4812108c7cd03ea190408287a90eae08448ec4fcb8a8a0b4c1024f9f8a56121a0ddc65305a103b6145822081cf039c0dd80ec81d3033c0744363819e41448f1416586f641940b283629dbb1b747e54c778e9e07bc7d04c4d8e9e4dba624c51f0a521a12622c21f043a149c8da4c3f8e9e476a612ced904ca3962371c74f0dc5302631785ec97e7036c5eec6511db9027612a809d25012e8e10580cd0bf6157c83f80ea856b19041ac82b496ef1cb43938b45a3f23e7a595c34916331a643654a9389b6120251ed2db25bd28e6293852b059e49c24cac9951512)))) (q (q (ReplayFast.packedGroup 6 0x112c00f8523090d3efe1048fbe8fab15c439b404d8faa0132890c1df2241185e39c8616a5ab00a49bc52418b5e4f02048c1f70121414e39e90528807100c86950cf8d4649027dac389219d16d62da92d48f5708ac3d542c782ea0b1a6ffc499293d2ab66ff939a953b45c47da432d955a2a741968adca93f127ca4f4dd7891a12846eb54d790ba0c62a6ac7570ff60f92a69c527003608824dec9dd068226f2a68cadf07362552a67c41b1d490ca64ee832913790b1e1638374a8c704740ed42c385860dc29d0c6411dcd26cea3182049207240c4d9839506f626da481c9111206241297fc2c106dd0b1e12782c706e529d653a8a5ea55f4abc9d05017a5fe1afc80b54cda5fe52b2713cdad05be389a07dc5970ace491420340ef81f603bc0ed5493a9261cdaa65c03f05da07fa62bc21f18ae0872a4cd31f29321bec39b54c98146111aa63c3f320f542ce32490b294270cc419f8a889237284c1ca891aa98b0cf44fe4985930a34141138e34930b08b41148cc2930726141938982a017082410f8fbf8476402a35cc74b0c4a1ae47df5405a80a25d2a61ce2d045633aaa60c1cf014e2172a5fc38512590de61bc8391128d1216242889492570de41c8892aa97b0dd40ba927506e152ee105904c9f173e2c281548d8a56523255cc9c31572290aa5cc3b103b548667608ed71d0248646f554b79a1233ec657921919bd52d61eb87088cf3153c33c82009c3b08ac70e54b384ca395a913c20103fe147c9134d519aa2098c6b5467d8a3e14a433e52d1893e485a8e1c343067a2b3255cc20b1541256e96889c28727170c12b438795720e4c4a1838712b53b9e1e78ee69aaf0ec41b391c29a9b366c651822b1a99351613382631aae323c1158d44a9633b0c68384231da9355e13382631aad52be203840918af147c62b4e379c6e341c1158ed49ca352bc13382611ca152be75082651c9552ae64c8cd304ca346a567cc991a36099c9ef494f92ea165c869439386f20e4c4a7499184be2644558838715b52ae61c8839d070a2ae2557d4ab159e0e1c55754ad8e8a1c22a55c39306f22af20aac69702a952a62598736a94f028412d54a58dc21b7c9a154a38a7e17aaa50c5451f1d527e6ff8e12a93b1cc439386c6a7534ea47b2549b8ace4cb2a4bc72b292d526698f86c2a92f171ca4251c383b6046493a51958ca240027eec6491fb9363600f80dc9b033c0410e42079b02081c0098017232a102a6c0c51f0a46470c2054c999b0232642118d8ca8f707fc100801328f5525680582229b0336046c3841d192d2fe60db8bf8a927426c34f852ea92314ac12d548f8076488aa46c5230bdd3cf63568f3c9b2b38546fd84231979125624a84ab1b29522e328948980fe400269ecd391a86124c69e54878d5635c26ffc4a1094612747754cb3996637e465d84171bfd32cea438423082a32caa43ccb1083a37c2a42c6a10d3a14baa41c5c10e6d3c6678c86c8a90314848ef46b78d6e1af439b54798b7614ba440c8810a423e3aa36cd7b28da35da937c16128f148be00c926ea05b520435886af1dad3bce01691689cc7398c76084191d79398e209841f1d8d396e816812e9a373bcc9178d15082a346a669ce5b2906398c6695483882a105c66b546fa63e1b129efd3df28de3af2a40cea30d563a7aa3fd3ad275e17ba95dd4770e564aeaa3ec097017551ee28f8222a77315c49dc547982be32ba95ed2bd19d10c4e104823b0ca60c4c9d6852ea4af025c92b54778cee51d63a18708a153088c854885d03b551ce39587230d895196a39946512a151ce1c9839112c951c60d481a303b54836906839107262442128c65902420942a37cec7084633f2a36c42319290b1e163852ea8d74c7c77e54698e021922a33c6490a5d51961ce8acea2d314dc8b45463802e49d2112d00b0449518604d80bea8bf45ac3648547263d3fde7fb82b0a8b3464c165814b28b1517612785c6a41700ac3c587752415516e08c8154a8b34f5c18d85650b39515e16982cc94af29c41938a56a8ab17c425c533da67a133aa29c82d099d49d632982cc9e3f189493a44e789ce4ffa1b6c36d04b51b6e2d78f1e82fb1b6c0be4fbf87623efc39b417982f205d40104325864a082c38a5451a2e24a9a93ec2bb24f9513e314853f25c5513625984db09ba1cdc03091eea897035c14740a584d20a14052544985a63f7a788c5351e2112262688488a88f49142425445806a27ca822c53d2089482616f9208a88712ac4218fd527b9510600f813aa87f033c2fc90a4a87b07ac81e523d940e48f4574543b8d2e1b2a813c42b09790f060f0837b0782409a915c651245550e698f86c6a86f018420540af801e0014057534d8e9a4d32a1ac103030204baa19c02d1f111eee13d91ff0f7643baa18c20b089d50be29485230b4150b62b087a8a857148c2cf542984e63f62a13c6ab2591509680d831ca84715143158275074a17aaa10d075052a406aa0fc5290d055076134813ea837007c12d44af883612baa0cc2d3027d489e0098220906b099441a514b9eb61fec3e68641241214f47ad8801065e452a899c0fd244d12be2579415226611e2a0bc5690b4150562578f84a82719ac28d8fc4a6170b7c985490f8b02161448754118a6e00bc1f3540f84ea2562556c33f155904de00981369f6f43648d04c5d819e) (q (ReplayFast.packedGroup 6 0x47c47e68635054e119c33c898301f6434c97a94c5130d19e6503898913fe286450a886d20a9180e2658a8888bb231c0378988881b1034301874d08ba1b247e6862f054e4a4c38385ec88bb103429f862b1f9a0a9c23594dd0bd510368f8860308ba1b241f486030e9a117436586970d2a1b2458c91f12a1a27cc85b854f26be19e41778fcd0026541c14f840d111e2b3c55789a9257911767e691f10c061d3409f94a11e524dfc2a29507002a3c7c31a82a729ba16840f89293263e15a422e825b207a3e2a8f8cfcd28ed44f64b480ab11e1437e8b985ec9e634b3c6ebc4c91e61357625a9488991b06ac06046038c063f346468d5d1bae45cc95a8fcd053e11b42f6846b04f6037c6a8828512b24bc4a80923c9baf180c7e6846b08ce375c43d8bc721aa434c59350d58b2e47c26ebc60308d632342368dd69e6313344ee4dd79f9a54044928acb12ba0e4474f4d5d81f2180a646c60308da1d4623585a48cdb046416646038cda3f34a8182a7053e1d44234860321ca18d427f8c8d10f62be47ab93a908ad3236a8092c68cdb53446468fcd241a375c060866d122e21ec9af803f22fa435479894d68cdb256489e931722fa5404169866d1ab9375e7e682a7191a1d1c84984690182437c387850d1bae245c43d8bc705f64da45934dd79f9a0a7c30195031aa20a1c5ee8dd6a1bf424c7e6829f0c061d1ca8189f3216e005c22b8dd710f62f1c9b78b269baf25647e690df257a375c4d64c8d991a48367e693cc991b32347e682a729a211a490689592532270a646cfcd054e53440608469256a0a7c6a89501050a3232a68cfcd29a1342e6da8d3704ca37b2509c4251a150c8e191899e8673284c566833914d5546627381daaa2f47e429754d3a90a0c6a8f8d245080e47c42b7831aa5db4514304828ea4fb18346a3432f865e26aa6a5c46d0181351e06d828e991b51949764c459a8e323411682271a95095e1a1832b155109561428c45053e49f412b94d304a95456a618ea8aa270f2c0e38ffa988b0a146225511a90a0c5aa87c5452035117690b874f18ee3e8422e82a2aa1b153c7c7550b8a6e14ec75b5509805200bc65652d1845638aa86fcd6d1d2e099c7554e51893e12846ef4d75a88e2f126b9ce4f199a08ac70d4d5d9ae235d46498d6d1aba1aac968466d8cda39dc1338ea3093e3a5a336d0df04ce19b26a3cd71192608ac6a34d519ca235446b95507a5721d0c33b93baa42f0a9ca83829ea1bf3a5c7518ce9205a485c738466da1be33dc755866d1d75412e03781e32095541e078828ea8a7200435594529cef3aec24f8eaa8cdb4b743208e768ccf19b428a8666a90f521c6ba4a51874a528a51cc337067a0cac528477fa0ea007451c45dd8efe3c322b8cf571e1612dc25c85710bb95416210841319d9540e1d783b5053d4cb6157821d2476087c0a8932caa035404212842112b23aa2a80ccf512b2107c675502f8ace168206ac0d5205d53fe08c82cea9a318d41535239a47227426ffcdff209e51de235938388d20a9a87ec0f329f537fe07e8dfe854306341504a6fa94a0dc2499c93329a229ba6ffc269006a26fc03c805500a637fc1a9835505d2422c1528e0b88d202026ffc03500f2014c4df808104d2471c8998afd051e2b1623482a4854300ac239429f853e11b415048ab8cee50aca3b48a79c1622ac24e88a69157382c4559382955b37fc5564941958a2b6c1bd8970921f43f4487894115bd43f687e890ea9fb035c30353e38066069c0d090ba9bef37dc5368931072a2a2a75fc49f091e3afa6fbcdf715b60e6c4a94df7871a4f8a6c2cdf71b0a064469c4df7832606346fb53c1839e4f02a7dc03129f33e3405f54978e62525aa31c2cf13ca47a2821c02f2085046608c9462a9c311b4a7085ec9c7f044c09d4e279c4e38fa58cc74d16311b0e1aa834d0e9a1a6436146c58e661ca436254f7930e28442c18a0e934f0cdc4d354b9866e52e2a7ac5590c8244ea222d4830889139e2738bdca9730cf453651c3823a0464a5c82ca924b24948e145c19ffe2bf22dec5bd0b821b041d254f38e861b124afca7b024e257aa78c0352012417c2a786c8a9df279432454838b7a520a23fc47f097502ce25480b28907136424154ed8dfa50aaa75c79327d9455628f91549d5f53ac75484131d5d53ae20c841f1d4953a6a6e93e0a9cf4c7c95c49fda9ba528a48dc91b13f944d62299135242553963a686c2a9c74d9c72e54e180324ebaa6dd0011129523e2da94a2a29712ac8a544dd89ba121a12ec36704ba0b42125c24b291d260ea6d8982a9bf26d44dd837d13a9537629385210b41536e19e832b13dd526637790a0a8571cac39186c2a417063490552f3831a4e6a7c3d04b118d25ee294942a92f33e1c97949558e865262487c94912f20df44aa490d921e25ec2c3890ca387270c575858315d12f1e8e18bc6a9b325b42c1896ea93f2c444e68583161d4d4628f9350a91f086429754439eae4a9ca02500f802e403aa1ad0031582160c93d54038e764fda843c537210e0f929e0c1c90359452e16f914aa7630b74a01492b8dae4ec2489c913071624aa917c46d245d4e6e0179442a61700aca1a50558e8241528dbc4ab261520d601688348dbf00fc8db42c38dbe0b0a041c26f01052206137948e8cff09bc44042eb85d619fa9bcc4d90a42) (ReplayFast.packedGroup 6 0x35ea787ce5f011636226e1c02d19152fe68698bf89a9314dc1ef4d47a5f649d265ccda705be389262ec2dd05ce368a619c4690bd9269e4d3917a956b4d441114a9f8c5e29c613a85ec934f18bc4d3827506960a9a532cc950456352252fc5b30489276e6e1925a934f269c13a93cc934f269c4ed870723c1269e13a862f153e276a45bc8b7134d182e0ea86d487af0f5c98f860a8ce319c49a147d5843e15b47e887d494a301bc1e049dd8bc251aa4edc62f0595275e315945e92af255c1c08ab493672bfc05349938e7231724a1d12318650976050825c923f10ac89a490b84c64ec2372c5b70dc911fe3a6943a829b053423f404d805e013247dc64f28b1084616f821087f70f3c1fd48f9a1e626ca2fbc743296917d62fa85f70f510afe15f948506363f049f746b38cae064c0c88d348d0f2f142dd925886ff0e5c489837f1285195e6e78e9d031e35aa08ac1150d0e195c164468983da09fa1bcc37920690c665058318859709d420682ca892b39744c942cb84ea17b4385874714a20b2c18f917b05a64d44a0684110b92117c52f83af22e603042a582e91e1e256494585eb0c12005c01193ad08ae1a2444a890b227a125448f806f11f6057447c86b30d5634fa48fcca51942338c3228c969217262c48f8a251192289c0378583197112564eb890b117e276c4ee80cf0bf243421e5c4950e6d0b2e8bd827526a217b4a0682fb0a963c3c00b82a7228a18249a885ed075e1d24a8983cb0376072c16582a294bf09d415342cb86264bb208ec2cd059604747fd49e79226297ca5f89e68e171d1c27e870a932745d44c9860d1a8e006c11142d785ae4a3a4efc7252561239e21b845f081d238e01f8f50916f132c26089de915f492c25b43c191ce22bc471837b116d070627783c082df1d041e293190fe20704a7540a782de029a49aca65126a29c2894c0170a53441c2949128a487005c92150bf8a6e42fa97dc3b105914abe02c842b23dd30ce619932ea11b078c84652a3a9364c34990517d8df61c0497d51718026402283ed07d15fd3b4624088949d7f3afc7684d8d956e3d446c6813c952319445485083816a02e40104fed94c229ac1bd892e863b129c2528f4c822345f47f6811106392bfe0e881cb03592af622d8436849b45c4126844a95031ce4984436b86120c2c1b593ff03b521fe540887f2546259243fc39b07022af2359c73d0b0621fc3594a7595fe0e6c4b14a6994ea420c53492ae94eb29a453a9082843b08747a3902a80cb0dbc0e78064a65b4eb49748736a60729b44a9838115614bd67f28d5a928b0ddc4a252f185360d5254eca9d1e114b8608c81baa5832b2c1c6895ca29f1c1c8a7524d847a108420f8b52a45b14fc817522187660a2c18681a7834e06840ed520d92ea3b7c7ab51f1802a5102372c6ff0caa1b922b2c565275d2a4680984db29522a425a4c42108262d228e1cf5715f1402e04592d49f17253c57c46578cae425a1b5c1db06d653fa6cbc18d1b2d3d0ea028af895bf49f41524ac7a8960a92548c651200d122e2458a9095675214a1249c595662b7c1bb8ac691d7271403788ea9df31c947a14eeba2e24a9c7c54a9195223bac2468ef89f170dc41b78655248d3d0e395873129253b7e95391711e112a5e95391f51e11140e8b8850294833b7c6ff49b7948226dc1058a969deb470c1664edf8536020275dc3451bfd360e93e8f0b03612f16a288bc4823f054c3519519023d28ae51585d682fb082411d821f043a36047df801b003a05f268ecd1d1dea3b7c20e8eee9a7b493472b436d81420db224ac5c306d2506c0dd432d9a7a12546c18d8a86530cb4194437986f24b044a944f393aa242427989cc9cab16bc2d68e549d6b0a7c313828e85af0b5c17282d91b890b5e6f782d71d093ace0178029195d39de13082b080cb09341b781d100c9370e00b922c865f0cbc4e94d878c9e4f2a6b9cd731942107c64b4d73884210946c3491ba8ca246a06ec01d01ba046260bceb51d761bc47594b5b921202ac45e4add96822d6c3778b56955f00b460b4a3984ce248e0c6892294573da41f14a0b83aa53024ecce5304ca3b0a4e3c03f1e85264616e82e71b851f8e4c892208a2f0f8c28b91688e9718bc31a87e301f60a543a5932d138e2be23a5c74b274e3fac8a0900a938f1f8c31a80fb086e26f614a923a8fc726f4505874b0c6a4e9c7f5914101f60a743f18469099226a24deca0b0c6a18444ec8635137a1d2c365869708d2271c26089c4941718d43088469141611a407d829d052a21ec5e382af164d282e4de92cf13b303eca8a89d9141612846ed92e11959282e07d89bd2a2a276424f826904e63f246b98c451cee490467c49d984be26f413495151ae6542c1ef87ff10ae31944e4ccf71c5e08ac75b49bd937a3aa42128cea937b107c2108cf4937325a4569837b157d269e4ec84c513b90d0e4de833d06862b724ccc6510901260e3248f2a911f5414a678cea90db00ec8044339867226e44cf8335139119e651c89a71331103601f871081f7103407d86790d9247c41f44679a3e2282a206c88f10da03ec2068fcd054e28ac58c8467130619e2515c88f1417103492f49ff8b0a28aa447c46b260621b607d846908da10344628fcd10da2c648b589830d2e33d4675841f141a1304505486d881a11a492f40fb881a))) (q (q (ReplayFast.packedGroup 6 0xa9c29091db03d63a1417d8f03033e477c85d8e4919ce098c22e47e3814a1f8c17d4c8da02a1d2a3f1c495014a3a140608c8d11024e7438793c90fc5125613a80a5081a0bea052c0a5092a3a4c6028e8f08da09d4a474e8f814a246c74744959d1e3a14052932b19ce09e46b491891d12108c29b82711c92098404591a301be12528d1ce891ad24cac96a8ce6a313503c0524e8fa2f602968d18ce726d202947ef84211d1102969b48e8f1d2a029496f8e930a66468c673802910d21ffc79691891d0a097c1348d690ee23922052c0a51d093a3e7ef8e88814b488c6e693692346339c74a8d6904ce06349bf8e890a761354434800b011a022c3fd8e8f1c923c5413480a5027e42d47148e93272b09ec11591eaa6ff4da47ef537384d225629b4c2f31b9a468c0ae8ce6a6bb136472e522381f209cc01d91a319ce3a1474a845d04c6488c724445d84e611728d1ce95180a00d474291a304be098c13382031e5a39246b485210132477c079935d02e24cbc0d490baa65f4dcc6ff51a39d2a44cc74985331d0a1e44744932f1f0209a41398e491ad200b43b887ff01fa468c9b4532f9d2a00d4997827326df03cca7c53699b9a1284a08535f882210545d48e8aa65f0bcc6e680351d0a35a40c687911d1244cc7498c05265e080c48e852127824d7c9b4825b294e03bc7c65369a87a37fa9afc5331c92022c26a8411209d4cbe742818d04d239242508834a657413c07e89a68ee3022c3de877110ae44ac0588389270139a62d785ad1cd13bbe7778d2b083e345a777c421084a3bba3f3cf0912e91efe78093268747442c1ac87bf0fce0e8a6e1c3e310d2370a990c02f005a350a830d06121614a4616b899193224a446ef5307a60e4f0298ac21705a14c2639293baa5f71c0c37e867723f2167a563c269158d4bb638186fd0c92545a768d24f1da14b3e03888bca5830c245714cd399a6153ca33529fa1e606c294ac70f0e1a334c2a780c4a51f2c3c5808b1111e2412c4e64b158a0e141458a5275a8960a8a41dc83b07cd49a6888909f2701164e2c9942aa4b740042454ef581fa03ea1b5c36b1de90c1e291851f060d18863a285410df6177c31094692a2d48e607e80351751486ea2280faa41f18a4a514155a28205528e1c4db17b9453e06693b4a1ff11b40404e5b8c82041472d4783819a17ec3c14f8ba1aa434a089cf8b02260d2c23592ce82270ebc01f81ef027603c40894fed807e07bc1d78e3e9f1700fc0f783af01e2044c09d834b1bad3d2e21485a49e8710a48ab4e3d862e193c2974d83a97226ec19989a09a9b4c54a3a4d1b8b5e090a4c1cf5513051f3ea4e926889ab00b426a90948bab14e43e787d10f9a215c28e886f0baa34662bb86649933020407d49ed8ace10a487f49d989fe4392323c73706164caa15bc6f30bb5083e32382b7041e1e924c7d4471789254616f920e850b0a1412a90b484e309c483789c108da246a491c62913f9246e13a84950c5e0a9c1a5914f23c1241e2108906892b09d43178494920f104c68c4495892a4f341a582ca8fab0c3c10f44958bda4d4423793cd068a0a8c38584951382360a280d0df01810d9e1bc929883d348e44c4401980320276233846b05d23e2a00cc01901f22bfc4f481e906a60a5c04e83c9243605cc81e81b508da11ac28087d512b2497c1b38f308b2f52cc76a43939c3a395a1b3c9d91a9a48f471b417d84ca299200cc9e903e211ac1b38345052e1d5407c80f10b2e00647f6870b224e05f45ee839326f622544e689511a9a285a2cbc36701f20a5c1a2846b13d211b462b8597247a249455c8e3c8b2f11ac9bd846d0b2e4a646b982671b2a06344838eed084234a22cbc46b24bd0d9e23581f106a603c41b380190e8e1c2c5ee91c286cf27a407c835305fa11ac233846d26f60ba448d836712ea52bc64c8cb31a3634744c793de86cf46fc2cb8367193232cc68d8d1d12464f7a48dc91b247a37b476a8ed91e963a0a4f4c46b05360a4c1748f4306a516065128581144d279e2d689fe86131334588409da78202749e090dc81430c2405081da923327a426189ec92272c842e98b1c86ff244c1bf891913cd399e046808b1ccd49662d294dd0a7e4b0ca74931f275d246e4fb891b20731b747f6c7470e111a1636493ab0d09254694c8ae2928b3fb44a8838d1289102617f89a4880f102481c840692c34b0453b490d811a4582483c90d120e258c2c18960a49716bc4ff49238dde248a4e0c54b138134f64bf85330a723bba4eccd4d13b1334e28f941e86cf0d9c9ef49d9a96251b41328d3d13b119b6009949486cf334c1308c98814302841b3949129fd046608c866ca2eb0b7c76b513592fe44d477785391dd944d629985351de13da669682e7197928e651c8dfa92a34a7c4a84f519e6a3d4251cc2e71de127fe29c85db1ed23d6a4c7c6ef147119b633689e51a8d26364c794f7131a27fa270c4e1299127d68d68ed6923327d41c08918a1e741a4147927d2529387670e8cce8ec314f43b050d19daa38541738efa86ff0dfc4f346638a6a198a81ac6c10b493d46161852e816714e4059498f931e26344c34ab7820a4e82331c6ab0cc509760ed811904b904d69f1813483434e5455b81a100c139ae7628e7b05be3782710c4e5088d35366a28e2104c23532710ce6b1c4208ac66c4a6594ca) (ReplayFast.packedGroup 6 0x97c13985af0a660d646a18ff1004a022c3e087bd0f86203c2138e03079e012c2ac937721f61d7c3d387b39c1e12b407f863920011d4e2a585ea848344cc70b8bbf006a3f4c70c875301fa09049fe895905460a9c29085231bfa09ec8278411085643f47018d4321de1fec3fe8f390eb21d748ff8dc120620a146d78f85282a459c2568e0f1bbe0f1ca444241a266385c01a8fd31c3214cc12f826904e637bc6e08d4304821ecc75a8ef9a6421eb2120c2731a8609a46e08def04be44cc70b80351fa638642998431085637f47019321048243ba3d9c0351ec6016470191331c2e105475a4753806a3f4c70c91331c2e14cc30890ff08223be46fe8d3d27fa14843a98dc1050a36bc2ad87b31bbe08a48b493852642213c33f8f1504f63d023d9c46d1f1a096414c8dfe8ea700d47e98e192266385c299861121fe104477c8dfd1a7a3e047ae80030ea6377c7a682e904c60294632835910aa3ce468d47539eba00d47e98e192266385c299861121fe104477c8dfd1e2e34f4236831f1bde098c63288551e721ecc13d829f0ea6476c7d94f5d806a3f4c70c91331c2e14cc30890ff08223be46fe85af1e7728ac1318dee9e2f16bc6a1932104ca28aa77cc43121fd3ad69bd8dfc9a7b097c13482731b824c842d78a2a986f09e46a1485f807609cc07c94611c123e4c70b82791c3234f46fe8def186e18449b78cbf084616b47c98e1704e600a442f8a2b04f6098c33f8dc0986f37bc01d827301f251847048f931c2e09e470c8dfd054609ec61b842310bd30de13980f9054e0f1c5df8cbf1f66501c0d191e090bf4f143fd875b1e7236bc1428dc104c6217a3adc7fb1e2a00a42ad8049045646e4308934904251676025875b21f5159629f92630b3a15948aa407b80f630dc029805528e13a6e104823b2246016c02f947086273d94189924480bb41a493e805d21e539c61ac8cda93b707e48a845258a4a0c5a44dc27313b650a417982731136067c0d2940701f538ae80d83a52a2112be7388ce91c563a6c2578e9891370ed41d7889a9d473a748ed939d0e4e49d274eceb5054d305e60b8ea31d3a1bb47504e939fbe470417480a49d1708ac79d91249d1300b48624e85832239262538d79805e04bc7ea83e68c43151c310917c9aa713449534ac1a3be529c0d6411582e204541b74a639dca3bc424b8dfa8ac70a242b14a3f8a7a19aa392c30f0e4a0a5c1a946539af235fc6bd8d5f29ea354a1b5c65306d525569d38954934716bc7bd8c64928f0eac1d389ee9283250492988fe9283049c4d148ab8a8a505a3eac6950d420d42392c72b0e4a3efc3ea430b8e4a0c2c6a344c79f46414a1bdc20b147d0de62638a6315820d4c742837b06f239244a0894711563a2455d48ab8cee22aa560ca63098e251c1a390031d260dec2658abe94c73a2c26389471c9225041bc8e8506f63a2455d89b90bca1784a7349b98cee353495d44c7898e22d44dc846b0deb13244ae44c792a63be456086f52006131c0f38341286a460a37ac0df128e39244a083790dea17942f0891b29cd1bd606f86f51c9225044a3927b14c6541a37ace491282251c33b83790dea1d0c33b85e50bc2246ca374ef9928e39244a083790bc63c5c4b786771df21bd278bc37912a61cfc14a892724f6033498c4ef98cee5332531c9530aea0c7c77c8ac1230a259c22f8a629df3254c18f8e4912820de480b90030e7e01bc9fb84cd1d2b259c22f895c846701d40f287410b0a08cc8484a639d122572263c5f912ce117c4ae84c71371251e9818a63128e0ddc4984a6386f60e345314e939d0a3a2e80184cb13713a16724894112a62ac41c08a6d0cee0de47448acb11573a1413a88aa9d1313244dc4e8584ea353273cc84d08d6119c4ae905512cd3926724929d12a539261ca93869c533be425b4dcd895641126b4c4ab08224112673c2f30271301614980fa949f063448e453184e603ea24ac27501f511763a585a4864703f42168ba8842b015c7ae415b868e0aaa052c0a51cf2117410a8f8119ce4c5c0ad8dcc842b08541398d68842b3a1424a8ce7042a037c22e90571d2600d412f91791fbe417c74a8e890a6200b49af83228f5b0f8c120c7710ffd085622e849519ce415c749803504be029473c821504523f7c7148e89266a015c134827b1ec639242088240842b117424a8ce720ae3a4c01a8fdf20be3a24298802d0f5a3d8c10a80590ffa293c74547ad88ba3f7c744802d092a339c8bc8e9520be14c412f8e8508220c8e60283e2842b1d743d6845d1fbe3a2482b8e93006a029473c8f6300ae01647148e8b082a085419190f89d1f03fc09e449584d212523f1d17120e91256724802504be3a1413a8e950fc63a2429d87710ffe46841f18e930a8a18d424a47e39fbe117622e8ce7014a058473c46b18a8a40ba162c5671e2d092e0fe81fb04920b1412544958822105c2d085671d15117607e84951d2611746b480a51cf226fc0408e290ab608a42188e890d623f8a24ac45d1ad2125474a8e8504ce1f8c900854525c63a2c2198e890a7600b48778c058ffe1dc41348e488fc711b4308845d1ad2029473c87e30aa215147448e93005a26fc0408e29082208a48dc47e38c6a029401a8203053a11b43648035014a39e403c89bf1f7a21ea22ec0f904e603043f1803b092a3a540528c051f1e)) (q (ReplayFast.packedGroup 6 0x7bc28f822f03ee098c2d78ba1173a37846e28b9f079a190487e8caf1d6650046f493a311121fec40087a90ab615646d38de31ea6016c7859471068a212c2aa86410a7219ac88786eb0dd21a9c2be88470f2e1fb40cd83bf120908be12f82f3046208bc87e8ca8845f0bd4179820f05d236c432081f91b6a1bbc12f89591b6e08c47c7851f294207bc29c82d3005208bca00827b1b760c0c07c829686070f3429c85cd23421fec40087a91096346214bc42317221eac6d08f5300b651c4060422f85e6097c4ac8db7005208c4a5081ef08460bd41078539045e08ac14b80df054618448dc4297809208ac211876a84631724685826304ce34c2117c2f31b420a7c1a28c5683df37ac1318dbc82fb33ec1318cd0823332f46728d2d27363452089c46b018b21840628c7701e23fb408c811314560a5c062846701f203f414d8a6513fa4d3448c4119853604fa089c11314560a5c1d781ef018a1d3c236846701e20d2408c831f01f203f414d8959027e41bc85a9317244e44d41188303072608bc507817d14fd0e4e504817d14f10c0e4f8817d14a508c64f18a2f02fb08c4181817d1a8a0e4a181d0d11c6e08ac7b442319302389a117c14301a6082ca188f9907a21f1c3e587b70fb21fac118822f060a0c0c348907b0af21c4c32181f921f642ac40485ad108926060be8d451c3a387a089c9c3022628ac14b846701f203f414d8a65130227f64ac813f20de27f2532c959027e07fc10080130a3e102c9ef8d1d05ce32ca515c29b23a527f685a81ff04024edca55486193fa031688680c510c228ac55c80f901fa299255cc29b24bd28ae6eb80c5818a21862368924818b2ae407c80fd221a119c14b829b018a2b8450389c314862bac8298a2b10c1031655c80f9221a119c14b829b0c3221847d28ae1018a281c5218d9b2146426255cc46d15ed299603a8ca114ca34a4682875b04c2335a532c2671a0928ae7d2904d213208240bec26302f927f61a58c7682030b4c09c40e58286082c066806f01ca1df43bc87d91f4a0c1438e8282808f022c29d83cd0b5e06140c08025135e1acc43492d50e721fec0708f3923fe17ec30e886b038a0404023937c84d709ac0d181a91fae3dba135c0f522463dba061c09904d6030a4edc0f9113526f617381050c823c4a48ac2e91e1123ee20991ce89cf074c27345bf87a6276a2b1c5bf0ac5217e29d93c68f67079484845e981b64a7a0e4c1c90bd11dfe3a38afa86171cc4185476388561eca076d1d32435016e02d80ec82eb05d497f40a381463882216c42d24711d6e23689c0809b12ac02645178a66145a3a4c77f1e8d1c462a088fa8d6714ec515466d876252f2273c1c709cd195e31592a2849b3cd412645e983aa35722dac46d13823cd41f785e88a0309d461942258d66195c6b7818d1bb10316112808104ea18bc4fe89c30bda281c11285011f9a03148b9895d1fde29941c2906f05d227042da40c584ea18bc2f6874926a20ebc2a5906f0e2203141a2866c881b0a445214225853611b42f68297075e4b94a47874926a2152c837928b0e2210340629409068a004c11289251572331c0ae8daa8a03097c28045b587de2aea081c103122a4c2a20ec41d0e821cec58f441d95ae1ce456d42b79fd64e9c2e34241a2361364295809f090e47cc03f420f8ec6090465f820f02c2217c6ef420f8b6a38646a1820f04ce37ba107c241197e350c0b089bd0eb6385c09f8f4d048232fc2da8e191a8605846ef89bd0eb6385c09f82e91e52005469e8dc1041e16a42d6825b1c124d9c225420f9c0636bc1208cbf186e1d8c6fe84210b6a386429d8d4307c620140b08ddf137a1d6c70b813f05d202941698f29002a34f46e087ff10ae1ddc3fd87cd100607d41e6841d135e0adc3738e1303d2083c707806f227e38242e291fa8eb71d8c6fe8241197e108461b85b51c3214ec1f189bd1c0636bc115875b01be1e9a4dec7631bfa090465f84210b6a386429d825f04d209cc4de8dc09c071d8c6fe8241197e10842da8e190a760a146e08e0304be09cc4dec9bd1a85380e1428dc104821d8c07d885f1a7b16d470c87631bfa090465f84210a76350c13289bc986f1d8c6fe8029048232fa5dfc03b01f209cca3049bd9df237ba142c2690509212689d80910d9e21223dec0f50a011ece22992128f4f108c29b87bc8b6b30dc120827501f61d8c6fe8241197e16d470b91a1100a1ddc014831f22f63d3448d827101be1e9a2dac24104ea10745df85b48f4f39dc6e045b5a94616d407d47638ec610bc5e487638ec61e4465f47638ec6503c70c476392b2385c47e8d430ec605846ef47638a66009418f855100863f7c1348e9305a63d346e081f906b2022c88585af0f821f0c407918f1c060f3c025855921f61d8c3d390c10f651ef63b5800b25a9107620e8dc1137a1ef46a149bd8c5e38641208cbf202a37f4308924108463ad23dec62f1c3210746e085af202a37f429d8241197e00a43088f931c2e108c79d441da02a37f41208cbf0c6a385c2118029083a18441348285237236ba20eceb50c5e38641208cbf0c2208b411585331bbe36bc7a08269137a3704701841d1a7a37f402187bd26f53d066ef862f1c32090465f861112b20a146fe8dc10846490442f8d429e2f0a746ff4eb58c6a385a3dec1f71fa625647498e191bde) (ReplayFast.packedGroup 6 0xa5e210826a810718d420882f505e6083c00182e91b96190416980830d4a0d2c6ff8cbd04d610bc6fd426ba7324b72041c2f30006020c8998cbc8107000c1798545203636b42cf85671c0201442a9841105ea083c1748dcb0c820b4c2178dfb273247f496e87fb009f1d648a9400385ea0bcc10782d3009e1bbc14b80830006127c003416b81fa3d7c48f40078a7219ac8198fe880070bcc17480071a66020c17a820f009e000c0b58d3080070ba4180800281074054001804f01060bd4179820f05d20b4c13583019cba4d9c1348ff8852f001c17a82f3041e013c37780830a720ba428d86411a66176c42d8803052e3fa4180429785ea0bcc10782e90c820a5c180d0151b8d0a5e17a82f3093e083a001c00705ea0bcc107804f0dde020c29c82e9202a000c28d86410bb634cc6e3885b005a200c24f887480070bcc003901505ea083c02786ef010614e416980030cd621dc439880310ae176c2d68d3b1fd237ca001c2f30b92001c80a82f5041e013c377800309da12940da870f1b0a25c2001c2f3202a0bd41078003093e37ca001c2f3000e405417a820f0006127c69c400385e6405404182f5041e14e402786ef0b5a176c42a82e91e4211340018ebb01fa0a5c9fe900d1efa0c046e38da91be207e40574301805a26bc2088080852f0bcc80a804f01060bd410782e905a609a424f826b9b8e07bc6db400385e6001c80a808305ea083c02782e9063e000c24f8dc680070b4c29c86ef0b5a176c42c884b0cca1a9442d880307a207e40f78f790aa6000c142819b04d6329c2ad8cba84d709ac8d0855b1b5109ae9c68df8833715149f540038dde14e46db80031b860a5c20890ac800f23f47c9800682d7127c4854007833613b45df803b05ea0bcc107804f0dde020c29c82e905a6001c14b8003270207bc42d8b951b8e200c8d0826b1955000e5c98db11b72000c6db400780760ba41378fa924ae2874290900523bd000e1e6864103f21bbc29c85ad184217547bc885510b215542ab8f45109619ac33284930d5215f42bb857b0a2e000c0028007088247741d5835b24d605aa0f7c6ef0a7216bc9c088551e721f340f742979b9238146de83590db507be320886283370bd4179804f01061724387820f0dde09cc50e4109807609cc82d404f85e6013c0848bbf1bc9042e13785c529c6477a084c04f04e60bcc0848caf009e00ec08589591e5237842118dea8217042402782f505e6083c1748dc50c8207e404185ad07a232bc01d853912b23ca46f08deb1d664f1435989af0ff6184437387a90af207a2084c04f01fa3e341398f6c809f013c82782f31a6e04246f0802d009e0bd410782e91b8a19041698411086a37ac9d1864482131e44027c2f3009e03be80a8de0815f0f3ca16404f85e634dc0778db5195e009417a820f05d23714320808305a65004057835f06ba022c29c8b9d1742108496a80e301c2022c29c83cd0b5e009432081f910d226bc26a86b30ff61bac0cb85f51e721e5c8ff8fa50eca211c844855f009e0c02077c2f31a6e32bc01282f5041e0ba46e28641010614e4169823701de4dcc6f09401015e09a47fc8de50b5a023408480df01c622e44d78fb509a9042621092d481df0bcc1ab80af26e63782057c2f31a6e32bc01282f5041e0ba46e28641173a2e8404182d307ba500405793a31fd102be3fd88050f9a1ddc15c800f021202bc085909501c2038c3cc408385ea0bcc107853905d20b4c12f819b01de37140fc864126e637841e680831bd648042a28caf0c6a4e8c8fe842125ba1fec40086a51096167c33585530b9e1ea2041c2f301de0bd410782e91b8a19040fc8b9f0336097c16981ef195e4ff429082970106477a14bc2f301de0b4c17a820f03360ba46e281f90c8207bc65793731bc214e469b802d052e0f8c20880c59bfe0314040429785e603bc16982f5041e066c1748dc503f219041428da70ab64dcc6f083cd0a721fec40087a91096173c9d18a3e83df0a146d3855b26e637840148423045607bc2e991b881df066c12f82f505e6083c17482d304ce2564a81828501de36a469c8dc70cfe52847c7864104f637e4290852323be0d5c9b380831962467c3d787d10572469c07f84871be903be0cd828504be540c13382f505e6083c17480ef0c8234cc6d1867f29423e3c13d8dc90a42477c0418cab233e1ec440191a081df066c142825f2a060bd4179820f0dde099c29c82e905a603bc6998da30cfe52847c781f504f6372429091df010632ac21183030f5504363359033111103be17a82f3041e127c17980ef05ea083c377853905a619ac43b880323f903be133819b04be0bcc077810d24025284645410daa060bcc65d8d3f01e63e347c88083233103be0cd828504be256417a82f3041e1bbc13382e905a604346458d2f006a4ff42ad85210a4603bc117c0fd1f1903be12f950304b64d9c117832d248e120424385f101de403a117c3cd04be14e4335886f10ee458c401800510e904361e6819b050a097ca81895905ea0bcc10786ef0a720ba41698f8f01321484291825b06ae4d9c0418ca70ab6043411785ad177e32d2117c3cd20fe304a086c20f25b232dc335810d22c621ba041c2f301e6020c0b8932f0352501a0f7c42300520c0c8b4419b85e608c4054825f05ea083c29c82e905a60c7c4ac94a11f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x63409787871e721f349c98ff0855b04141568e611ab600bc7f4818d23a90ab6082825f06b20ab45c58d8b005e0d6c097817f032237fc6cc80fd078e3e3480792db21750d6e29d87870f123ce44008d1b07ca0214209891f1b1d0ab6082802b031a442c864812e854335fc7628ed91cb200ac7f4808b079a1fec40287570eee011433482b08363061c0fe825f04e2000c17482f505e60b4c07e8f9104d206c415680a503f204141508d7f1d8a3b6472c802b1fd2022c1e687fb0eae011494042a1820a0d6c1c38e610542362a1c3ce69005e14ec43a87fb100a1ffc79c878d10ae04bc2ed818d07124bd46c9435b9cde367c77b835924161f047f242ad830e09a40fe8f9104be09c400182e905a60ab41ad853d070e04141c986ef077e0d644de91dd1b221f4c0c6878b10850efe6ac818d1cce3a221c9c641005e03c42088a40870f14f41c986ef070e279c72243939d1a359c046818d1d110e1e377924a86b70d6c6b08e871c8600ac0c685390dde49a21adc641063a397c6aa85390dde482c8b2431d921626f477042ad81fa00d41568d771d8639ec729802b0a723954082864101160c061d589bf1d7a3b9c71942ad80ce0f340178f5b0ff620144008f450eee212c12c8e831abe39fc7208e5513fe444421f913f030a3f847c1925106c1096607e8105225e44cc03c8d7b1cae01149be41e98a7a04143208f6683634e8c25184a1014a39846c582a11de1061e87e81871bfe0f1c1a583af055a00d4101852104e20bd4900800305d20b4c0d880fd1f1a096412d808121760a641ab8171224e10444ac831d03d25364180839d164107a60f48b5b06b50c062c194d9073a2c7a0d8d04f1bfe0d2c75d900d08d200d407e807900aa403c151944b0e62409c1dc41879bfe0d2c01a82030a46256475d900d05ea0bcc827818708d203f403c8055201e0a8c93e944b0e62409ca6d8a1f144a262c513904b1191061e6ff83c706960ebc1d582ad006a080c290806700060ba418080fd1f1a096412d81b121760a640b8891d030e262450a8a191f0e286a156c2ad12b20bd417993a3142d0ab64ac8ebb201a480401a827100060ba417a82f305a637fc1a583ab055a0d9e07e8366855b4e8c1c39135005e0f94400884b0ff61d641568393243238d476384c51f090ab601783e50ff61d640528ed71c723b64764855b1f0a131415643ab806a0e7e02c8f70855b07e41f287fb079a421c2e685d315521ea459082ad224e2b0a1c9c02f0d5644bc5e986671d0614642e99086870f44d47618e331d823b1473d81f50ab61aac320912f10de21c43ae85890b9a22a43d4436788222ea4731435b9ace36246cf8641284d0c7689a831d04ce35946ce86ef12990c766cd8eed1df64bcc748427184ea09542a5800305d20bd4179891b08da1d6c91785b5281e3f4c13c91772a06044c0099217277253840da8c9f063a09c46848cfb192a337c4338d02863b33446478cdb1996219c66a4271923a0e1c13086e7192e32448db8ca480cb05d4032426b920601cc1e0425582ba000a078c76127b9006699488b28007006400182710a963f4c13a801306960a7c1a3891b0c5e03c49178ab5051d09162a5821f84ea04362dc91428007405417a82f3041e000c1748dcb0c8200641a58dff197a020c35282d31bf63654135401984aa23f412a827304aa00ec101851f021a0bcc00182f51776020c1ad801928c2381c6fd8d95048a02a41078e1505d2372c65e8ded005214d41f187fb0ffa3ce478a831d0eba0bf410f8dad04563c448dc919f0d52423210fc285043e36fc13d83590126297a122c10d05ea0bcc0018bbb01060d6c00c8255041e385429a8cbd1bda0ba46e58f9111fa2efc28f8dfb1b2a381c0148367045636b41428dbf06b2024c2d983e30ff63ce418e824505fa09ec10f43678d56230212ad015000604341798d4105ea083c0418e150a6a0d6c65e8dfb1b2a0d9c1c9826904aa36b42ad822b1b863bcc3fd86111e2a4854151439385e604341ad8083000636546fd8cbd004a0bd41078e1505d2372c6f682d307260bf418e87fb073d0e4e1078dfb004a0e4c1cfd39927b90e4e1a98ded1b9636fc1ac820f0ff61f348d38e0d04c23ce47f28e07100a1fa41db839f074205fc0c986e7171e38421b3c2f3021a0d6c041800305ea2eec00c431d8f9a3c5489282b51b5a0a146df410d8a9609d47e9804306ce269c91782e90b6a11b4a81827104f20d6c04182f505e6083c169831f022617b490b83530dce0c3ca7081b506f237146f08deb1bd2190429b831d021a32ba1b3c2752a0609c413c854b05e60d9c0da83ab12350d9e17982e901060d6c2a5827904ea3f4c009804304e20d9c17a8392875711b491794e10e4a044c90b4393841e0b4c48d862f022616d42f689f70dce37146578de11bd64e8c320853702190d9ea8184111966246c317811323de16d41a99217061e53840da836686b71e44041800305ea0bcc10782e905a645dc6e58ded1c2a37ec89a86410d56107c9cc910f1f1221bc002802d0f9a0ae46a08f2f06ae36fc196cfa904de5202041c0832846020c315854506960d1c13a8271065a40a44d3922f242d0cb631592c31156485a14bc49f082650ca041c00305ea0bcc10782e905a6372c3208083065a37ec1ad86a5052e413c65e435b81064432196c08326f5) (q (ReplayFast.packedGroup 6 0x1e417a82f300060a8402680d5001202cc169937b1a2e041466d82e901e20d64131853b005e11cc6bc8ca525b23bac28b40f181660b4c0c68ca519b60d64082937b0232098c01d82730aad02ce9bd82d30c821bbc059802f095628fc43b880310e902ce3778641020a33440be8359137a45641ed8d0d192e05fc084400981aa01349bd80030542041403c827105d20bd417982d301e21c3c08c85390dde07a48db80091a2206d405941e982fe030c64f41199a2e349c29d8e8481e30354026937b00060a84082807905ea0b4c0788d170a760464652818d094235e208cc07905ea0354026937b05d20cb4137888101863eac23690a71dde48f2078c0d50542000c16986410a721bbc078886f094619aa078c0d5009a4dec150807900060b4c3e6882112a20d5c19680f1192e3d641b98d0e81e31bbc32084ab147e001c8db8873070a215c6108c9b1cba4d74268847b19390356026937b054201e4138800305ea34b46838d1501e2336406a88430f1220047ad40f185ea09c403c8d2d000601349bd8d15095614f415086411a0e0b4c1ac812f12a2328c3e987cd00761e2c4378843147e443c0bf839d0d4a26f468f809b20b627a405e404d854201e4138800305ea10440268d2d1a0e03c466c835912a21f4c4018dcd202a3452078c27100f20134683841100060ba417a82f301aa405408c40d582fe06340618ca2809b405417a807901aa342429c82a10c822cfc20881f900060ba417982d319f652dc1e684ab1b9a1a943fd880510023d14410878d109607a42a284c508f2340402680f1199e16bc3d48553057311a42cf40f180f20a8417a8d090c82000c67d802f05a650046818fab26ba32544868cfe81ab1044150807900060b4c15c83010c8214e437780f101aa405464b818d04ce14741d184a919a234441b9d35d07a2343206ac2d30006104418082a10c821bbc078807901aa05fc80a837281e300bc25580f086e7030c668817d137a042468640d586021bbc15c8411054201e400182d3273623f411e800901aa33440be810b86b20f6a06ac03b05d23ea41378881065a030c290925706e606a478180d50e5a470a004c6ef0a720a8403c827100060ba41698d110952242c6688fab02160022180c2b90822000c150810500f20bd417982d3060223f42088d170a7615540bf80c319b64e3c3fd87ff1e72215c60783888aaf495c1b789f8818700ec06145559a2e14ec208810505a61284821451784e627e2180cca5031a099c80a8d170602336c29d8e4909aa349c046935d1a410ae62088517202a0ae228ec02b031a396a1c4c1091a410ae617a807905d2338c00182a1020a09c417982d3226a4b6415c86ef1a2e00bc1f290430ff60e2490842b985ea01e417992d905d2338c00182a1020a0b4c28e8d171a4600bc1f290430ff61ffc3e6882110ae0ae46398359070a134466d8c211cba348228ec2f500f20bcc96c82e919c60a8400182d3121619ac4a6887706ae200c6e68d0f19a23d641968c968a2f0bd403c82e919c61044150800305e60b4c80a92d90a3a1bbc28b451d80060a84082807905ea0b4c68b802f0a760f9482187fb031a1f3465282b91f5639c228bc539121619ac43b88031b9a343c6688f591f56325a225c46912f50a86174807904e2000c150815d19c90a8680a82e905ea0294225807904e2000c169825519c20a8407c8ce1014a1bbc4408ccb04c6492a150c4ab0dde0a841568c9089cb03e4440444b800601e4174815d19bd07a63e681e902ba44bc68243db8fca25421e8c2670b5a02347e2909f27110f069bd8ec0877f108c11591b883d312ac0f4436184ce06c2059c4a906c20b4c3768e5b12ca39ec6b08ce104ce02cc0398910801307e48db8e5b0c820024013866b1a2a3434689884b121616b4668851d0ab60a14662439386b239b20c8c3930322063c6bd43939b2e3b4a1b0c02b06c10e1e2b385451e490d86013802f192d0d6e5498894860314ec77c42a19922099c67242598a7214f4761424d84d20a9a0d8c6ef0a72504a03cd015030e07f47c881b104b200d400182f505e6093407e8895054237fc03c8f8d201e0f1c7eb84e51f3e112a150c4a1047909661348186849b09341508259030e3f1c1e682e91afa000c17a8a41075644cc20886530ff6373212cc18704e20a84126825f00ce000c17482d300560d6c32082591d86290489984110c8a3b5212cc00305d209c4033818704be0934150835b005600d41808e53079a3fa43fd880110960962180c6410006041429c80fd06c2022c2d7800300560c021b0c00300560f347f487fb26fa01147b9435b805639ec7418e411fd220d47f0924b0ff620140c283611e721ddc3f091ff229e0ac2150c24d030e097c01a800305d20b4c15085390dde0d6c485838700560634934438785a6358407e838707b61aac8998d64870f10442098ba91ac50d6e377825f06b635541c98d4e86b71bbc29c802b031a396c72182ad800e146c4ff42a1849a00d4138800305d20a847238e5f1ab206349cd841108263d8c02c8e64854309340c3827104be000c17482d305423c746b3810506b247743e988031ad22902150c18d011604bc743853d1d1104be0c6802b020a19041ac8fc3025d09360c381b105d20934138825f006a000c17a82d3014a07e408282a1055a39bc6cf83590056) (ReplayFast.packedGroup 6 0x3a2a097c29308dd043e0018fd8800f04bc08783eb000d04be0218006821f1ccc003842703ae12f42178431047604bc4ce913918362cec11588b6800f001c13a9502800f540c087823d079a08ec0fa825f000e05f40c18c2f18fe2d4c29d8029009209cc134892117062f9c600808b08e61dc40bf818d0ebe2ed407f803f05f204f20c1c17d000e08f4490812f04d209cc0dc826904be08ec0c18b3b0332037c0c4418384763edc59b8b4103062ce20bec007021e08f47e48921238e05f20c1c359038905f6134827302fa2f9c5c18c2f18fe2ed4600802d24b905f60e681d304e606b401a826904be14dc0dc802d030607640be8c3083b3097c11d83b1075e07645ca8c0317e2063411492690dce240a0ecc359038a307492e8b98838b08ec1d883b3045210220dcc23b07620ecc5b98b6b16ce2dbc17f8359045226920c1c23b07662f6c5eb8b9117b20bfc0c682291201001e00388510e521cbc384823b07620ecc1da827304d22dcc5b58b8717162d9c3778359136d001e134810f047a25fc003818303721b1489c8c1c83730ebc6ff4183806a097c0c18be71362320c6178fc50dde21549258f39176a442c5e08c00830700b412f83b5075e05f45ed8bed0dde03f415286110bb2216c40183e3082210545d48be082fb03f42d7823b0ab600b41e681f507620ecc1da83af054a18442eb89a30d66215431c8411082a3ce49218ba90305001e11e802d021e25fc394872f0e12097c003817d03722cdc56e85af249a26ba0dcc02d04be0ec41d7819917ce26c46418c2f0dde49a44d7817f04d50666016823b04121cd40ec83af077e1844965417d92fe1ca4397870904be08ec1d883af18fe2d5c6188beb084608ac045890302fe1352003c97f04be08ec06f817d033231fc643822b000d0666016823b03122f9c6419499185d062611587a683070b44614910b17ed05f60168b3716ae2b7429d90a0821f04bc11e810f2a0609a413a825f005a08ec104873503b21ca41d98733075e18d488292cb01be05f4363892108d64bdc2b38b491352301c60e8bd914e62fc20bec73503b208ec10483af0c6a1d44965412f87660ebc08c410f9f260ecc1d78b7310a22dac087811980060d32087d50304d22d9c1ac823b07620ecc5b782ff134a089c5964109a3f21b2a083c2d9221d03c65fc8a9c81ab000c09f40d180063f7a059c0032396005c8c940779bfe0f1c85d40078092109435580770eda001a058c0031fbe21b405980d125be03c40da80b11dd23b0c778870f14721bc449c40b180063f7c059886d027e4b7c07881b51d8608f482b8d150162034480480130a8a1afca1092f101aa3a1c16d88ff00de22b2078c0b300063f7c11e8109000604fc13480b300063f7c96f8ec314723bc44368d89016203448048023002e004c82b8e5f1e1e03c474384a3025d03c672f81f71d8628e468a85291c76012476f8ee514c60f4c083921e816702c40688003027e097c43690570166328c1348cd9011603c4696853d09563a22078c0b30006415c8048017004604fc12f80d1016221b4651826919b2341c0878d2516ae03c2087c08b094e46cc744876f0a2614f479c82431a5a0d5c1ac919319c903560019009002e0c2c2a2813f04d21afc06a919305d64bc49628edd1ff61b340e892ca81670574058c00310da4b7c6a08fdf01a204fc12f90090046005c2a29057021e083c08c8dbf011637b4059851302fa3fc43e087750161042631a810882fb0d5c1ac91931b950466001941c821f000c82b92df10da3f7c6fd80d1027e151429e817d0167350412f8dfb011618d405984d481a3000c8048023002e04fc4368fdf25be151482b857501a22eec65e8dfb1a820f346f6818303260624708811901c209a431a8dbf01660424107939927ba1fec3ac81991b5a01249be810f070e38020ccd2df00063f7c0688dfb20ae15144368d410c6a02cc8048023177637b40c98e1102124e6410793dd0ff61f3409f82691b7e004c993915b05fa0ad46e5410f9b7e37b45de8bb91f0a505425681471c1a1dcc0e287a310d6043c30c82a906b20b7453341098a8a000c35f810882334b7c0688003027e04640bec2691b7d046696f80d1000621b46a08ded1fbe37ec82b8cbd027e097c80480230842022c15892d50eee144c29e88051fee083c1f083810d7e180a085c0750c9503c62a286bf01e204268208b77074a4bb2078c0030d7e4404312863321650356185864f05d61c0c37e87370bfe2d12068c00310da415c068818d02ba328a068c00320ae0574683407180e201d445f40b3882216842b381b8810f1bbc131810a80f30f34025841729a9013613182671ab500262a282c4800f08ac788400384aa000c150810500f209c417a82d3063e01349bd80d5001234245a18b3f04b233ec25580b3046e001c64a80c302fe35e2003c4ab005e0f343208105000e3fa46bc86eb0dd21fec40081dd03021f34425920912a2443c0a190850d161f7c3f087dd0fb207143908305010e16ac10840b380f201349bd800919f6035417a8d09000600bc16982a10c82500425583cd04e2096459f8b43020a07e418f8ccf0b5e3d6c6bc87fb10021ffc0ee8f390f9a1ea4425885724122544335910f02860d7c1ae86eb016606649be8f7523fe03442fa923481671a3c3cd87970fb2211c2ae83048013))) (q (q (ReplayFast.packedGroup 6 0x63108b5d0c8a1d643fd8001008a00dc1f18c4e8c8b00d4284850707f244740228c85086a3d8a321c62116ba142428380f51136083c32187fb0eb20fe488e804510823212321c02f07c51886284850700960fe440588170c422e3421d8bbf18d91886284850700960fe43ac87fb004a0f8c80a8c4e87c714ec1f146198a12141c025841707f1184e81d829128f5180e38f87170c26180c56b46138a12119456846038c0614242338ad08c071424568845f159606f40e188e5214a26ea2fac2ed1f7117c686e84b08bb742c493b91e28bb33f3415245d58baa107c48345d58baa106c20c8d128bab284c76d45cf872e002a0a0c3f302824c322e6c06122ad0ce64e6846b06720cf423385cd03ca2b8c95f87f3109a415458045cd88da2c3a2dec20d12d10ce60898ad284db18d435f85a483c324740f081df1185070619c8a8914f624bc53e8a6114d61cfc09481c0821318bc237826d1f9a2b7a003c00702110906003824080ef001c03b45b5800e38fa2d9c00712a916ae003862080f7001c03d4565800e15922c8c00719a515f600391c28af7001c9764579800e4bea2bbc0071c5115ae00387be8abb001c4c14557800e191a050c00701410dae003836a8aab001c8664529800e238a09ac0070269068600381a08a3b001c81a425d800e097228bc00713b90f2e00383ca823f001c08f4513800e2a420d3c007034d14460038d8c89e3001c97044e3800e4cb2268c0071331072600381c8897b001c8ca44b1800e53fa256c00727c512a600385bc894f001ca444489800e518a23cc00729051116003844488e7001ca774457800e2f72227c0071fb910e600386b68813001c6c043ef800e51321f5c0071e010f6e003947e87a7001c85443d1800e48aa1dac007286d018600380608767001c85d43b1800e501a1d7c0070b210e8e003856a873b001c9d64389800e138a1c3c00708ad0e1600393ae8377001c0dd4373800e426a1afc007252d0cb600391e8860f001c3284303800e1922180c00723f10bfe0038fda80ff001c03f42f5800e2212179c0070d810bae0038efc85d3001c7aa42d9800e1cda0edc00703b50ad6003948a855b30ec79542a1a62e000c7d0429f800e279432840dd800e518c00f80dc8507078c840427d823a0fba138c26b014a0b9c6e38cab08463722135c2db05ba083a12cc06f137508f62dd928c8477078c0ee9173116908c61cb81270015089e339867b0a5d083609381291509074e24f84a1041d073617386ef0559061e1338fc482b3000c1838204828f000c17d40ef8006417a041c0830836104c67d40839d7a108467e400b81de020c657800b137e020c6579133010632bc01a800b1bd6051c208841503a5051e6d38deb0ab6020c65783dd028e34dc1398f81288a061c81693a31b9e08a485f41479b4e002c0418caf006a4c446f180510ab607d40e68ded0a760f34016814721de16b404687fb0f521d5c3ac8f450c7203fc1fe941522c212b42448de6828f07346f6853b005a0f8c3ff8857100a1ddc3fd8f150eb2369c2ad8083195e2e745d0805107fa1e140ac8265028d05666da92fd04d2457c7c08229030e373a0a3cf39005a156c29d83cd0b5e3dd48ff93fb056244ec9be93810c26185413e81df0d1a051c4244083884207346f6853b047634dc43487ff10ae20143bb87fb1e8a1d641188029173a2e840418de50b5a023421f913f10be308422084d5019e17e4071873909e2059c36881970f2e1e7440e88310eca211c42691e3204212c487d861c810707346f6853b047634dc43487ff10ae20143bb87fb0eb23ce411880290872020c6d382851b6a47fc7ba82b1270209ec06685fb089e1ce491d82831bc63e948968b62810707346f6853b047634dc43487ff10ae1fec3ac8f3904620f345ce8ba103ea09646f58159044e373c06a808304d240246da80130b5e47fc7ba912b270227b410685fb0da61ce46f187a91e921a347c2415984b201240e68ded0a7608ec69b88690ffe215c3fd8231250e038c070823d1bd63ce40e68ded005214ec1e68b9d174203541348db502b216bc8ff8f7501224e043d085fb0e72417212cc1cd1bda14ec43487fd0eba1fec78a822b0ab643648928ff51b9e0bf4352800306a108ee1398067021e03ea118c1cd1bda14ec12f823b050a36d411881f71f2647440878fd91bd6083c6e782d30d5a08b412c87fd0eba14442c685d30a320c0a12cc1cd278a37b211dcda7047609ac12c8dea84d700a41df425984be019c12ac0d501f508ee0e68ded0a76184443487fb1e2a08ec11ec1611b9d08ee024825f001603546f59395054507a600390b2801740546f0846d01fa32bc0f481cd1bda40546f0853b0016097c06f827304d234dc8058db4842338ac43d400b839a37b480a8de10a7611b406f80fd01f232bc69b81e91b861fec79c800b1b9e06e406a827b1bd647fc3b48db5050a369a005c46d202a378407e8caf03d203e469b8113039a37b429d80df00164b5468582851b4e01241139286801711b406f81cd1bda002c04592871b6a089c8df8da683d3104421184171bd61ac46f141d9800e18a492c41d78a9604320e6c1cd22ee32ba0e9cba91bc507360338275033203ea0e2c5b90ea506e614f8113054501360268e6f04c2367a0ccc00320dd062689e8a168307189c974417d8ab6) (ReplayFast.packedGroup 6 0x110e2138429188d0eee16a80010776109c2158b470452128c5d281611e5a302a1ddc00105aa0eec80a8c3887771aac2088507223a203441684cf0946126c1dd843101fa0f6e5d28c4307ab12b480843bb8aea256421b42e583160f8a16ac001093e08a213cc61916b108a622f81c58a122c02022c0450822000429e9355005a00dc2848505085208f49ee822910023204633883d2682114c0e28c78847b127c0004229800200b402b41c589b22c0a022c411000200b49a3803718ea0f8c3fd8759008a314c214810d18e10116208911d0c3231c421a8b4e806f000413c8275006e011411481c50c5e104423589a716e2141c2a589c10bd62da424f86af0b72133c5be88291e8a4d4a0e2c275006e08f423481c4847b18bc0008045045214f401b841126aa00b413a85ed185608f49ee87fb1e72152c2f591450b522f941308ff122e60d6448e8bfb031a1fba11ec001008a127c114410d893e015a022c549006e104413a82790002109c2178045021a0b52022c42f084e152420885090a0a141c0228b7b18b2023435582e5099e20a44158f4510e24d4c2218be30a3608f4373866285cb128c8cb8ba6808b15241ea85090a0e011488e83f900962d52022c80d10161d644168817109e4d4c172804517d10b962ac85350a92141c35584cf0b12128c3089197228a2e4a16ac50718ce3144355911d101a20b426784a3232e2eaa114c037082209d428485070a9608a421a8429168e30e402583f91016205c31491451f2a09165ef9353187908a601b80010a12311c355846b08be269c3648b06839303f45974037848a41cc13a82790002152c01b81c90a7a127c1098b8103b22e14314822923fa480459742298a0a1fec4008f45107a4d4c2b084f483b3141c355841f099e461c6a441c98a0a2de4621849b087a206441e84f70326309a01bc275000209e483982450a9608a42b282e505e60f6c16a81d916f22e9428983bb091e3104183900703921a7c32b9479188e00dc5ef45138832106c6239201168d0eee284850707762f7c9a98819102a20b440484cf223a0fdc3528c470aa6408a1ddc75b0b763fbc8b985ee83b30b542a5853d03b2127c20983bb26a618845b443bb8a12141c40a8f4510121fec8e683f883b314f41099355082a07649b142d598720b545bd42e584ea15942a582f3048a08a483982790002188c28982e51882123c9a28825102e4d4c3108bde85cb09d42b2854b05e6000413c907304520914311851307b615bc16a8b7f07764d1417288250dce205ca46935328f22da2311cba505aa2d822b2c62d0e0a17b2179c6230c110b96000849f04f218fc9a288271042200443791fd0cc62cbca278b8485ab14f424f8212848b08a4839824504ea09e4000850716fa30f45d5802d05aa318c1728c510a96127c02b8c670c5243dca2785650c12270437f8705169a0bcc6158be5274a10841308a0c8a0301647fe42e5848a000413a827916fa41cc61e822917560b54631802d0a96127c02b841318ce4d1c31490f70aca3184a0686090dfe1c1417993a5200d0b562829051094a1fec4008759104220f49a284f718c205fc16a8c510c323ccc5a642d5894a00b42a5805718ce18a48174229a0e6091413a827900020b54172802b045230f425580578a0e015a114c00104f209d4122907309460b5429a82e50a0208a440c93530c862f7a114c2e505aa14d4280808d0a12141442582291036110c28d8c2705ce2f4a114c2290c87152c310c62f228908a63e185350a022f7c41e858b18861414413847b1882309c0c68261123a3f948b983570bda1b9483682288b17141499d42e585aa2de4255802f0a6a0b944008bb085cb18bc42584ab0bda1b9c5ba82e70d56199a16ac2e5170a14fc314920f0c1216dc16a82f302be2dc22b0cb690dce4382172c4a305ca319c314853f241e18242db82d505e6057c60842e585ca14f410942e5811a311c314853f0a12141487b920f0c121b9c2d485b705aa110c35282f31032302c42582e50ccd14062558212886714145a6935b16a10b46355841f099d08a6284850508ca2882109c43d102648120ebc41527ba062e7bf911c80af107ca2993dc80131d349d24001800232240048279171900260048c6d0002322413a800103ae3222022c62f138100260048001191201148398c4e808b01145ae80090002322421e88151e8a18bc40487fb0c32468462f922d19090116004904e806f447479b93528013117c284850516060004644870b0a0100060048001006e31b47938c4f177e2e3401683e30ffe14ec88f8bef04ca1dc461a4037801200dc627853b26aa10ec5c688170ffe4e3c07c889b041d00de0c58000801300042088009190a10440228b5d084600da022c4112472000662f8001082201146428415006d011662f8001082244cc5ae8417006f4dec62740018c422d7432287590ff600042198642803b00b41f140018c422d74322875900ae2f543fd8035190a00041148c23000603440ff8c4f04e60112000c62116ba19143ac884f00ae2f542b08c850a6600dc00e81f5000220443b387c310120f3c283821321e2162c13d82fd0c2206e41398269186a2e345f7910b0b5e44ac052884506ae18e416840378c422d7432287590ff600da02bc62116ba19143ac87fb00ae00de01b8643989e190c022d0ef1719)) (q (ReplayFast.packedGroup 6 0x7649148b8480c3018407c80110391018601c801100c2018a020c53d008101860148001093e0182031c0f916f1018607c8057800214f4008803717122e04020c83b268100e6020805700722e9403080f502ba2d1a030c00100ae00e45d284a300c6018401b8c4b0082030412f803b018602f45ef8c27010a026c043831d0dde0b9c40d881917ea1f0c4258d1b0cce0d5c35789151815021e04d8099048900e603180390081018e000803700ae312c29c804118820f6c9a2882110de018c5d28c270dde4b5c16991bc80c7000402b83db18824d14410886f006e312c6068c2680c3015c0008037189614e4020850503562e9461384a30dde0b9c0308c4127a611ea030c0570002010461381ab174a00dc62582e702fe018c1378bdf010e2fd405c80b5016e068c0d48241024230f401093531d36018440a8bcb187220241dd4063800200dc02b8c4b0082309c37781ab174a128c047826300c62f7a047d1731451018e272804080af0b3c02080010a0e127c04780f706e6015c01c823f00c62d3c9a280a310460f445aa882b099e1abc96f8b3c80c7127c01491fd084220049a3816100c64b7c60a423f969a3184014823e80af0dcc1918057169a05745d54323805200bc599405781ee11b4000849f0a0e015c1e8934727ba200441684cf0d5e0c8c0ae84ad175e2e6c254911a86470c8c59943d1882210842098b551696114c2b384e10769023e000849f059e01041b9808f169a41e4599802f00ae2d5419184131696114c4f684e10a1a0182191c001093e00bc02b8b550a0e37349a387fb10022d3c3ac882d09b2446c2678fa70a421a943578453167a2d2c1dd8b35203a1184254408f800200a48fe842102ba1fec9a387590c320c8c1e88bab011e2eba1e8d07926c10dce000849f006e0dcc014842102ba061c9a3934a86e7000424f81d91f262d52191cc5120f22e9a167c04101ea0b3c208807a85a30c8c62d42cf808203d444d82d10002127c01b8bbd059e2eac21d8813240d0b3e000849f008200c404d891f04822e9c5d79455059e23ec21a8bb685a3000424f804101ea00dc017934700ae01ec21a8c8118e2061c1208c66808300440208b7884ab05748998b2e830f10ec40988748147124c9a288231056141c16840418002004401b8b8916ea1bbc282823d161a424c58940118002004412a85390082028c016933f0426061c1838c60830f0104051800104aa14e41098011030e0f441b98bab15c614e4109842108262d342808c5087a300b429c83e7100220f49a0882d0ff61d645d9850703b231e496f827918322d443578421099d061e0008255002201040c380a286e714141e84187805a14e41f38801107a4d043fd87590a0a061c1b983d189b22c321b9c1d918f209e40ae8b5084f310b407e933318aa0eec5e64187805a14e41f382130ffe215c400884b030e0d84615418785ce30aa051c2790082028c0c38c3d00220c1e284850716162b8c580845326e20c22051c187187a010412a80370002028c62186ed268220f442c8b3117be39743bf8b128147061c61e935d17be022c12a85af09b222c404f8041000214e4008850b0a1a0c1c1e89013174a00ac051845308ca30e41678c4706e622ac5fa8ab717950dce5fc8003274a1692051c0a3088a12d40ed41878082000412a8509087e206441e934100224dec6218505161a13f458986ef184d0106008800105fa061c24f93570082310a0c3c255002200041fd849f0886010408b8187187a13647cb8483116219542858372830f14242d6843f1e8a21540c38c268887127c251937b17490fee9bd849f07b7123c62043bb8a12141c92442fd8936000216ac08d0a12141499b858a859f141c20c86ab267a447212ac03704aa312c13cc01126f509560088037000214f4016849f021a084c6408c69044201160228c5a847f10849a34221806e000424f841327ba1fec3ac8619209e2d62022c5092452114c5ac842115dd004601b80110442312c016804518b6104401b8001093e04349ee8c810ff610d43ac8278844300dc0008507084e10bc2188c5b19022d6429a8f3d01a2307a008d0150021018e2838827105a4d1426786ab18e1004600084110a12141c008843508520b545a38c3900960fe4408880d10161f0c4168817087e30f4031848f09364d946208c43254e4d745fa8bdf2216309a031c507099e1abc0ae8c0b25be2e92008c00100224d8c114401180020044016810c80230004208850700222d1c21580fd18724474355880d105a133c251849b07b5004601280010a72095420885090a0e018c61c83cf223a156479e804b1022302c3e182690006309c5ef910b03ee16bc045912b17ea0fec00883570c7203fc16740638002104412a806302c2302a031c6ab0776141c0018063179605747888ba510a600fc41784cf091e427462040639f5a15cc0318f0b17ea088417e827b047e09a45ef423f84be16bc11f8c268777009429c825f045608b45e58c0b04d2000c6138bdf03ee16bc04583bb18723eb491d8f0b17ea09ec17e823e8777141c1e7911d0ab2167440787a501fe18e4320910717e9095616a803704aa2564625425585aa104400085090a0e0eec2218255085e10c462c8b5500960fe44058817087e319c2568229091e126c1d48c7126f231e2256c15d176d0956623843504a9) (ReplayFast.packedGroup 6 0x141463d8c81016e4dac0184045817a028c00880010a0a00dc63d80b709ee20f440087f90826011201bc62b006d02f603180f70021028e0318011014602f407bc4a109322eca05ec005014603dc21e8f450ff620544048819107a018c008802d017a0f842088413084204345d3842d1665043616a8279086503de0518063002200142828c63175604340c784f7107a20043fc9411082610846338c51085a10ca05ec011000a084c29b806318f2162c5db40a381ee13f428584ed00c60044002800102d210f47a287fb22da05cc250848d01462ebc2a0863509b6157418092ab0c6a02f420892f682e70014008802d0002196c38f871b0a12061c5808b130c2e1194587416981ee13f4031809909da004400280010cb61c6c28481bd03861c5c5d5810d12d22c04589818d08be119c37b8ae311e2223421093b481ef03dc0b0c505161903de28485051606117c07b410d80c600442508baa817b018c008800517562ef429d935480af001438f818f031a315402b9180816f018c0028bbd031e31ea051c063002212845db406380021424282806308be028c581406380c6141405e8ae6814706cc05b40638a12018c23384c91601018e03180110002108405184ff02720bdc1788fcd26ce0432051c0a320ce47840d9810d826e0de486b8b4281471414051845f017a2c3407bc4c915cd02f60d98001016f0be409c40a380020be409c800122e62f3c8f88448813712dc4ef84b8811f151c380862d0bcd015e0028011005a105417240118022015c000841107d1004602b8411000a000404780a3188e150431a94171796004461e80b70879004662186350002150420894171796309c01b8c4b002220e43ac809a806f15042dc803717861aec44986fb060102e631492d28147015c20c8c39084a0eac5a3408f8002023c625870714e2023c3178c4a811f015c2088005011e11b405c80bd168e3d7c05184552509028e23684111ebe46d40b58c390002028c2a0863105d2030e18085a2817b109431a8c46817318442848c3d087e16b47a288550c6a311c2998c2704ce175a047c057000a023c05c8b4708223d8205cc0b9084a311a05cc411017230f427091150a1a142c20d8301076a30e205cc8ab1796142421f80b7902a202404dd2f70776159c61c408f80ae0014000808f09fa02dc04d86390c9a193c23e8bf48137026c61340b789fa142c000845308aa137c61c855d01471064623409b8a1230f421f881b0eee0234000826727124e5c5d2408f80ae018e28284c91619015e0028057202a018c04785090a0a117c04c8b02811f2e94284845f011e259a04cc4ff02e607b40d7406380c6015c80a8005174a2574047c18d184d018e02b9015174a018c284850509fe2bc4233815d0fed018e02b850503da06bc0b98ae680c315dc9b88b5e8073150416240118a0a064c37984fa800b00040088b61000a21f45bc4005800a2dec01c806316fe01840088b61000214142838ae3085210ac5c28b2f11121fec4008821105a31cc2678b6d0d4a0bc43408087a2e604e2031c01116c2000417c801116c200fc84e406180222d840008499091a2e045bf910300c213fc09c406180222d8417c8000800b00445b0800100c2202c40b8005093212345c08b7f0c9a3e5c5be843b26a62e245b485470e0e453463585bb21da0bdc4eb400580c21d643fd880d104e104c0088b6100021414283803f05f242745bf847508ee145400283e480c300445b083bb0c322d948bf8b2e80af3f240004039883e10845c2842d165d00de2dc85ab20c900c620f853707c900a620f8537207e4ce2008c029170212740088b7904aa2e1420f803916f60574597842b15c500a6014901516f100a6250800100222de4017815d165e00c45bd803717121c1c0148b850083105401c40298a8e18a421a92ab005100e60c591d6806f14ec01b8411086a0f940c58b84806f104c571403196f24abc0188b89030e2df43b184530ade445428582d8806300043838a9e805318a415693e10b6e0ba2008c0011dfe05745974001a02a000401c80110052126c6214029847a00460188061007200440148057113600e400880310052057401b8001176601045de401180c200e40088037000214145bc8c4b18861bb40b48c3d0136018c41c808680c700445bc8001006e312c01c8c4302d230f404d86ed00c21414031808789f205fc01d80bc80c720fc43b80010eb200dc6258039188605a461e86ed0062142428280631872114c591877f1649018e2848507009644b41fc83ff188e10442a98519235e1a94856403180c200e40088037000214140188b791896310c5a386ed00c605a461e809b123e250c61c817f09f220e43ac83bb137e2f2a031c03100720bf462140318002127c0318061007200c45a8808711362eca043c037007231ec03080010a0a00bc0c38c630136250c48f817f18aa075c63c8435042a2f341dd8811101a1e34413884308f62ffc6378545110203bc4c7403180c600dc0008087005e01045ac8031011e320421a822105a1023e000802f0219021e0318061006e021c44d8bbc810f000429e934103b220f440083df0826021c047889b1665023e44d842d174d021e44d8bb680c7000429e80610072004401b8b8917022cbc2529341107220f43ac8f45100210ec1ef8b7d08224ccc5b283bb16f6)))) (q (q (q (ReplayFast.packedGroup 6 0xa02097c13900f6030e0d4895e8137026c06187070d9245cc09781611fde0304a438d6b1422258c1c88fcd15990586972875b025e45cc383809b0d9218bc9a8940d01861c148398af90e16152c304831315c622943438eeb2026051c94881c0825f1c1c04d86c90c5e3bd416540b98272479c03d409b81361c1437f83010171030e38286ff082208ec097853f018504be0b0823b082204bc8398eae825f1bfc383870507464c8c12085e30e0a1bfc1c284e308b204ba120c69b15f1058620887050dfe1c1c8b990730a963abc179862f07460e1407d8eaf082244643de92130966058423388a5031108ee12084110e0a1bfc29f83010e0e08eca4e851684831c1c364423b8e0e248c364422987263b5a112c2170495088617182e1041d087e8858105218508560fd932484270b4c80c41e985a60d42085c64b02164b3a0eccfd10601066603a933081e703cc1d840f586020e8c21b40ad84ea066204dc46b134e11ac13a8fcd2705023e001900880fb434c7ab83ef254e50145f9894e80f701ec80a8dd080f701ec6ee9177092901ee03d809b0a6234d203dc08f013634d407a807d1bb610d403d407d813634d42ba80f50b920884139807c8137373c133802d07ba023c04d8cad2266376c11d83e303d220043ff94451f02212c42b820f05f60b4c37781b11842076451e409b9b9e00b41ee8067042a026c6ed85450c6a16842b38dd3082e084a04dc267005a14ec11d91a103d21ffc4c38771045608a2047c09b1a6a09046e8802d011e377429d8dcf04ce0892047c275011e06ac6ed408f8a96087c6ea9177195a172404d8d35048237440168dd9172e08ec8d088050eee023c1228da4811f02348d088050eee02b43fd8f451e2a14dc016855b045601241df9237224a47ac8d8873d01c2050c34585fb011e134c2d88440848b0a146d991b31b9d0906a07919d1bba150c6ed8533013634d43c88cad004a089604d8d351bb2373c11281b50de6247493482691b6508fe112823d836a050204dc09b047a14c47c98220847b45dc13b80fa8477108c20a8cad0756374a04dc09b1f26376a04dcdd9202a374424c809a845336941428db28443377420884311ba210ac6e982211a6a376c2188dd10a6e10447c894290a9e0b4c1078e510d560f7c400884b0cce1bbc6e74221805a43bc40087ff1096215c01a81e913e607fc1078e5105a60d846e7421588223744a84821381f607a612f827504e609a46ee8dcf1a6a36cc29d87ac83b34e2c6ea41d78416157c38e830483931ad423c8004838b190416f92c8838708940a041bd9eca103c2b78524836706f4a7981b3261106f631594cc835f1bf438182d8823f100406d860d023d05060d7814108be259c234896d08d622d482589088367177c4eb4141828211a40d7c1af12b905064b7896d0282254c484833d036622d403781bd12ba117c45a896d0e824fdc4b341bd916a01bc4b689530e821ecc3f887b7067a423a0d9c14112a61d043d98e790fe506be2648968828324240f981af12e231344b493e712620cdc0d9896b022622d411d806f0dea117c4b38f830efa1de43c9881d27da05048f141b3898225a20d7c1af036624720d7c9090e72174c0e181bd111621340d741c38732070a0dec1bd12d219840e1d3b3126106f637c84ed23c106ce484829b1f9a22d41a48291127e2e8c49341afa1c64b3474a41aba40203ea0d1c1a30922128468741a9825204ac49741a39962123465b413d807e0be49cb91730279064e253889483174dc4326924e807b09cc7ec8003007a09cc23694fb0e9500f601e90491e31061e31a916a82e70d14867416b8c4e0b620b4c1690842107c69441699dda109468a41619ada107c6b8414da58e0436264830881ef2b8c2608ae4817b1afc1aa40b7a6ea03ea051c54106021682023c28924f100060008046811f00042d3406380023d2202bc0012469010600087a2806f00043d0403180021d92014c001108d004617481e8801b0fac11140058a820c0c2974001800a47440004005806200dc0148005002200b428485050a0e1234209804108ee11d4006851527860fe2020c011006e00a42098031091a001401685090a0e208c4138809100245bc1fb4031806e00a400080a300621434030806300222ebc250815d0082104c5a78c71086a150402b40378002028c018850d00c2142c0318453222a0e8c3b18037175e05745a740378146114c0088509091a2c02014c001014600c4286806100c60014008802d174e00dc62984a100523162030c4d9013e155201bc01100c62e9c25080370002150411480578a0a2bd401880a30002141c27e84d900c22bca01bc0a30062143403180110822107c1e8816b174e128401b84d9060d00de008806301461044018850d083e0f440b58ba709420582018c0630062023c05e80a30022001400080b7176e00dc5de8fe90ff61d6402b8ba70c3244cc59940578146114c02b40b78022023c05e809b883e2b8a018c05708ca119c0184057817a0712018c08f017a028c282846f08aa114c018809b25822c343a68697029a0e22018c08f0062478430180630a0e2c5458b809900ae25aa047c0bd0451011622f8b00806302f405180110a120114018808f18f2107c0208c5508a62bba047c001014616e404790e5017a00140c78968806302f40028011005a) (ReplayFast.packedGroup 6 0x57406441658102472487a8035201e53f433840e78cde3f0417540bd84da1afc2a080bd0cfa0ae205ec0bd04da1afc2a080e70d0647842348578821318d41d240e784da1afc22540bd8d7e09b42a08469127609b423486bf0a8247dc3a380bd06a615e49588384800b150433e8b5f000a167a072c5f90e7a1872064d015019233aa06fc83519990326064841101f609d467b80df0ffe14ec7c982691f9233a46498ccd2a120c1206fc01d1f26324a064c54301be1aec35a80c90079037e2a1845c819333ac24c82cf091a33cc678910309b60bfc05140c7a4b6122c08b8aac808f0a4c02340c1a94a3faa036c0ad21250166a3a870f1a9a53b2002c6330009011e02293bf28e9011602292d30ad23f3408482a6808b1d0c02282a3008e16ec1ce85b90d2e17a42374047808a0a8c36486fb055901162f085e50b6500f601e831f018e3f34569403d818e2b4c01e811311e100f6022806d018e2b4c4e68ae300ea037c04080c1007a011c05481e300b20a645248f0d0ef23e940638ad3053229240368a1708ca3f345808239041e2afa02cc06d142e011457189cd161e16148b9923f035634a2023c62f21bd00f606f80c1018e2b4c7e689cd008a2b8c03a80e70f0221ac02c80df010201b450b8047019200f48b9923e807b011401e814c819301640228ae3139a4b345878635007a0d846944059808a2b8c4e685c90c5e4b345874047818e2b4c64a83c903d601b450b804515c6328c06a89591e5a000c8e98263287a06b45428271191e011c02c85568183011404089cd15c601d40368a17018206240728c9300062a12063c06d142e27341db833911e2079c06380c9028226b49ed852c8193011406389cd15c601b41db833911e201cc153917316261cec9fb84651601031e19e89cc80db067456989cd067a07940228ae300ea2284451832514920ce414a88f1161e16143a093bd02de50fc119906123064c6403687ed1602082401587190be606fc06487db24fa08dc1238abf02ca031c12a8364864b0114571810d09862c2c34b819d15a6273419e81e500ea0a6c587846d11e2033440f93d5064a1c545898aa50412178c17a931a853716148f6419d853623c41488a49008a2b8c14e8b0f139a1e0c5d18b1106562a92072c2d3028216f409c85ce808b27340728ad308d623c40228469161d011603781e5008903961dd846903c6273403780e5066e0b4c58783b308be2c042fc8f830efa1e043c9886b076a2c4c8b9814105aa06741a4814315490ed64e691e51e36285c2ba8291165629245d18aa481cb2a1407283b505360a7447893b307650ed61dd8ad301be2b144e6806f03ca039414a8b0f008b4ef43fa87811f060112072c0e506724e0a072ca17150a27341da83bf08da0a644788a4922e613ac0a080e515490efe9d983b307750ed6542846916260ed41ddc46b11e10ed65878a1701be078c1d9845f263a2c040c489928767037c22f928e80e301c4475404d876601346bf42619c8e09846b343b3809a30921d1c54f05de462a1c5cfa50fae075a0e8c1d103960eca1b6c273054d0cae1a48fcc8453004c00d8217206d039619580e4841f3cb4a1e40598b860db202ac3a3006a0a6c8e483ab201e3dc402a8053076a03bc0688003078e148c02c80a506162fe42f882cd02220efc2de820e80b30eac1d1829b076a034401a808f01de148c1e3838b00063dc48078f8d04d20a44114835100b20eea1dfc13b29b50eee80791e1026a536c5248aa5139a23c45d18b0e84530aa48078b2b21a648cc3958371077608a4287813529b6527a1ddd00f0a1e04d4a6d8abe86f726d41bd8a94876b0e8c14d82910bb10ec69c788050eee06349c4800f20850e8e1228fcc86271b244e942d7a4de4af20acc00302b2004c894426f86260b5a03fc07f04dd0e4e7ef8f810e950cfe19f858327e20f1438e854c87170f246ff42f585ea1b7436686010bed0e260018354870b0e9455943738996292216fc28b2475031e06381bf1ed60a3a16ec26b05be002a16dc2db041e002c16e8dc885b70b6c74082e701490b6e16d917483df0b740f743618b0e2c4205fc267149d0256a14800308da00ec05f80951a964e749ec8e9d238a03ea191d2a7028d0c761c6838b12390ab63a182ac82df0cf40b743198dc25172003c695000d02be0fa80ae85f71c8c17d4233867a08ca189c22113210c260e884e6835703540d54307800650a2081c6250ac50226044810282ab055416c430584c61dc2180c731115d05be0f2816e85fb355c27842fb8e5a15f217bc5410af50896001822485e7244c50d42f1a4fe4164350869d255106660cc88d1133d0b168388395215e187a15dc31f0589032e0b882bb112101b603680cb21cd0b560a0813905a90b962fd81e52226460c3fa841927f10b8e03793f685c303f460242d5841a01ea168cbc907d21b22167c4a100f50b2e5fe8f84858b4ad49e789788433147c29382192a210ab633a83d685034a0c288427fa73237ec2518ef0800b189400240598d2e495402c802084f303f48074277802a006c8f8827e84df0a7c243407f965201fa12ac10505b6487a04dcd510136466c03d409b8136048c11f409b9aa2097c04d8c08849718dc153424580063e02120d3a710f508eea4b83188383057c005416194ea2a2209ec1170c9a04f201bc0370f92)) (q (ReplayFast.packedGroup 6 0xa1472b8597011616bc79f8ec1079a46b400e924101be13544d787fb01c601ac3758f390122065c84491fe81030f0402b919b1daa02ec4c2801f113635ec142859701e2395c0458fc91dae06b46828025024602047678eeb0dbe041c7404081804a124c86380e300d60202078c01f118a341205dc31f1f920212040c4931fd21ffc42b87fb035a097c1348e5701162cc441a8fe1270216fc93240578f223b0400f91771daa14ec44d8fc91af63b5c0168107036e3a0476980bb299500be0408e9f015a3b5400587911d823d6c3ff8857100a1ddc3fd87cd1e7212ac29e802f006a06a4122800303023b3c12f839f031602a40e381c90dd61ba41348e5701e20ac489591ff106a3194740835d019a06142fd81c500ae48220e4cf5b0ffe215c610924b1d964d7472b41c79daa002c76084ab0cb63b4c3878191036a46420dbc121010302040054121803e0f52083c31f0cb640b424f918d020d02063c88ec103523d6c8a58ecf0ff63a043ac86590242007c8e48081075638d420882cb1d8d06b629e85391d82503c76a41a9892e00f20cec15d0015062e3c88366817745dc13982691f923b546bd89f51cad02168168312801f003c0428f770175060600f8d7b1136002c255803c82fb1cfc9f493f7019a29120b2d3f315d505562368e0a828b42e42c84037875a00da089c11301f50466a6d803c822711b49ce901081fb007c15240f983a64e4206fc02d2351030e061800a81a7099c13040a3807a04a40a0409b803a21a4649409399ee33ac06f8c9280f33afc01e40398d2e062a00fc01f022600e44bc92b51632007c235811312f211b404e85a48073024c00f816508d6044c23380fd08da01e456b89bb15a201d42c28cf50b4a00e40518ced00120fd203cc1e5013627445258b0509862c5c06987cb1f4a1fac3f6907b175a0fcc58e82d100f1034e82694bb04124914553409b83ca444c3f9884d0136272c172899681370a6c82a8a468127007c0b280f908d6044c23380fd08da290c5708acb15d2034c0f2809b04be270c0ce895b277a160c2ba857f124a1fc43fa87ed08fe0b443c987eb1f4a2b94835904d213252ec0a2820902fa024c89894c3188a058c0c084d48137044c23580f9003e0594521846715c217f408c846d15d22b2c503923d22e6050490187ed1f4a426411b895b013504662368ae9159607944ad861a813b2c6434c800521d5007e04e81a903e23ac43a6846b022601f408c401ba22a138422388b1013e076c00d801f02a906a619c816508d6044c0d4857509920676236819d138506a604e874d02ca11ac089846701fa11b49bd8003080e1b0c2ea84731f924c948b981a912c2002a0ceca4315962ba42fd93f4813b044c1aa809d06a50596149811305c2474c00180d50d8500e69b680390011052e1e483c707960a1c1a280a0826f1ae4537941681cf05fc74740b18116430c8ff40af89560732047c06f13a901e67579133111d00ce01981371ee1008e7e6811302ca117c06a80ad0392023c00b81650b3203bc05880e70046150c1a4834b05220874002859b04be3534208831f0aea06749a182cd0b5212a40d6814b0852040c29d83e50ff61ffc42b81b7001626bc0578d091afe02947648ecd011a07e40828078815f0b7432e8e7d015e38920dbc26b1f8a0292081ce6b04d6040a0d6c1c71342073c3da87b71f4a21940db81ad14ba2e8c51b41b7946a2a340db904c839f01bc11a41c9869621b20e3c8d91176235c46788cb11aa06b410587c5209906de51a820b14b106b639c8f1b1f3617e4519419d8e9e0a7c0c440238046023a0b2c0d506960d2407380050a8605940db8189912a00f20b2c25f0226413c1a580ad01ce00142a186a5076e09a401e827f2746052c0cc81650312074c68b41898a721bbc320866510f21fa41d084a3033905960e98ce082974e8c13581d3020702941738dc681cf4b7c7e640b7816e24b41938928816f0ccc190893c800b3f2405b81030c6a039c97783a505ee0012081c0bd1f2608fa05bc0b701ce245c05b82ef0c6a039c05e8541042103de12b832e81cf18d4051c0a3016f02f47e640a381ce0a94235814b12f21aec05180e7054a02dc2a08f1f0b425374081856701fa1ad40b2929309b612dc07b41038d76076417b9292816f1aec2a081030b42028c36e80b71891059605e8543111d02de07380b704d2150408185a101ce0a9407e80b702ca07ec03241658a82040c35d8f1f02960622081c0e7054a052c05b85410b2a529416382e902060bbc783410386e2118c081414b81ce02dc35a86bb017a05942ca92710c9e4d0c0d681c7054a118c0a590bd039e1f8c9eb414b89121d240a5831a838f1ad405e86bb038e4a8205bc0bd016d071e35a86bb017a41dc3a480fb1f42071c85e41ad8d6a02f40b280e70b2a0bbc9384165817a1504a0b93cb05de02f42a094170b424f2c35d80a30e221b7462440e78d6a02f42a08165035a039c827941701f6301418d829103aa4b2a073cf9301cd06b67e0828d1b0d039e0b291330b2a06b405e80fb01ce09d42a0864f26863f0418c858e81cf02f407d8595035a150435a80e70d760c5c155828d075e282c1818214835b1ad435d80bd0a82072423c828d1c79062617788f882cb03b4134829302ca0a440c4419d995632a41ac800a83133f244bc80bd00f6) (ReplayFast.packedGroup 6 0x19d401b873100461a14595917302723f04302803d0e8607cc020811d059a48740e7825c808317fc0f98fc10c0a13f403f8057070204b41cb86fd0082471c06880f5238e472c068801311cd0106208856d0e621c1c373924f0602010495784270b52068c9308ee306f636a2020d23126b2401201bc6fd08723f3437e874305b21a5c05b8675263e19dc8a0866f04fa17140bd9305008200dc21c803d0292130452b4149a02a3a9a05bc6770dfa1d0c16c8697006e45cc49a8087898200f2020c677010d00de33a86fd0e860b6434b803d0cee45cc01b831d06ee0e3412584c1129500de37e874305b21a5c01e86750cee45cc01b824b0982255a01bc6750dfa1d0c16c931f0d2e10e48a0803d0cde19dc8b9837f04fa08dc2e2825302f600dc1cb80b7017100de48e89e1128e05cc0e489ef1402280c066814902ce010401b883308e1092e8a082d90cda093c98f41d986ee0e344a441cb8396076211fc20b137108f68b98bce819302f406442398cb60b720d6c1ad01c50226015808884670afca88422d84b2041a10ec35b155902be13380ae842b0ad40e784bc82d718dc0b542118c5e02b4022420f815a3f32055c141143602ac09f420b84ea18bc0568fcd01c508267e080fc83f30a3c07e41f1a60e12fa0f7c271253103c614680fc803f007c078400f803e003a0ccc01f0331074600f81d083c3007c1b64045803e011203fc01f00fd076600f8280839f007c59441cd803e17620e4c01f03c101c600f807081bb007c06e41c7803e4ab20e2c01f0499070600f92ca80ef007c03b4019803e00620dbc01f1d4506b600f8ac68357007c64c41a9803e4f320cbc01f14a1064600f940a8217007c085418b803e23ba0c3c01f28f9060600f92a482fb007c45e4173803e230a0b2c01f11bd057e00f88cc8297007c46d413f803e23d209ac01f11a5049600f88f28227007c4704107803e2392082c01f118d03b600f88f681cf483420740df802a08b40314083874a543ca69405b80b60022031c0df007a1234250849f1a02002c09e8d08805b18d40318023005a21b480c8fdf0a8a007c07388ab25f216842b3808325962bfc03540e780c61a94016886d192a40640058fdf19f6402400b813f082210a413a8cfd1a0e43bc3fd8759000a34240e28cdf17f2039c661815902be33a2073c411282a340432c900080c700b44368c951fbe33ec8048017027e15147a5901b0b4a167c4bd8cfd1986104413a855300a2341c87787fb0eb250541fe8bfd1a0100b62ba8b3f05a6000c67480ed0c2206ac12f80051f26039c1348d09192a341c66786af0b5e04147a5910d19fa10442178cfb005a43bc14b89af0ff618ec31e87391e72018c2fd91fe820b04140d58269199e000c00280e71a0e3e4c64a854501da18443e7801f00460a9496580f104f603648ff8f430f8233f440190ef0a8633ea082c1ab04d2333c0738d071f26325407686110a8a007ca0b950f085e10a40118cfb19fa1eec15240f184d22b7a076c00501ce341c7c98c951a1206ac12f826903f6333c2d780ed07da33ea076c49f155d039e13a81aa81c7007c15340dfa02a33ea061c0c3053a03b2061c29d0c5e449c3a2846d0186037c7f981472612038c07d8035201e3e348e490370375038e00180df853a0a643179127295a1b5c36c859307260d440b9846915f1030e14e8f2d022502a6198833513a502460408fcd0692024405480cf05061de440e8299164e133486994c7149902a600f84cd11e902467e6834908ca02042668b06810302047e68349258d0216265803c81032b2c040831f08ca0234048808d08ca0edc00f80a9255a020418f80c30d320d1c06f83bd0fea1e04085808481bf18bc17a89448187020418f8465011a007c085816515c102ee03e8af88153020418f846522e60234048c01f02162b84a018aec811b007c47440859f062b82040c46501020edc3528bc7003e32647c58295010a042c0be408195d602040c34085898a23b2040c6990d462be2035c1390185016e002847e80af007c237404986ea0dbc1779472805f098c0f7401580d63b4c02b8e9f003e000c00a91c71dae04d40174015810a4a6402d8e351a0a01240fa80571d3e000c0568ed501020214760802d079a007c00e87fb011a1d5c07f809104be165c98b81ff216a0804005801505121484082825b1d020da4185814b04960b62048c0811a0a021476080571d3e02b476a801d00b638d404683cd03ea1fec01680490eae14ec048812509a902360428ec10102015c74f80ad1daa00743fd8759011a022c7658e571e9e447c22687851d8d024602b8e9f0102002c048808b2602395a048c00b007e0214760808100ae3a7c0568ed5003a1fec02d8e35009207d4001802d0a760f3426a80e70ead016e02b8e9f000601ac76980911f76147c02d8f53034e04e2048c0911a0a02041428e5700ae3a7c0568597010a3b0476a8c2d00164a64000c08b0a76000426a409180ae3a7c00190f522fe00bc76b406b810a3b0402b8e9f015a3b5404080911dae46b472b800300d6002c1349316812301ac005805723563a7a035c4ed024601aa042c05701a23a7a035c00b010202a403540819af6015c1838e9e80af015c0e0406b832208f202bc31f1f92021404084111f923b5c0d680571a0a007c44d8d7b004a466c76a8123130a))) (q (q (ReplayFast.packedGroup 6 0x3b404d81e50682117c58485db27ca0fcc2ba8436811f023c076407380e603c2041c073010505560398ae8803f01cc00f415380e6274202ac07300a905260398a18828b01cc0e6413d80e624da096c0732a1d037603980dc824f01cc0e2412580e60702091c0730359047e039898c823b01cca17410780e625f207ec07312f503de039923c81eb01cc97c40e380e64bba066c0730c1d03260398124818701cc553405780e6015a05fc073149502e60398b1c813f01cc543409b80e62c7a030c0610006026a030cfcd00e6237403084fd013e39740fc40b780e603f2057c07303710186013850d00c215c41dc40ab80e6038a04dc7030a1a4acc0454095863a24745028381073627ec8938a2c80030994000409180e64be428e404780e6011a044c85d06290206229823a80e70224001808900e63c5c122407388d218dc039808901a218d404083c7053a0a844f591d3140e02440f785d508ca081a040c07d010101ce31b86270112034412f8f2d23a6080429181ff002e02541a8803d155a2254a6d838721a612cc03940958c6a4d3c08c4093a92e06ba045c303028a010499240818102022680a81550e950206040834c80570b3c015408783760d14196407f8fce3d5a03ec4c9007901ce26d816a80a706f47854051841e097c0d44047804603f2015c02b04e602547e681e0805701cc007904f04163aac2158ea5079e35b48e48e2d03ea014402380531c9a022c7e491bb1d2e01ec739802b043d014e8ec8047a09e082c75584351d523ab436486ab008e00d4134822f040614840aa825b05e6449c0714047a09e10d47548ead0d561b248e48d6d041600d47b8822f04f2014c02381b70155011e75686ab1ada3aac2998ead1d563a5c37789d3027e01f45908611261249b40d69037008d01f612f82691d2e39342d7808b1eea215442d8f390eea090c885938906ae39cc36f807a80e71e44007c00f202a33aa007c00f041633da007c03d00e6003c67c849f0079003e09e800e80e71234678400f87ba003c03983dd00fd01ce1428072801f01ec675853b0e96021c67c80c919ea003c649807300fa07141348063216e02fc13382d3263a16041d8408780c601ec67580af010e324a03fc07f010f3e4c007407f80f633ac8e88cf909563d6c40087ff1096215c03182e70362098c1428ccc801f33ac00789db04e601eca8684ab19f1003e6608cf50ab607d4675853b079a276c139803b28522efc03d95092a1a0b4c6778cf90b5a21d43fd88051e8a1ea43c686410c7e003c66e8cf11aa6458203ec123059e33aa039cceb00fa048c167807d19d6324c66682650b5e01cc67c80c919ea022c29d85c91fd22abc7f08093218e1fec3ff8615031a06140c78f3910ae47fc9c080cd0da61dea03ecceb00e633e40648cf50a7601f43fd841f013501f603d807319f2324c666808b04ca3ce468d8357106e3374885806280e7333403e807300f501f66498ceb015e018a039c9c719ba00bc031406d8f2215441d482d6808f030c02080f71f9a01b48b9803d008e2a9c554904b1546117c2668aa0808f050409481e300de050c0b1878f1f4a1f5c0eb84cb028204a458d8a4d02ce13bc14880ab008d01ae939815e80b31d048904045804e1b2201cc039010e2b5201cc9bb00fa2b5c01c805915b100e6022904f020e2b2c4dd807300d600e4020806306f22a3c6fb407d808a413c0838acb137601cc035803900fa434c020846521aa0d1c6fb806280fb011456584cd15b1011601c810708be434c56883f3008a2b642348ad71376131c8f14045807a00e4035814103ba054c3518129008a2a3c0ad834715620aa495c926715b501ae01c8153020e07b40f1806b0e9a434c87484bb13b20fcc9538975247608b403e811f08d22b441b18ad680d7021456c4059820e412c2668acb08be2b42023c19502c500e601e822d12f2132c56c8697007211fc8759133019100e601e84c91596117c56884cb15b22a6c0a1810703c625e411689bb1bfe11a456b8f8306c6011c3be83f30aea1e4c21b934d27da2f4401c887d025202640a040318252055c09380890061011e0838ad71376412c0238ad900821072023c047020e08b49898ad6808f4f9409282e313a1011602284c115a90116234804521a619e41a680b8808b117c56b8ad1020e05040ef83f3045a0d8a021c0270e862254a6d914909a205dc2744041804e010402181b3047e011495d802301c6011c07e404380060106013804104160162020c027042251d436c86d70dba45cc09c93bf2856164c0118bc9069a22ac98d821d007900de1068140804f19d433b8205007e010c00b8027007a1d0c105870d1256229a013c66f0cea19dc37e80270bfe10e487a8c8c804f01040358027086a471c9d3402780821bf43838743004e17dc80a80f4804f19bc33a806b1f82010420880370e0e19dc8b986e70b5201fc05b825f017a005403180fd02722cac005856d004e250471b822b01a226bc71940b78cde19d47e081b880ff00149d3406b80d61d0c33a86fd08720b6498f82e90e0e13f47e6850d0036071415b406b88be010637e80571ffe0ba41f480370cee45cc035904f253100de33a866f006e010433b85ff1f8201fc0118b2b026a295451889a117462a1a020c04100ff19bc33a80370bfe0822020c04122e60502020c66f0cee) (ReplayFast.packedGroup 6 0x21ec18f8aff0d12085c11487310249008618f816b069e21ec7b282bd248a3d5c86982af080a420c4e381fb044a06d4010938b136501462fc8f1a809b072c294403b800e07ac028825f216e080498b85210a46016457f8ac1096200ec0264003800601ac04480c50d4a443412f810f04be2564033406b80d600240b3406b80d6000c3528f3080d7000c352910d02aa0144006858300f23adc035800915d901e60158cc880cf01446b9929904ce05a202fc26f00bd000e12f80ab209e02241e483c700f2019c028825f12b23cb4087800323a608040ff80af159e001c28f801303de102c8f780db06d5022612f81aa80b30164a1e4067805605ac00580890012059c886806713a502260048aed02ce097c055800b13a601ae015806a80f3097c02180aa80d70144006825f01aa000c00383991c6d019e028800d19922722006c25f0156083c12f80ab03e61d541508285001a3f348e9815900060134003803b847200ec0698e8304ca390201dc2391abe0b9c699400d84be02ac00681eb18f9003612f80af051602ac02c8f910a46147c8e894290076276c035800d012e061c0b68147262a0f4a006c25f13b650a4057828b051a3e4428f91d1050a019c006406b84be02bc145828d1f22147c8e894290076276c142819124ae088c033c311028d017e0a3800680b301640b88c7c80b30c1c07d8c7d03d603ca02ac003000d013e0f6817123ea224486d80cb048e4a9c160872b0e5a013c86e828f00be3c2ca2d82ed03e1013e06c908320f901161cd8014800f011422f800714da002c05c4007813e04d400380a302de2682003c04508be00245458a8300aa2a2439d800702fe0114208813503ce033c02c92e701d20f0c2e987f50fe61e043f5884d1f0641ac8f180e5004a012c88b8559009e1dba02ac73b026a2a0c06780550d4a0edc6c1806a800f2a0c0048a8b076e02ac1be873b026a033c00393191335001e39d8135019e07b402280670d4a1d34003831f00d60152003c171217a030495b9225212e001c06691411a8e073c17e406b826a1cec0228411216246149fb889d113e01bc0144067810a2a2202cc73b026a033c02ad31902a500a606785f90e82079c1d387f50fda1fcc3c087eb109a3e0c22890e300d215642e885cb21961634367884f00521d6434683fc808b29dc2648a84806f3fac00293be806b00ac007400b80163f32019c19907360062013c2910305002e01580270696002c22f800918922f3c3aa808b019a0a4485b40278016117c0f98755004600f41a594e5269a2bf43ea8693004e405444a843703263ec410a40278faa451c80a88e68017042c827834b065607cc004802300c6002c01e812b099229da005c31f001627540be89ab1342078c0a1839902c6262414887950bba265a005c00b01da04d40a580c9011a0e0c1cd83990b0a044c0a0810502e20a44204806a80170c7c005809f0186026c1cc814302924fb4148878f071602fa005c0ad063e002c013803305223cb2019c58503c600cc5558a81147500ce0a193ed0f2a1ee411a402795da2a8453b838302860e6c1cc8abb27da0504503811505221e3c11b88871485002e65d8cbd0b0a2a8407b8ba3081900268b9800919ce40540048fc90416002403391730e8e13f40058fcd20720de403c400ba026440c36b87088013002400180670a1a0024005901509fa009c0c492a71eca0d7c3058480804f019c004800b202a13f401383231129009e7e6804106520046015808900f5002e00591730145002e013807b001600247e69173028200e41bc839110f60bc41a7400980aa002432d802700b10026004803700aa01ec3a386c70089002602a803d00ce00cc2a184fd0e8e1cac3988011112a1344004803480ab00f403380330a8613f43a380bd112a0154398939f09a1015603384fd0066150c01e80bd112a082c28687470a861c2493686d705f60c24768842908b6173201bd173006d010e011910c8067019c0198057007a015401385c1269a4c3c9bd804280ab00cc0a640459f9a245a019c055008a00cc32d8059a2e63f340778059122e01ea077cfcd01de01ec1a0833a81df45cc7e681c7027a479c39e833f128102260ae800e8067019c02a804522e63f3410584fd09da40e40194055807a45cc0a0804108be022402a823101732a244d0809f1506412c09a408980ce13f41aa83510522510c1dc407788b24a6a033c07700821d1c94a80031f9a019c05b407780ce083c05b406780ee09d4033407780ce09cc38787470e1a1b64044822700ee3f3402091731f920bbc0e1821910f502260208747252901de0208747015a000c94a4067a3c202aa02cc977151101562658a1a806b45cc0b94033807a0504094803906f2132c05c813f15920162015c0350066471c033805505f200ac01e4055a1ea00ca01ac033238e3f340198055006a471c0e888070a9e472413480b7000a04943038233048100ce0198055848a3f340554033807a00cc3c88035155a225402a80ef0a4609e426e807680ab09a40198791112a3bac01a8055239208bc6ba808880ab1e449d180670056088444a8bc5028e415ca7880f91512015452d4033806a472413c8121006646940018fcd02461c9c87240558d5a01520b9c99505a905ae12f80aa82cf2bb42e9815482b7036405b415784f602da078cb210072)) (q (ReplayFast.packedGroup 6 0x1c05e8543001645cc13980550a8a0e2457f93c1226e16541348157001a01640368a990135003602a83890a8a02f42a18159026e040c0e989c500d1002e00380bd007201541c48269008e002c03f80970079002e05e8543020629bc0e981d900d1001e0058fcd000d002e13a800c800f001c13a800300163f24364400b800e09d4139802100164f0457f802b0082000c36493a7086e0e8c15580128017002c134802b000e09d402080030d9201847f3807705ad0086a24800b82ae00cc0228275000e09a4139800b0102405401580030d924e9c027803f0249002e0058157007200a4019804504d209cc015800704ea010400180370d92013c02b803f00a201f4033400b82ae00e40148033008a09d4001800704d200ac020802700fa01cc0248089011605e4091803b010e013c36440078016008413a826904e6001c0059173000600ac01a84110072055ca2480790029002e13a8007001609d4003800302020042003c02f000d0236046808e808f09ec02340498092001a04ac2d3025d024e13d814481173f04047406580ca001a02ec05d011d02260ba8006810f3d440034085811e08cc0034081811e41f4003407f811e0b4c54b407785a629a2039c2c3000d01b6303808e80c7035c047406185a64c9202cd08b011d015e441808e80a73f3c047404f85de001a026c2ed000d01160fe80068077086c047403383f6001a017c02b005200e419e81fb03fa09cc001802904d200cc01d82f905da00bc01fc4372056411c0408052802b35ac01280148077000c00840159ad6392c00a8ea11d2e47fc299915c806707ec0fe8f22804f000c036400b815200e2001c00d018a009c001800b0219000e013800b004e0154169800d00060f241e3835101764392001c009004e002c0068aed02aa01540018269005200cc00a808900c500ce014815505a621fc0b080330cbe160c9448d2a8007000c48e811f0089009e006805505a60e2405b874d00ae1b0c306808a80273c2c092400d80560c1c02683c9001a015416980d1086e004c11e808b004e474a009c2d3078e0344009803b086e09dc0278058802700fc98b813b0b6a0a440094059805210dc1e483c705a650f457f811b012a12c404382c900fe12142958afd03060a4402c404f81a20f241e382d30c2648ec8158faf0ae60b7c1e986e3061a0c3c14881db007e0c2404b857100b101361838389009a034421b800d00aa0b4c00481ed0e9a117c87489d9009e451c0d094e51892440c26b88e6809f07b402a82d3024e2bfc9e0903d016e0d3436180b3211501360688437001a01541698f0b24760d54026922121d10136006805505a60d54068843705be01cc0f6874d08be026422b82b2803f0b4c4994013957a073a006c01f078e003402a82d30099003600f800b01a210dc00f83c9010a003402a82d306a2013c8e9880704d2004c030920d00ed01862a7844f00c2024a027c055001a021400f802901a20b4c1e483c7012a013c0578269013a49b4893836b157a037204ec50305a6117c06e404f80aa0b4c00f83c706a2034421b800d052208040ff804f0a3e004c93e80e6812b0b6c04a826b014a0b9c62e822b19550256031822b197238e2026d31705220132042d1e1003f003402a82d3003e0d541a686990221007e0558039001a0154169831f06aa0104068801f086e0fcc034838f071a041c0c085db12e5003602a82d30272003402a82d301a2056421b8f0b247602141a48291005242dc0a482db0b060254034408581a210dc81593b91f5e0154169838929ca1af40454053a056014a03ac075005101f60cb805080d30674031404f850e0282018c0fd00360472014c02900160212014c15300720794042817d013a00c4831802900fa270a014c7f3109a1a940a98411112e226422f8029139500c600494df006202ac01c809d071e013c0034031801227540b5803903ca05f404f89890282226444b815320c61fd43cf87ed016e0e9c0518f9d014e01a4070803127a240944e791f51369029e01c81e502fa054c83187f50f0203ac0df82c50079028e00484f2813f00e404e83950281027600489d4810b02144e9404f809e02da028c33d001d00a60148050809b03440268abd0a51025e0688894811f057c05f80b7011e002c526810d2096290c22f8a46811f02dc005837313a501ae05b8f93203241f4092401b8852008c05b8097086a03ec01b8883052210d407d800504d2527401b820b0b321d34a1c85c708be027404782bb21d61a4c3a680410a8601ac28684e11f2e006c2b588a509fe243c2574097811e16642fa408f800a150c047802300be02ac05b81fb006e10a404b809b890a00f204bd37121a64c340a88250811f001402f949d0b321d3404e88f8805f003c975808f04563ae475b8e75005e393a047ce2f1c46386c0178e30811b03d41349109051d02262c1818a80f30e3c078406b801e305c0474067802a037c9684059944e13145114021807202a4003816b069e21ec02c8131026600840cf80b5034a420c42e815b03b5008601c80a9000e01641a1887b00420c7c0338f050daa3f2480a80c680cf00e4054800700b205ac1a7887b00420c7c09080b7026604c406b81a7029e217412480a7138e07f410c93eb07e20f6202cc0390152001c0b5834f00ce07ec02c406782d609cc1a74059816e) (ReplayFast.packedGroup 4 0x38001015a0014001400780aa0006015800101f50016a0c800180560014004800f04d209cc13a800700ea0034020800b15da000461f809480035124015800f0072055c1d3838f1ad63a8472580151d2e15d4109800100f50036015800f00ea0554014910d0316160c75b8d711c9e024c8ff87c1100600749bd8ea8801700cc01580050012003c03a826904e609d4003804100222bb401c815700b601740058d6b1d42392c74c802503ee47fc1e7804b0f8202c440180ff003a018c74b808d004d002e03a8029072a0df400c800d001500260048011800a3f32006c1ed2792271c81e400b80de0592004c039067a00a2002c007015a000c2a18043221a00140ab8dff25be09cc02a8091203e09a40468041226e159c02981d515fe4c34242801f00e200b2003c00700163f32003c007086a00240038213000e0014004800b0036017c2a2812d00623f2c0718017024a515c0ea80828013001c005801b0a8600140068011008a00cc134804d00720424071819b0052055c042806500d6048c2b3887b022e002403e88a5095d0046003800b003604b2006c0070016006c1348045025a04240ab808510f60042005c00b000e008c00380551f96005c096854525be03f408480bd0a8607a420181188017001c21a800725be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27481 : (runProg 6 (evenMask 217) (s27481,get4 s27481 0) p27481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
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
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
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
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h84 h88 h94 h102 h104 h106 h112
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s27481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u84 84),Z5367,(R (R u82 (R Z912 u81 81) 82) u84 84),(R (R u82 (R Z912 u81 81) 82) u84 84)⟩,⟨Z1796,Z6438,Z1796,Z1796⟩,⟨(R u127 Z2837 127),Z7143,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3864,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),Z5550,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),Z6703,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3014 u106 106),(R Z7585 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5060 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1356,Z1356⟩,⟨(R u112 Z2390 112),(R Z6833 u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3214⟩,⟨⟨Z676,(R Z5194 u84 84),Z676,Z676⟩,⟨Z1506,Z6087,Z1506,Z1506⟩,⟨Z2664,Z6992,Z2664,Z2664⟩,Z3397⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3697,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z966 u81 81) u84 84),Z5392,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u44 Z1833 44),Z6490,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2886,Z7305,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4593 u38 38) u102 102) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R (R Z5608 u38 38) u102 102),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R u44 Z2151 44),Z6728,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3062 127),(R Z7641 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z5086,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u12 Z1397 12),(R (R Z5816 u38 38) u102 102),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u113 Z2526 113),Z6862,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3247 63)⟩,⟨⟨Z704,(R (R (R Z5226 u38 38) u84 84) u102 102),Z704,Z704⟩,⟨Z1522,(R Z6127 u94 94),Z1522,Z1522⟩,⟨(R Z2696 u84 84),Z7053,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5453,Z1046,Z1046⟩,⟨(R Z1896 u38 38),Z6547,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7412 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4782 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1267,(R (R Z5677 u38 38) u102 102),Z1267,Z1267⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6767,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3115,(R Z7694 u94 94),Z3115,Z3115⟩⟩,⟨⟨Z512,Z5126,Z512,Z512⟩,⟨(R u12 Z1413 12),(R Z5986 u94 94),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u113 Z2569 113),Z6899,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z735 15),(R Z5267 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z6234,Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z7081,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3826,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,Z5522,Z1084,Z1084⟩,⟨(R u104 Z2062 104),Z6607,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2984,Z7452,Z2984,Z2984⟩⟩,⟨⟨Z354,(R (R Z4840 u38 38) u102 102),Z354,Z354⟩,⟨Z1300,(R (R Z5753 u38 38) u102 102),Z1300,Z1300⟩,⟨Z2330,Z6808,Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7746,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z5154,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1470,Z6031,Z1470,Z1470⟩,⟨(R u49 Z2610 49),Z6961,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3324⟩,⟨⟨(R u15 Z761 15),Z5316,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1734 u38 38),Z6314,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2788,(R Z7118 u94 94),Z2788,Z2788⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,Z5374,Z917,Z917⟩,⟨Z1813,Z6454,Z1813,Z1813⟩,⟨(R u127 Z2849 127),Z7151,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1159 88),(R (R Z5557 u38 38) u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,Z6711,Z2135,Z2135⟩,⟨Z3018,Z7596,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R (R Z5795 u38 38) u102 102),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6838 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3225 u94 94)⟩,⟨⟨Z685,(R (R (R Z5199 u38 38) u84 84) u102 102),Z685,Z685⟩,⟨Z1510,Z6095,Z1510,Z1510⟩,⟨Z2668,Z6999,Z2668,Z2668⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R Z5402 u106 106),Z979,Z979⟩,⟨(R u104 Z1850 104),(R Z6498 u94 94),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2897 104),Z7331,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z247,(R (R Z4615 u38 38) u102 102),Z247,Z247⟩,⟨Z1235,(R (R Z5623 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2155,Z6733,Z2155,Z2155⟩,⟨Z3082,Z7649,Z3082,Z3082⟩⟩,⟨⟨(R u12 Z472 12),Z5102,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1401,(R Z5850 u106 106),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6881,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z712,(R Z5237 u84 84),Z712,Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6138,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z7058,Z2700,Z2700⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1052,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1052,Z1052⟩,⟨(R Z1920 u102 102),Z6562,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2940 113),Z7422,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4792 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1282 u81 81),Z5700,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6777,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3121 u108 108),(R Z7704 u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5131 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,Z5994,Z1427,Z1427⟩,⟨(R u113 Z2573 113),(R Z6921 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z743 79),(R Z5275 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1650 88),Z6254,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,Z7104,Z2753,Z2753⟩,Z3540⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3830,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z5531,(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u112 (R u104 Z2073 104) 112),Z6623,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨Z2989,Z7467,Z2989,Z2989⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4859 u38 38) u102 102),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),(R (R Z5758 u38 38) u102 102),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2345 u111 111),(R Z6818 u94 94),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3182,Z7764,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5158 u38 38) u102 102) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1491,Z6043,Z1491,Z1491⟩,⟨(R u113 Z2624 113),Z6970,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3351⟩,⟨⟨(R u79 Z786 79),Z5330,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6339,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2801,(R Z7124 u94 94),Z2801,Z2801⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z937,Z5380,Z937,Z937⟩,⟨Z1818,Z6463,Z1818,Z1818⟩,⟨Z2859,Z7168,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u88 Z1210 88),(R Z5571 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 Z2140 44),Z6718,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u63 Z3037 63),Z7630,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5072 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1381,Z1381⟩,⟨(R u49 Z2509 49),Z6844,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R Z3229 u94 94)⟩,⟨⟨Z690,(R Z5209 u84 84),Z690,Z690⟩,⟨Z1514,Z6110,Z1514,Z1514⟩,⟨Z2673,Z7014,Z2673,Z2673⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3733,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5422 u38 38) u102 102),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 Z1857 104),(R Z6526 u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2902 104),Z7342,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z272 u38 38),Z4757,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1254,(R (R Z5654 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2205,Z6738,Z2205,Z2205⟩,⟨(R u44 Z3091 44),Z7677,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z491,(R (R Z5106 u38 38) u102 102),Z491,Z491⟩,⟨Z1405,Z5958,Z1405,Z1405⟩,⟨Z2541,Z6886,Z2541,Z2541⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z720 u94 94),(R Z5246 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6154,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2717 49),Z7069,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1063,Z5510,Z1063,Z1063⟩,⟨(R Z2002 u40 40),Z6571,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z7432,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4816,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1287 u81 81),(R (R Z5717 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,Z6783,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7722 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z5138,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6015,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6934,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u127 (R u112 Z3298 112) 127)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6286,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,Z7108,Z2764,Z2764⟩,Z3559⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3843,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u82 Z1109 82),Z5536,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2084,Z6663,Z2084,Z2084⟩,⟨Z2995,(R Z7567 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1324,Z5763,Z1324,Z1324⟩,⟨Z2358,Z6823,Z2358,Z2358⟩,⟨Z3196,Z7768,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5164 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1495 u94 94),Z6055,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2635 113),Z6979,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5342,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6402,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2805 u102 102),Z7128,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,(R (R Z5387 u38 38) u102 102),Z961,Z961⟩,⟨(R u44 Z1826 44),Z6479,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7172,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4219 u38 38) u84 84) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),Z5598,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u44 Z2147 44),Z6722,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3051 127),(R Z7634 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5077,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5805 u38 38) u102 102),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z6853,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3238 63)⟩,⟨⟨Z695,(R Z5222 u84 84),Z695,Z695⟩,⟨Z1518,Z6122,Z1518,Z1518⟩,⟨Z2687,Z7033,Z2687,Z2687⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5431,Z1025,Z1025⟩,⟨Z1871,Z6535,Z1871,Z1871⟩,⟨Z2912,(R Z7352 u94 94),Z2912,Z2912⟩⟩,⟨⟨Z290,(R Z4768 u84 84),Z290,Z290⟩,⟨Z1260,Z5662,Z1260,Z1260⟩,⟨(R (R Z2237 u108 108) u111 111),Z6744,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3106,Z7686,Z3106,Z3106⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5114,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1409,Z5978,Z1409,Z1409⟩,⟨(R u49 Z2546 49),Z6891,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z726 15),(R Z5258 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1618,Z6161,Z1618,Z1618⟩,⟨(R u113 Z2732 113),Z7074,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3814,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1072 u81 81),Z5518,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 Z2009 104),Z6591,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z7443 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4825,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1292,(R (R Z5723 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2326,Z6791,Z2326,Z2326⟩,⟨(R u127 Z3152 127),(R Z7732 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z5146,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1452,Z6023,Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6944,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3318⟩,⟨⟨(R u79 Z754 79),(R (R Z5292 u84 84) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2777 u38 38),Z7114,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3849,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u82 Z1121 82),Z5543,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2107,Z6691,Z2107,Z2107⟩,⟨Z3006,Z7577,Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4886 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u82 Z1334 82),(R Z5772 u106 106),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R Z2371 u48 48),Z6828,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3203,Z7839,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z658 79),(R Z5177 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1502,Z6063,Z1502,Z1502⟩,⟨Z2654,(R Z6983 u94 94),Z2654,Z2654⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5354 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,Z6418,Z1787,Z1787⟩,⟨(R u63 Z2814 63),Z7134,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u84 84),Z5368,(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1799,Z6442,Z1799,Z1799⟩,⟨(R u127 Z2841 127),Z7144,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3866,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R (R Z5551 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),Z6706,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3015 u106 106),(R Z7586 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5061 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1362,(R (R Z5791 u38 38) u102 102),Z1362,Z1362⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6835 u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3215⟩,⟨⟨Z679,(R Z5195 u84 84),Z679,Z679⟩,⟨Z1507,Z6090,Z1507,Z1507⟩,⟨Z2665,Z6995,Z2665,Z2665⟩,Z3399⟩⟩,⟨⟨⟨Z35,Z3699,Z35,Z35⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5397 u106 106),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z1834,Z6491,Z1834,Z1834⟩,⟨(R u104 Z2888 104),Z7320,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4595 u38 38) u102 102) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5617 u38 38) u102 102),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2152 44),Z6729,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3063 127),(R Z7642 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,Z5087,Z459,Z459⟩,⟨Z1398,(R Z5818 u106 106),Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6873,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z706,(R (R Z5228 u84 84) u106 106),Z706,Z706⟩,⟨Z1525,Z6130,Z1525,Z1525⟩,⟨(R Z2697 u84 84),Z7055,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3462⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3763,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1048,(R (R Z5464 u38 38) u102 102),Z1048,Z1048⟩,⟨Z1897,Z6555,Z1897,Z1897⟩,⟨(R u49 Z2927 49),Z7413,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4788,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1268,(R (R Z5678 u38 38) u102 102),Z1268,Z1268⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z6768 u94 94),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R Z3118 u108 108),(R Z7695 u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5127,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1414 12),(R Z5987 u94 94),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2570 113),Z6900,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5268 u38 38) u84 84) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1630 u24 24),Z6242,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),Z7095,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3827,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,(R (R Z5523 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u104 Z2063 104),Z6615,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2986,Z7458,Z2986,Z2986⟩⟩,⟨⟨Z364,Z4848,Z364,Z364⟩,⟨Z1301,(R (R (R Z5754 u38 38) u102 102) u106 106),Z1301,Z1301⟩,⟨Z2338,Z6812,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7755,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z586 12),Z5155,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1471,Z6038,Z1471,Z1471⟩,⟨(R u113 Z2621 113),Z6962,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3325⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5317,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1735 u38 38),Z6315,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2794,(R Z7119 u94 94),Z2794,Z2794⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,(R Z5375 u106 106),Z922,Z922⟩,⟨Z1814,Z6455,Z1814,Z1814⟩,⟨(R u127 Z2850 127),Z7159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3877,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R (R Z5558 u38 38) u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2137 44),Z6713,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3025 63),Z7604,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5066 u84 84) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1371,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1371,Z1371⟩,⟨(R u112 (R u104 Z2494 104) 112),Z6839,(R u112 (R u104 Z2494 104) 112),(R u112 (R u104 Z2494 104) 112)⟩,(R Z3226 u94 94)⟩,⟨⟨Z686,(R (R Z5201 u84 84) u106 106),Z686,Z686⟩,⟨Z1511,Z6098,Z1511,Z1511⟩,⟨Z2670,Z7000,Z2670,Z2670⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3726,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5415,Z980,Z980⟩,⟨(R u104 Z1851 104),(R Z6503 u94 94),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u88 Z2898 88),(R Z7332 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z261,(R (R Z4616 u38 38) u102 102),Z261,Z261⟩,⟨Z1247,(R (R Z5624 u38 38) u102 102),Z1247,Z1247⟩,⟨Z2156,Z6735,Z2156,Z2156⟩,⟨(R u44 Z3085 44),Z7650,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u12 Z475 12),Z5103,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u12 Z1402 12),Z5915,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u113 Z2534 113),Z6882,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3253 127)⟩,⟨⟨Z715,(R (R (R Z5238 u38 38) u84 84) u102 102),Z715,Z715⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6139,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z7065,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1053,(R (R Z5478 u38 38) u102 102),Z1053,Z1053⟩,⟨(R Z1922 u102 102),Z6563,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7423 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4799,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1283 u81 81),(R (R Z5708 u38 38) u102 102),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6780,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3122 u108 108),(R Z7709 u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z5132,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1433,Z5995,Z1433,Z1433⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6929,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1655 u94 94),Z6255,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2755,Z7105,Z2755,Z2755⟩,Z3542⟩⟩,⟨⟨⟨Z147,Z3831,Z147,Z147⟩,⟨(R u88 Z1105 88),Z5532,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u112 (R u104 Z2074 104) 112),Z6626,(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,⟨Z2990,Z7486,Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4861 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,(R (R Z5759 u38 38) u102 102),Z1318,Z1318⟩,⟨(R Z2347 u111 111),Z6819,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3188,Z7765,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5159 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1492,Z6050,Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R Z6971 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3352⟩,⟨⟨(R u79 Z787 79),(R (R Z5331 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6342,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2802 u102 102),(R Z7125 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5381,Z940,Z940⟩,⟨(R u44 Z1820 44),Z6470,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2860,Z7169,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1211 88),Z5587,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2144,Z6719,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7631,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z437 65),Z5074,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1382,Z1382⟩,⟨(R u49 Z2510 49),Z6845,(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3233 63)⟩,⟨⟨Z691,(R Z5210 u84 84),Z691,Z691⟩,⟨Z1515,Z6111,Z1515,Z1515⟩,⟨Z2678,Z7015,Z2678,Z2678⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z995 u24 24),Z5423,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1860,(R Z6530 u94 94),Z1860,Z1860⟩,⟨(R u88 Z2903 88),(R Z7343 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z273 u38 38),Z4758,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1256,(R Z5656 u106 106),Z1256,Z1256⟩,⟨Z2229,Z6739,Z2229,Z2229⟩,⟨Z3093,Z7683,Z3093,Z3093⟩⟩,⟨⟨Z502,(R Z5108 u106 106),Z502,Z502⟩,⟨(R u12 Z1406 12),Z5959,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2542 49),Z6888,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z721 u94 94),(R Z5247 u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6155,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2719 49),Z7070,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1064,Z5511,Z1064,Z1064⟩,⟨(R u104 Z2004 104),Z6579,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),(R Z7434 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4817 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,(R (R (R Z5718 u38 38) u102 102) u106 106),Z1288,Z1288⟩,⟨Z2303,Z6784,Z2303,Z2303⟩,⟨(R u63 Z3128 63),(R Z7727 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5139 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6018,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2594,(R Z6935 u94 94),Z2594,Z2594⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5283 u38 38) u84 84) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6290,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z7109,Z2768,Z2768⟩,Z3560⟩⟩,⟨⟨⟨Z160,Z3845,Z160,Z160⟩,⟨(R u88 (R u82 Z1114 82) 88),Z5540,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨Z2099,Z6666,Z2099,Z2099⟩,⟨Z2998,Z7568,Z2998,Z2998⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4873 u38 38) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u82 Z1328 82),(R Z5768 u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2367,Z6825,Z2367,Z2367⟩,⟨Z3197,Z7794,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z5171,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1496 u94 94),(R Z6058 u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2636 113),Z6980,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3376⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5350,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1765,Z6410,Z1765,Z1765⟩,⟨Z2806,Z7129,Z2806,Z2806⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z962,(R (R Z5388 u38 38) u102 102),Z962,Z962⟩,⟨(R u44 Z1827 44),Z6482,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7295,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z227 65),Z4323,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1222 88),(R (R Z5599 u38 38) u102 102),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u44 Z2148 44),Z6723,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u127 Z3056 127),(R Z7637 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z5078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R Z5809 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2518 49),Z6854,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3239 63)⟩,⟨⟨Z696,(R Z5223 u84 84),Z696,Z696⟩,⟨Z1519,Z6123,Z1519,Z1519⟩,⟨Z2690,Z7034,Z2690,Z2690⟩,Z3454⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3745,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1037,(R (R Z5434 u38 38) u102 102),Z1037,Z1037⟩,⟨(R Z1892 u38 38),Z6538,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2914 49),Z7360,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z294,(R Z4770 u84 84),Z294,Z294⟩,⟨Z1262,(R (R Z5663 u38 38) u102 102),Z1262,Z1262⟩,⟨(R (R Z2238 u108 108) u111 111),Z6745,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3108,Z7687,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5115,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u12 Z1410 12),Z5982,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u49 Z2547 49),Z6893,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5259 u38 38) u84 84) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1619,Z6162,Z1619,Z1619⟩,⟨(R u113 Z2733 113),Z7078,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3816,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1074 u81 81),Z5519,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 Z2010 104),Z6595,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,Z7444,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4829 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,(R (R Z5724 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2327,Z6792,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z7738,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u12 Z579 12),Z5147,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1454,Z6026,Z1454,Z1454⟩,⟨(R u49 Z2598 49),Z6945,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3319⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z5295 u84 84) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6306 u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2778 u38 38),Z7115,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3589⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3854,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R Z5544 u106 106),Z1129,Z1129⟩,⟨Z2108,Z6695,Z2108,Z2108⟩,⟨Z3009,(R Z7578 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u104 Z397 104),(R Z4887 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1337 u94 94),Z5777,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2372 u38 38) u48 48),(R Z6829 u94 94),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3208,Z7852,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),Z5190,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1503,Z6067,Z1503,Z1503⟩,⟨Z2655,(R Z6989 u94 94),Z2655,Z2655⟩,Z3393⟩,⟨⟨(R u82 Z907 82),Z5361,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1788,Z6419,Z1788,Z1788⟩,⟨(R u63 Z2815 63),Z7135,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5371,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1800,Z6446,Z1800,Z1800⟩,⟨(R u127 Z2846 127),Z7149,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨(R u88 Z1156 88),(R (R (R Z5552 u38 38) u102 102) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2133 u106 106),Z6707,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R Z7587 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5062 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R (R Z5793 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6836 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3217⟩,⟨⟨Z682,(R Z5197 u84 84),Z682,Z682⟩,⟨Z1508,Z6091,Z1508,Z1508⟩,⟨Z2666,Z6997,Z2666,Z2666⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R Z5400 u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u44 Z1838 44),(R Z6494 u94 94),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u88 Z2892 88),(R Z7321 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2153,Z6730,Z2153,Z2153⟩,⟨Z3071,Z7643,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z460 12),Z5090,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1399,(R Z5822 u106 106),Z1399,Z1399⟩,⟨(R u113 Z2528 113),Z6879,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z708,(R Z5235 u84 84),Z708,Z708⟩,⟨Z1553,Z6131,Z1553,Z1553⟩,⟨(R Z2698 u84 84),Z7056,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3464⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z1049,Z5465,Z1049,Z1049⟩,⟨(R Z1918 u102 102),Z6558,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2930 49),Z7415,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4789,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1277,(R (R Z5679 u38 38) u102 102),Z1277,Z1277⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6769,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3119,(R Z7696 u94 94),Z3119,Z3119⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5128,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1421,Z5990,Z1421,Z1421⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6917,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5270 u84 84) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),Z6246,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z7096 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3536⟩⟩,⟨⟨⟨Z139,Z3828,Z139,Z139⟩,⟨Z1086,Z5526,Z1086,Z1086⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6618,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z2987,Z7459,Z2987,Z2987⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4850 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1304,(R (R Z5755 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2339,Z6816,Z2339,Z2339⟩,⟨Z3175,Z7757,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z621 15),Z5156,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1473,Z6039,Z1473,Z1473⟩,⟨(R u113 Z2622 113),Z6968,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3327⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5328,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1736,Z6319,Z1736,Z1736⟩,⟨Z2797,(R Z7120 u94 94),Z2797,Z2797⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5376,Z924,Z924⟩,⟨Z1815,Z6458,Z1815,Z1815⟩,⟨(R u127 Z2852 127),Z7161,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),Z5563,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2138 44),Z6715,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u63 Z3030 63),Z7610,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5070 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1375,Z1375⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6840,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,(R Z3227 u94 94)⟩,⟨⟨Z688,(R Z5205 u84 84),Z688,Z688⟩,⟨Z1512,Z6099,Z1512,Z1512⟩,⟨Z2671,Z7006,Z2671,Z2671⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z5417,Z990,Z990⟩,⟨Z1854,(R Z6521 u94 94),Z1854,Z1854⟩,⟨(R u104 Z2899 104),Z7333,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z269 u38 38),Z4754,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1248,(R Z5636 u106 106),Z1248,Z1248⟩,⟨Z2189,Z6736,Z2189,Z2189⟩,⟨Z3086,Z7651,Z3086,Z3086⟩⟩,⟨⟨Z478,Z5104,Z478,Z478⟩,⟨Z1403,Z5954,Z1403,Z1403⟩,⟨(R u113 Z2537 113),Z6883,(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z718 u94 94),(R (R Z5240 u84 84) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6146,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),Z7066,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1057,(R (R Z5479 u38 38) u102 102),Z1057,Z1057⟩,⟨Z1977,Z6566,Z1977,Z1977⟩,⟨(R u113 Z2946 113),Z7424,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4804 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u81 81),Z5715,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6781,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3123 u108 108),(R Z7711 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z5136,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5999,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2575 113),Z6930,(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 (R u112 Z3296 112) 127)⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5278 u38 38) u84 84) u102 102) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6279,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2757,Z7106,Z2757,Z2757⟩,Z3553⟩⟩,⟨⟨⟨Z148,Z3832,Z148,Z148⟩,⟨(R u88 Z1106 88),(R (R Z5533 u38 38) u102 102),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6627,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z2991,Z7487,Z2991,Z2991⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4862,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u82 Z1322 82),(R (R Z5760 u38 38) u102 102),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2348,Z6820,Z2348,Z2348⟩,⟨Z3194,Z7766,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5162 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1493,Z6051,Z1493,Z1493⟩,⟨(R u113 Z2633 113),Z6972,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3357⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5334,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1761 u102 102),Z6346,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2803 u102 102),(R Z7126 u94 94),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R (R Z5382 u38 38) u102 102),Z941,Z941⟩,⟨Z1821,Z6471,Z1821,Z1821⟩,⟨Z2870,Z7170,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1212 88),(R (R Z5589 u38 38) u102 102),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2145,(R Z6720 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z7632,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5075,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R Z5802 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u49 Z2511 49),Z6846,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3234 63)⟩,⟨⟨Z693,(R Z5211 u84 84),Z693,Z693⟩,⟨Z1516,Z6118,Z1516,Z1516⟩,⟨Z2681,Z7026,Z2681,Z2681⟩,Z3436⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3737,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z996 u18 18) u24 24),Z5428,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u104 Z1863 104),(R Z6531 u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7350 u94 94),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z281,(R (R Z4759 u38 38) u102 102),Z281,Z281⟩,⟨Z1257,Z5657,Z1257,Z1257⟩,⟨Z2231,Z6740,Z2231,Z2231⟩,⟨Z3099,Z7684,Z3099,Z3099⟩⟩,⟨⟨(R Z506 u76 76),Z5109,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1407,Z5967,Z1407,Z1407⟩,⟨(R u49 Z2543 49),Z6889,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5249 u38 38) u84 84) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6158,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2727 113),(R Z7071 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1070 u81 81),(R (R Z5512 u38 38) u102 102),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u104 Z2006 104),Z6587,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R Z7436 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4818,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1289,(R (R Z5719 u38 38) u102 102),Z1289,Z1289⟩,⟨Z2304,Z6789,Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R Z7730 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z5141 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6019,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2595 49),Z6936,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 (R u112 Z3300 112) 127)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6291,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2774 u38 38),Z7110,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3847,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z5541,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨Z2104,Z6667,Z2104,Z2104⟩,⟨Z3002,Z7575,Z3002,Z3002⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4874 u38 38) u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u82 Z1329 82),(R Z5769 u106 106),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6826,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3198,Z7795,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z5175 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1497 u94 94),(R Z6059 u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,Z6981,Z2647,Z2647⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5352,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,Z6411,Z1770,Z1770⟩,⟨(R u63 Z2808 63),Z7131,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z5389 u38 38) u102 102),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1828,Z6486,Z1828,Z1828⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7296 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4385 u38 38) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1223 88),(R Z5601 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u44 Z2149 44),Z6725,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3057 127),(R Z7639 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5079 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5814 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u49 Z2524 49),Z6855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z697,(R Z5224 u84 84),Z697,Z697⟩,⟨Z1520,(R Z6125 u94 94),Z1520,Z1520⟩,⟨Z2694,Z7035,Z2694,Z2694⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,Z5443,Z1044,Z1044⟩,⟨(R Z1893 u38 38),Z6539,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2917 49),Z7395,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1264,Z5671,Z1264,Z1264⟩,⟨(R (R Z2240 u108 108) u111 111),Z6746,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3110,(R Z7688 u94 94),Z3110,Z3110⟩⟩,⟨⟨(R Z510 u106 106),Z5116,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u12 Z1411 12),Z5983,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u49 Z2549 49),Z6895,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z730 15),(R (R Z5261 u84 84) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1627 u24 24),Z6163,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),Z7079,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3817,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1075 u81 81),Z5520,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2029 u111 111),Z6598,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2972,Z7450,Z2972,Z2972⟩⟩,⟨⟨Z349,Z4838,Z349,Z349⟩,⟨Z1295,(R Z5736 u106 106),Z1295,Z1295⟩,⟨Z2328,Z6806,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z7739,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R (R Z5148 u38 38) u102 102),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1464,Z6027,Z1464,Z1464⟩,⟨(R u49 Z2607 49),Z6959,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3320⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5296 u84 84) u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1712,Z6310,Z1712,Z1712⟩,⟨(R Z2779 u38 38),Z7116,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3591⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3861,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1141,Z5546,Z1141,Z1141⟩,⟨Z2109,Z6698,Z2109,Z2109⟩,⟨(R Z3012 u106 106),(R Z7579 u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5057 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1341,Z5786,Z1341,Z1341⟩,⟨(R u112 Z2377 112),(R Z6830 u94 94),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3209⟩,⟨⟨Z669,Z5191,Z669,Z669⟩,⟨Z1504,Z6071,Z1504,Z1504⟩,⟨Z2656,(R Z6990 u94 94),Z2656,Z2656⟩,Z3394⟩,⟨⟨(R u82 Z908 82),Z5363,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1789,Z6426,Z1789,Z1789⟩,⟨(R u63 Z2826 63),Z7136,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R Z915 u81 81) 82),(R (R Z5373 u38 38) u102 102),(R u82 (R Z915 u81 81) 82),(R u82 (R Z915 u81 81) 82)⟩,⟨Z1812,(R Z6450 u94 94),Z1812,Z1812⟩,⟨(R u127 Z2847 127),Z7150,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z195 1),Z3874,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1158 88),(R (R Z5556 u38 38) u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),Z6710,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3017 u106 106),Z7595,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5063 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R (R Z5794 u38 38) u102 102),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6837 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3220⟩,⟨⟨Z683,(R Z5198 u84 84),Z683,Z683⟩,⟨Z1509,Z6094,Z1509,Z1509⟩,⟨Z2667,Z6998,Z2667,Z2667⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R Z5401 u106 106),Z978,Z978⟩,⟨(R u104 Z1845 104),(R Z6495 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7330,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z244,(R (R Z4600 u38 38) u102 102),Z244,Z244⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5622 u38 38) u102 102),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2154,Z6732,Z2154,Z2154⟩,⟨Z3073,Z7646,Z3073,Z3073⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5093 u38 38) u102 102),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u12 Z1400 12),(R Z5841 u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u113 Z2530 113),Z6880,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z710,(R Z5236 u84 84),Z710,Z710⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2699 u84 84),(R Z7057 u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1051,(R (R Z5473 u38 38) u102 102),Z1051,Z1051⟩,⟨(R Z1919 u102 102),Z6559,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2932 49),Z7421,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,(R (R Z4790 u38 38) u102 102),Z300,Z300⟩,⟨Z1280,(R Z5692 u106 106),Z1280,Z1280⟩,⟨(R u44 Z2256 44),Z6776,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R Z3120 u108 108),(R Z7702 u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z5129 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1424,Z5991,Z1424,Z1424⟩,⟨(R u113 Z2572 113),Z6920,(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 (R u112 Z3293 112) 127)⟩,⟨⟨(R u79 Z742 79),(R Z5271 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u88 Z1649 88),(R Z6250 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2750,Z7097,Z2750,Z2750⟩,Z3539⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,⟨Z1096,Z5529,Z1096,Z1096⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6619,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z2988,Z7466,Z2988,Z2988⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4858,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,(R (R Z5756 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2340,Z6817,Z2340,Z2340⟩,⟨Z3177,Z7758,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5157 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1490,Z6042,Z1490,Z1490⟩,⟨(R u113 Z2623 113),Z6969,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3328⟩,⟨⟨(R u15 Z766 15),Z5329,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1737 u38 38),Z6338,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2800 u102 102),(R Z7122 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5379,Z926,Z926⟩,⟨Z1817,Z6462,Z1817,Z1817⟩,⟨Z2855,Z7162,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1181,(R Z5569 u106 106),Z1181,Z1181⟩,⟨(R u44 Z2139 44),Z6716,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u63 Z3036 63),Z7611,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z429,(R Z5071 u84 84),Z429,Z429⟩,⟨Z1376,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1376,Z1376⟩,⟨(R u112 (R (R Z2503 u108 108) u111 111) 112),Z6842,(R u112 (R (R Z2503 u108 108) u111 111) 112),(R u112 (R (R Z2503 u108 108) u111 111) 112)⟩,(R Z3228 u94 94)⟩,⟨⟨Z689,(R Z5206 u84 84),Z689,Z689⟩,⟨Z1513,Z6106,Z1513,Z1513⟩,⟨Z2672,Z7008,Z2672,Z2672⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3730,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z5421,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u104 Z1856 104),(R Z6522 u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7341,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z270 u38 38),Z4756,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1251,Z5653,Z1251,Z1251⟩,⟨(R u44 Z2191 44),(R Z6737 u94 94),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),Z7657,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z484,Z5105,Z484,Z484⟩,⟨(R u12 Z1404 12),Z5955,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6885,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3256 127)⟩,⟨⟨Z719,(R Z5245 u84 84),Z719,Z719⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6147,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z7067,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1058,Z5509,Z1058,Z1058⟩,⟨(R Z2001 u40 40),Z6567,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),Z7431,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4813,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u81 81),Z5716,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u44 Z2263 44) u48 48),(R Z6782 u94 94),(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨(R u63 Z3125 63),(R Z7720 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),Z5137,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1442 u84 84),Z6007,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6933,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5280 u38 38) u84 84) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6282,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2762,(R Z7107 u94 94),Z2762,Z2762⟩,Z3557⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3842,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u82 Z1108 82),(R Z5535 u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6659,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2992,Z7488,Z2992,Z2992⟩⟩,⟨⟨(R u104 Z386 104),Z4866,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u82 Z1323 82),(R Z5761 u106 106),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2355,Z6821,Z2355,Z2355⟩,⟨Z3195,Z7767,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5163 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1494 u94 94),Z6054,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2634 113),Z6978,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩,⟨⟨(R u79 Z792 79),Z5341,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1762 u106 106),Z6347,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2804 u102 102),(R Z7127 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,(R (R (R Z5383 u38 38) u102 102) u106 106),Z960,Z960⟩,⟨Z1822,Z6478,Z1822,Z1822⟩,⟨(R Z2881 u24 24),Z7171,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4217 u38 38) u84 84) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1216 88),Z5597,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2146,Z6721,Z2146,Z2146⟩,⟨(R u127 Z3050 127),(R Z7633 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z441 65),Z5076,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5804 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2514 49),Z6847,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3235 63)⟩,⟨⟨Z694,(R (R (R Z5213 u38 38) u84 84) u102 102),Z694,Z694⟩,⟨Z1517,Z6121,Z1517,Z1517⟩,⟨Z2684,Z7031,Z2684,Z2684⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5430,Z1023,Z1023⟩,⟨(R Z1868 u108 108),Z6534,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7351 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z287,Z4767,Z287,Z287⟩,⟨Z1259,Z5661,Z1259,Z1259⟩,⟨(R (R Z2236 u108 108) u111 111),Z6742,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3101,Z7685,Z3101,Z3101⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5112,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u12 Z1408 12),Z5970,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u49 Z2544 49),(R Z6890 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 (R Z3263 u111 111) 127)⟩,⟨⟨(R Z723 u94 94),(R Z5257 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1606,Z6159,Z1606,Z1606⟩,⟨(R u113 Z2731 113),Z7072,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1071 u81 81),Z5515,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 Z2007 104),Z6590,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z7441 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4823,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R (R Z5722 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2318,Z6790,Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7731 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z567 12),Z5142,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨(R u49 Z2596 49),Z6943,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3317⟩,⟨⟨(R u79 Z752 79),(R (R Z5285 u84 84) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2776 u38 38),Z7112,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3572⟩⟩,⟨⟨⟨Z164,Z3848,Z164,Z164⟩,⟨(R u88 Z1118 88),(R (R Z5542 u38 38) u102 102),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2105,Z6670,Z2105,Z2105⟩,⟨Z3004,Z7576,Z3004,Z3004⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4875 u38 38) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1330,(R Z5771 u106 106),Z1330,Z1330⟩,⟨(R (R Z2370 u38 38) u48 48),Z6827,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3200,Z7817,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z5176 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1501,Z6062,Z1501,Z1501⟩,⟨Z2652,(R Z6982 u94 94),Z2652,Z2652⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5353,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,Z6414,Z1786,Z1786⟩,⟨(R u63 Z2811 63),Z7133,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5390 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u44 Z1832 44),Z6487,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7304,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4387 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5606,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R u44 Z2150 44),Z6727,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3061 127),(R Z7640 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z5081 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5815 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u113 Z2525 113),Z6861,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3244 63)⟩,⟨⟨Z702,(R Z5225 u84 84),Z702,Z702⟩,⟨Z1521,(R Z6126 u94 94),Z1521,Z1521⟩,⟨(R Z2695 u84 84),Z7036,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3456⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3747,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1045,(R (R Z5445 u38 38) u102 102),Z1045,Z1045⟩,⟨(R Z1894 u38 38),Z6546,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),Z7397,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4777 u84 84) u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1265,(R (R (R Z5673 u38 38) u102 102) u106 106),Z1265,Z1265⟩,⟨(R Z2241 u111 111),Z6747,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3112,(R Z7691 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5118 u38 38) u102 102),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1412,(R Z5985 u94 94),Z1412,Z1412⟩,⟨(R u113 Z2568 113),Z6898,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z732 15),(R Z5266 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1628 u24 24),Z6166,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),Z7080,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3823,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,Z5521,Z1076,Z1076⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6599,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨Z2978,Z7451,Z2978,Z2978⟩⟩,⟨⟨Z353,Z4839,Z353,Z353⟩,⟨Z1298,(R Z5737 u106 106),Z1298,Z1298⟩,⟨Z2329,(R Z6807 u94 94),Z2329,Z2329⟩,⟨(R u127 Z3163 127),Z7740,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),(R Z5150 u106 106),(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1465,Z6030,Z1465,Z1465⟩,⟨(R u49 Z2609 49),(R Z6960 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3321⟩,⟨⟨(R u15 Z760 15),(R Z5301 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u38 38),Z6311,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2781,Z7117,Z2781,Z2781⟩,Z3593⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3862,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1142,Z5548,Z1142,Z1142⟩,⟨Z2122,Z6702,Z2122,Z2122⟩,⟨Z3013,(R Z7580 u94 94),Z3013,Z3013⟩⟩,⟨⟨Z406,(R Z5059 u84 84),Z406,Z406⟩,⟨Z1343,Z5788,Z1343,Z1343⟩,⟨(R u112 Z2378 112),(R Z6831 u94 94),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3211⟩,⟨⟨Z671,(R Z5193 u84 84),Z671,Z671⟩,⟨Z1505,Z6079,Z1505,Z1505⟩,⟨Z2660,(R Z6991 u94 94),Z2660,Z2660⟩,Z3395⟩,⟨⟨(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R Z5364 u38 38) u102 102),(R (R u82 (R Z911 u81 81) 82) u84 84),(R (R u82 (R Z911 u81 81) 82) u84 84)⟩,⟨Z1791,Z6435,Z1791,Z1791⟩,⟨(R u127 Z2834 127),Z7142,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27481 ok27481)
