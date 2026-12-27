import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s38383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 891794097328144404) (lf 57349)) (node (lf 6912532487) (lf 918836589504331834) (lf 6912532487) (lf 6912532487)) (node (lf 43435877294091) (lf 7896107282434980642868) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803273) (lf 1004413779926663224) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 79174032212100) (lf 3244363) (lf 101160975794218) (lf 79174032212100)) (node (lf 8929061900174174208146) (lf 1008919579315667022) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 7896107289032050409536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 801715503818178568) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 3309941) (lf 8117450199120411656248) (lf 10403094675)) (node (lf 136901614297269) (lf 7896107262643771342864) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956933029609626) (lf 8265105227498765598796) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 891787498916200456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 1044943972181147718) (lf 15944730714125)) (node (lf 1663171) (lf 8265069172313467502620) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 1564684) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 909835981346619404) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3260715) (lf 882796790993469478) (lf 1204363)) (node (lf 7046750217) (lf 927847087293972544) (lf 7046750217) (lf 7046750217)) (node (lf 8043708269824413548682) (lf 9298086853637220974644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930661) (lf 1004418178778546244) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 15944059559947) (lf 3359063) (lf 7305739413381651562546) (lf 15944059559947)) (node (lf 12148170901) (lf 1117012567442522202) (lf 12148170901) (lf 12148170901)) (node (lf 134155184144532) (lf 8855365002464456196160) (lf 134155184144532) (lf 134155184144532)) (node (lf 13724936103172250566708) (lf 7453151213295266594824) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12147925139) (lf 3441021) (lf 990893079266000952) (lf 12147925139)) (node (lf 16845856923) (lf 9150666003643397701648) (lf 16845856923) (lf 16845856923)) (node (lf 123709890977997) (lf 9150548944137946316878) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615707) (lf 990866692060708872) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 918829992434565166) (lf 14093746258) (lf 270351)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 1004418175557320724) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 115455969345548) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3473719) (lf 9002839861568947552294) (lf 10000343173)) (node (lf 16040452263) (lf 918844288233209928) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849541) (lf 7527109351664846848054) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 1099000918181838922) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 3318163) (lf 108863597101106) (lf 5301723147)) (node (lf 101717107859607) (lf 7526974222785304559632) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9298239982621621616704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147507) (lf 891787497708011528) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 7748542345840383574084) (lf 14429905047)) (node (lf 16980123805) (lf 8855247889082935050268) (lf 16980123805) (lf 16980123805)) (node (lf 14832738461) (lf 9298240000213807661152) (lf 14832738461) (lf 14832738461)) (node (lf 68727732084845) (lf 1044926379994693644) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564823) (lf 918833290969448500) (lf 127550597431384) (lf 1564823)) (node (lf 8486466157489772093634) (lf 7896125293534955274286) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927751) (lf 122606687453222) (lf 7449927751) (lf 7449927751)) (node (lf 3285391) (lf 8560036929110215540756) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 9002956955159259398182) (lf 13355835527)) (node (lf 63225610018867) (lf 963882481382768716) (lf 63225610018867) (lf 63225610018867)) (node (lf 1071978770998050958) (lf 8855446061760190873654) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200706664) (lf 16375513183) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 11946262578) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 9150395787665754980368) (lf 4362543159) (lf 4362543159)) (node (lf 104575551798932480008470554) (lf 8855401035659521736776) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 7305739390291907379208) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028833030733832) (lf 1116982327450206224) (lf 1098986069003272260) (lf 10330573028833030733832)) (node (lf 11806492703664705568800) (lf 9298023790048298139676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695200) (lf 12818907144) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 891813885987192844) (lf 1056887) (lf 1056887))) (node (node (lf 10805813393) (lf 864791194952532022) (lf 10805813393) (lf 10805813393)) (node (lf 12101460469257547055112) (lf 8264961099116549947444) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584161895) (lf 1004410480989077554) (lf 7584161895) (lf 7584161895)) (node (lf 3195157) (lf 8560090972305744085012) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 9932832788) (lf 155659)) (node (lf 100617059360903) (lf 963877535123947578) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291233316286277107722) (lf 9150485879449511854132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 105015709204536) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 109960827576454) (lf 3359055) (lf 1098979471933243434) (lf 109960827576454)) (node (lf 31339638579221) (lf 981902377450422358) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443400389) (lf 9150485886046581620800) (lf 16443400389) (lf 16443400389)) (node (lf 16846315699) (lf 9126903816) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3375481) (lf 108863999754296) (lf 14161207443)) (node (lf 1116998273120780468) (lf 9298059812248247402512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725987057755) (lf 8265123241897275113548) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 909801898767892488) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164982626875818004) (lf 1116982328255512604) (lf 1044943972449714246) (lf 10478164982626875818004)) (node (lf 11953832472922519257092) (lf 8265123215508996046876) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925351) (lf 14965997580) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 1098987168514752524) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3457327) (lf 1098969576328478758) (lf 1597587)) (node (lf 7046897673) (lf 981890277923381312) (lf 7046897673) (lf 7046897673)) (node (lf 1679437) (lf 9150548929844295155764) (lf 1679437) (lf 1679437)) (node (lf 13429734148749317144652) (lf 1099000917779185732) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42332338626565) (lf 3277145) (lf 8560118010396182773810) (lf 42332338626565)) (node (lf 16443187381) (lf 1117015863829921888) (lf 16443187381) (lf 16443187381)) (node (lf 65426915254343) (lf 8265105220901695832128) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980549875) (lf 666607518889443336) (lf 16980549875) (lf 16980549875))) (node (node (lf 810733704834072708) (lf 3383707) (lf 8560280143281303289912) (lf 810733704834072708)) (node (lf 1581243) (lf 7084333436405832597532) (lf 1581243) (lf 1581243)) (node (lf 16980353243) (lf 9298276019115222040654) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 801722100888010764) (lf 8255135803) (lf 8255135803))) (node (node (lf 516111) (lf 963877534318641198) (lf 884824) (lf 516111)) (node (lf 56630687948871) (lf 7379562416274619760686) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693637) (lf 122605479493652) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 1044956066809085964) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1105927) (lf 3391803) (lf 8117450189224807006246) (lf 1105927)) (node (lf 1433745) (lf 981894683016511560) (lf 1433745) (lf 1433745)) (node (lf 14765629642) (lf 8043645207327418089526) (lf 14765629642) (lf 14765629642)) (node (lf 16040943791) (lf 1564760) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3473761) (lf 8560181060790966075442) (lf 9731956875)) (node (lf 135801968320663) (lf 6641611572038928285712) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426882121) (lf 8043699260418551283784) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986896983) (lf 74774038790152) (lf 7986896983) (lf 7986896983))) (node (node (lf 5972877333) (lf 900809545336029200) (lf 909834884116725828) (lf 5972877333)) (node (lf 1135012671697354908) (lf 7527091322972686172188) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 794719) (lf 122606687084582) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 344076) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8191210140627507527822) (lf 963869287243235380) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 8265105211006091182126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927463) (lf 122608700391466) (lf 16040927463) (lf 16040927463)) (node (lf 3457287) (lf 828743699055067156) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1122313) (lf 3342661) (lf 9003001991155533185062) (lf 1122313)) (node (lf 63225878470707) (lf 1008918477656555596) (lf 63225878470707) (lf 63225878470707)) (node (lf 63228026216531) (lf 8043645209526441345082) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 1099000918718709842) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784712) (lf 3342701) (lf 945853785531105330) (lf 1224996691971784712)) (node (lf 8120639543) (lf 7084387473004291375120) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 8855419050058031251528) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 8560117987306438590472) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 819744752848519196) (lf 1044942872938086468) (lf 6107144219)) (node (lf 17248559289) (lf 8043681221830785957916) (lf 17248559289) (lf 17248559289)) (node (lf 123709958095008) (lf 122604674023432) (lf 123709958095008) (lf 123709958095008)) (node (lf 974959) (lf 990893079265738764) (lf 974959) (lf 974959))) (node (node (lf 15101075617) (lf 918834390481076278) (lf 15101075617) (lf 15101075617)) (node (lf 128106595147973) (lf 8264979113515059462196) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 14966734898) (lf 7047258185) (lf 7047258185)) (node (lf 3375385) (lf 828743701202665492) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3309861) (lf 134150351650836) (lf 1138821)) (node (lf 1035923583015338118) (lf 1116999922454822970) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 8043699249423435006004) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 1098979471933300792) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812045835) (lf 3490127) (lf 1098986069003108394) (lf 1812045835)) (node (lf 64324987412501) (lf 1080981569252753494) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832672917) (lf 8043699256020504772672) (lf 14832672917) (lf 14832672917)) (node (lf 68727329415221) (lf 74774038544392) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 8117477220718175928376) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9150503874056812068880) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 8855446073854818779212) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 127552476479496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345243) (lf 810743601377476654) (lf 13556875338) (lf 14832345243)) (node (lf 13758963909) (lf 9298167905236374257692) (lf 13758963909) (lf 13758963909)) (node (lf 1990891) (lf 1004393986301149204) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 111057922768908) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 73733) (lf 3277107) (lf 801731999043043366) (lf 73733)) (node (lf 1342130966965346314) (lf 1008913531800387648) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 59929625469003) (lf 9150566944242804670516) (lf 59929625469003) (lf 59929625469003)) (node (lf 1957999) (lf 122608834773062) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474236461066) (lf 3391835) (lf 107764085456946) (lf 9887797112474236461066)) (node (lf 1499191) (lf 1117024659922944112) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8265123235300205346880) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712114405) (lf 7231871349203642138632) (lf 16712114405) (lf 16712114405))) (node (node (lf 450583) (lf 3539327) (lf 9003056044246666379320) (lf 450583)) (node (lf 16980074677) (lf 6715425576528734748700) (lf 16980074677) (lf 16980074677)) (node (lf 139103053766813) (lf 9150593984532266614870) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980598971) (lf 9932275724) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319055) (lf 1080959579020197934) (lf 134155183489116) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 8855301942174068244526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 827461) (lf 882796792805621798) (lf 827461) (lf 827461)) (node (lf 17248952545) (lf 1099005860212703244) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4764852231) (lf 3375425) (lf 108862791794726) (lf 4764852231)) (node (lf 16174669969) (lf 1080973872671359048) (lf 16174669969) (lf 16174669969)) (node (lf 12322920488879339946054) (lf 9298023804341949300790) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 14967079004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3162467) (lf 909824987169898546) (lf 13892706443)) (node (lf 9076653869361651826838) (lf 6862999522521609830416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288969) (lf 9298077857433082495048) (lf 6510288969) (lf 6510288969)) (node (lf 7986667575) (lf 7305712368694143107080) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155861) (lf 927831143100301328) (lf 127556503011396) (lf 5973155861)) (node (lf 516143) (lf 7379562406379015110684) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 666607518017028104) (lf 1843423) (lf 1843423)) (node (lf 16980599029) (lf 11945787404) (lf 16980599029) (lf 16980599029))) (node (node (lf 4362346525) (lf 1008913530995081268) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 8855446057362144362542) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 778282) (lf 16040911047) (lf 16040911047)) (node (lf 3293453) (lf 1098959680723828756) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1140924421) (lf 3260743) (lf 828760191729549354) (lf 1140924421)) (node (lf 100617462112403) (lf 1117004868713644108) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512451469747699730) (lf 8265042167208377647162) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 122610311331932) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 3441009) (lf 1044932977333436466) (lf 87970662170760)) (node (lf 466997) (lf 7600923328666862616592) (lf 466997) (lf 466997)) (node (lf 138003542139035) (lf 9298167929425630068808) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 7453367386077380771848) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698127515) (lf 900827138327379996) (lf 9002920943954426413126) (lf 14698127515)) (node (lf 17248559289) (lf 9298059818845317169180) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 1099000913752653832) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 891820483057057804) (lf 2105591) (lf 2105591))) (node (node (lf 434181) (lf 1008913531129298998) (lf 434181) (lf 434181)) (node (lf 127556839325892) (lf 7600923348458071916596) (lf 127556839325892) (lf 127556839325892)) (node (lf 8121032777) (lf 1004423675128807474) (lf 8121032777) (lf 8121032777)) (node (lf 3522841) (lf 7305793440084505690132) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 9003056024455457079316) (lf 1138823)) (node (lf 319497) (lf 900827140743299136) (lf 319497) (lf 319497)) (node (lf 120410416439435) (lf 9298077846437966217268) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 13153894463) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033517067) (lf 3227987) (lf 16375513130) (lf 5033517067)) (node (lf 11363716797751741530132) (lf 1135024766928781398) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 120960373522580) (lf 9298077853035035983936) (lf 120960373522580) (lf 120960373522580)) (node (lf 112434676557187077582389300) (lf 6567707497755597504520) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946329093) (lf 3219847) (lf 120958627840056) (lf 1946329093)) (node (lf 11585104751532957909018) (lf 8265123208911926280208) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718491165) (lf 9298239989218691383372) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410180968632) (lf 990866690986934280) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14832345237) (lf 837765199141748782) (lf 1098989367538155594) (lf 14832345237)) (node (lf 15369609413) (lf 7084360467899201519662) (lf 15369609413) (lf 15369609413)) (node (lf 1597603) (lf 1004413777510744084) (lf 1597603) (lf 1597603)) (node (lf 8658034801) (lf 15570108428) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7231952430489609371686) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 1116999922857476160) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132458639373) (lf 9298167918430513791028) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584210991) (lf 13557555274) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140973579) (lf 3539291) (lf 8560172053591711318066) (lf 1140973579)) (node (lf 93696104730989123407757334) (lf 1135043458626453624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 8855446067257749012544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549813) (lf 747672312182259720) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 783715955024183312) (lf 891820484265033796) (lf 12282159251)) (node (lf 1581237) (lf 7600869292068403839004) (lf 1581237) (lf 1581237)) (node (lf 139103322218701) (lf 9150593986731289870426) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846250171) (lf 882796790993436684) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269903) (lf 819754099167117364) (lf 115455969394770) (lf 1269903)) (node (lf 127008023060679) (lf 8265042160611307880494) (lf 127008023060679) (lf 127008023060679)) (node (lf 134155989721284) (lf 14966636582) (lf 134155989721284) (lf 134155989721284)) (node (lf 3187075) (lf 6789149498030877360148) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 120957419880486) (lf 10134560903)) (node (lf 16174817425) (lf 1117002671837872200) (lf 16174817425) (lf 16174817425)) (node (lf 131405532717255) (lf 9298059833138968330294) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 1564780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 115460666966066) (lf 7600842263877932630150)) (node (lf 3825655861) (lf 7896017190651223769104) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 8855365006862502707272) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 8560090965708674318344) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573015638220111880) (lf 1008895936393117712) (lf 945863681135755332) (lf 10330573015638220111880)) (node (lf 1564847) (lf 8043645193033766928412) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 860288693024784392) (lf 1843297) (lf 1843297)) (node (lf 17249050845) (lf 1044932977064558604) (lf 17249050845) (lf 17249050845))) (node (node (lf 794657) (lf 1116999922052169780) (lf 794657) (lf 794657)) (node (lf 57730333745221) (lf 9298276001523035996206) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 134153237332010) (lf 15503777959) (lf 15503777959)) (node (lf 3440913) (lf 7453286327881157722132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899086345) (lf 3457353) (lf 1098976173398310954) (lf 4899086345)) (node (lf 133603213631667) (lf 963883580894396494) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134419) (lf 9150593969139103825978) (lf 14430134419) (lf 14430134419)) (node (lf 7718199347) (lf 134153237332076) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 3539313) (lf 7453367412465659838520) (lf 5570207763)) (node (lf 8120705081) (lf 8855301925681393827856) (lf 8120705081) (lf 8120705081)) (node (lf 138003407790235) (lf 7896134317226884448332) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950812216) (lf 8560172030501967134728) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 927831143905607708) (lf 127556637229126) (lf 14698111115)) (node (lf 614467) (lf 8265060165114212745244) (lf 614467) (lf 614467)) (node (lf 942187) (lf 122607492284428) (lf 942187) (lf 942187)) (node (lf 2056439) (lf 990899676335603724) (lf 2056439) (lf 2056439))) (node (node (lf 3691372583) (lf 1135007172595253302) (lf 3691372583) (lf 3691372583)) (node (lf 127556839325832) (lf 8855301945472603127860) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 1099000916571226162) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473693) (lf 8560172037099036901396) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 909808494495481876) (lf 90117)) (node (lf 56628003266567) (lf 918841538850160698) (lf 56628003266567) (lf 56628003266567)) (node (lf 58829979639883) (lf 8043681235024925491252) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 12819300408) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 900799099506311300) (lf 3260747) (lf 990893079265738794) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 1080977171206242382) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832787653) (lf 8043681241621995257920) (lf 14832787653) (lf 14832787653)) (node (lf 16577880275) (lf 828737101985054728) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3342709) (lf 8560172056890246201400) (lf 12013707411)) (node (lf 136902151184567) (lf 8043681215233716191248) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956382669815962) (lf 8855401037858544992332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554745) (lf 891787500258377736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 18143888187405) (lf 1008895937198424092) (lf 108858899628102) (lf 18143888187405)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 778252) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 13288128524) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3309867) (lf 11140415526) (lf 1335435)) (node (lf 466953) (lf 927848738507571264) (lf 466953) (lf 466953)) (node (lf 8634004080183119200394) (lf 8043744285419708792884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 122608700555332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42332338626571) (lf 3424599) (lf 7453313365971596410930) (lf 42332338626571)) (node (lf 16443154611) (lf 1135026965952036954) (lf 16443154611) (lf 16443154611)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 81372987424776) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537312389) (lf 3506557) (lf 1044936275599753272) (lf 10537312389)) (node (lf 138001260109979) (lf 9298239956233342550032) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218715) (lf 9150593980134220103758) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 1044909887589253128) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 918841538044854318) (lf 134154512400466) (lf 221207)) (node (lf 47834058006599) (lf 8264952088618760306734) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 122605479329812) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 127550328864780) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 107763280150566) (lf 13221568645)) (node (lf 16040452239) (lf 927851487487967304) (lf 16040452239) (lf 16040452239)) (node (lf 120960038027460) (lf 7379562420672666271798) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194319) (lf 14094426194) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154239495) (lf 3375457) (lf 7748524321546269409330) (lf 3154239495)) (node (lf 135802102669479) (lf 8264843985735028801552) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 9298276011418640646208) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147495) (lf 9127149576) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 864780748316999696) (lf 909834882774548548) (lf 963870385950048390)) (node (lf 1482909) (lf 9150395794262824747036) (lf 1482909) (lf 1482909)) (node (lf 16980353181) (lf 9298276029010826690656) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 91266713174028) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1826967) (lf 918833285130903604) (lf 134148204101720) (lf 1826967)) (node (lf 7896134315035445444742) (lf 8265060175009817395246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449927719) (lf 1099000915765919782) (lf 7449927719) (lf 7449927719)) (node (lf 3293443) (lf 747678909252026388) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1044926379995103270) (lf 11208417415)) (node (lf 32439150206995) (lf 963882483530252364) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071978770998018190) (lf 7379562422871689527354) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194345) (lf 16376389748) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3244397) (lf 134152364916786) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 9297969740255699828752) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 9150548940839411433544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 101164197019656) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1134996725959720976) (lf 8560280149878373056580) (lf 1269787)) (node (lf 1441222253865320480) (lf 7527172387765978988572) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 12987084341976450662432) (lf 14966390792) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 909828284765110284) (lf 1056879) (lf 1056879))) (node (node (lf 12953329821) (lf 878307492667850806) (lf 12953329821) (lf 12953329821)) (node (lf 12101532526851584983048) (lf 8855256909476329340980) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8121032807) (lf 1004411580500721714) (lf 8121032807) (lf 8121032807)) (node (lf 3277077) (lf 801722104780570644) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3195173) (lf 120956211920916) (lf 548883)) (node (lf 127005875364007) (lf 1008908582051905594) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 9298059832039456702516) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 122607895248952) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 109960827576452) (lf 3408207) (lf 13153894442) (lf 109960827576452)) (node (lf 64325255864371) (lf 981902379597906006) (lf 64325255864371) (lf 64325255864371)) (node (lf 14161584277) (lf 9298059838636526469184) (lf 14161584277) (lf 14161584277)) (node (lf 16309182643) (lf 74772696367112) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3408249) (lf 8560181064089500958776) (lf 12013756563)) (node (lf 136351858475188) (lf 7896125277042280857616) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555816989) (lf 8855419052257054507084) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10478164982626875817996) (lf 1116999920441557020) (lf 1098987168515063878) (lf 10478164982626875817996)) (node (lf 97926681079912863791333380) (lf 9298140883638609985564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 127556167467020) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 13556596748) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 7231925408891845099558) (lf 7158066364012550996100)) (node (lf 1333122668064718856) (lf 981891934036115520) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 51132458688581) (lf 9298122882434240004148) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314408012) (lf 13289119814) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42333143965709) (lf 3293529) (lf 828760195219259442) (lf 42333143965709)) (node (lf 134702591025301) (lf 1117015865977405536) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151174) (lf 8855401031261475225664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662517) (lf 9002677715489687502856) (lf 16443662517) (lf 16443662517))) (node (node (lf 1237015) (lf 3408255) (lf 990893080339775544) (lf 1237015)) (node (lf 12953542813) (lf 7527055294175667142684) (lf 12953542813) (lf 12953542813)) (node (lf 14832853149) (lf 8265123247394833252438) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 828743699054886924) (lf 16980599027) (lf 16980599027))) (node (node (lf 86441664369572614215221262) (lf 981880387217866798) (lf 16375513176) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 7527136368864564609070) (lf 56630687883271) (lf 56630687883271)) (node (lf 893029) (lf 1099000914557960212) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 120953527566348) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1543577607) (lf 3506491) (lf 8560172046994641551398) (lf 1543577607)) (node (lf 1974447) (lf 1008916278633300040) (lf 1974447) (lf 1974447)) (node (lf 120960038027460) (lf 8265006136212335362102) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 778328) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3490145) (lf 9002902918560800620594) (lf 9731956871)) (node (lf 7010591510958326464662) (lf 7084333429808762830864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 8265060189303468556360) (lf 5973401673) (lf 5973401673)) (node (lf 7986896951) (lf 1098953083654062088) (lf 7986896951) (lf 7986896951))) (node (node (lf 5972959253) (lf 900827137522073616) (lf 115461874925636) (lf 5972959253)) (node (lf 532543) (lf 8264961085922410414108) (lf 532543) (lf 532543)) (node (lf 778331) (lf 122607492390962) (lf 778331) (lf 778331)) (node (lf 14020102025499227619420) (lf 828760191729549324) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1318945) (lf 963877534721294388) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8855401021365870575662) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 122608834625578) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 9932455956) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1140924423) (lf 3162439) (lf 1044926380263669798) (lf 1140924423)) (node (lf 11289920813158069854226) (lf 1008918479804039244) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 50033618214931) (lf 8265006138411358617658) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986913395) (lf 122610311200856) (lf 7986913395) (lf 7986913395))) (node (node (lf 1224996691971768328) (lf 3285391) (lf 9002956961756329164850) (lf 1224996691971768328)) (node (lf 4362543157) (lf 7379535378184181071888) (lf 4362543157) (lf 4362543157)) (node (lf 121510733439131) (lf 9298140907827865796680) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393817) (lf 828737105475076104) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 6107389979) (lf 878301993364799516) (lf 9003056050843736145988) (lf 6107389979)) (node (lf 1581217) (lf 8265042150715703230492) (lf 1581217) (lf 1581217)) (node (lf 1153045214564941984) (lf 1004423672310235144) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 1044936275599491084) (lf 909375) (lf 909375))) (node (node (lf 1008911880453062800) (lf 918841538581725238) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 110514274869385) (lf 8855274923874838855732) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 1004418177570586674) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408153) (lf 8560117993903508357140) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 81371108933652) (lf 1204357)) (node (lf 1035927981061849222) (lf 1135009371618508858) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221707) (lf 8265060178308352278580) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266859) (lf 1099000916973879352) (lf 8255266859) (lf 8255266859))) (node (node (lf 2885787659) (lf 3539279) (lf 13556596778) (lf 2885787659)) (node (lf 3825639445) (lf 1080981571400237142) (lf 3825639445) (lf 3825639445)) (node (lf 16443482261) (lf 8265060184905422045248) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867109) (lf 1098953083653816328) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 3506553) (lf 909828287046959160) (lf 1220629)) (node (lf 32439015923739) (lf 9298077826646756917264) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057741) (lf 9150593979034708475980) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284664) (lf 9127690248) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805813397) (lf 810743594935025710) (lf 945866979670638666) (lf 10805813397)) (node (lf 112713432342661) (lf 9150666010240467468316) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 860285395295158292) (lf 1925283) (lf 1925283)) (node (lf 8658067569) (lf 14093533196) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 8117369124431514189862) (lf 4630585349)) (node (lf 1433647) (lf 1080969474624847936) (lf 1433647) (lf 1433647)) (node (lf 51132458688525) (lf 9298140896832749518900) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211051) (lf 1004423676470984774) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887797112474035109892) (lf 3440987) (lf 7748515314347014651954) (lf 9887797112474035109892)) (node (lf 31339772796967) (lf 1117024662070427760) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8855419045659984740416) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641205941) (lf 91268592222216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 712727) (lf 95668450910254) (lf 1098979471933669432) (lf 712727)) (node (lf 1532061) (lf 7084360458003596869660) (lf 1532061) (lf 1532061)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 16846315739) (lf 81369766199308) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564833) (lf 1116988376039227438) (lf 15570141288) (lf 1564833)) (node (lf 118211393167559) (lf 9150449847353957941294) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443580645) (lf 1004410480183771174) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 134148204101644) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 9002920926362240368678) (lf 4765048839)) (node (lf 1581201) (lf 1080973869248479299) (lf 1581201) (lf 1581201)) (node (lf 12322920488879339945998) (lf 7527172402059630149686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 15570821224) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3195235) (lf 8117477217419641045042) (lf 11745222791)) (node (lf 9076653868811560468630) (lf 7084360451406527102992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 7896134315027861192776) (lf 8120967257) (lf 8120967257)) (node (lf 113038991888536552793096246) (lf 97865662087176) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5972959241) (lf 963859940119330832) (lf 13154222148) (lf 5972959241)) (node (lf 1581247) (lf 7527136358968959959068) (lf 1581247) (lf 1581247)) (node (lf 1827035) (lf 1004384089891045384) (lf 1827035) (lf 1827035)) (node (lf 16980599005) (lf 945853783786012684) (lf 16980599005) (lf 16980599005))) (node (node (lf 6509830173) (lf 1080962874132160564) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745223) (lf 9150593962542034059310) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 1826858) (lf 16040911015) (lf 16040911015)) (node (lf 3326221) (lf 6789203541226405904404) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1140924421) (lf 3293511) (lf 882803388063301674) (lf 1140924421)) (node (lf 133602945179827) (lf 1117004870861127756) (lf 133602945179827) (lf 133602945179827)) (node (lf 12470512453668770955282) (lf 8855337977568157040698) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 1099000919389798492) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3457393) (lf 9003056040948131495986) (lf 1204243)) (node (lf 8120639541) (lf 7896071233846752313360) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 9150666034429723279432) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528305946681) (lf 107761266884616) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550627475) (lf 918823944650850332) (lf 115462009143366) (lf 12550627475)) (node (lf 1597507) (lf 7600977378459460927516) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 105013292728332) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 909834881834975244) (lf 2105583) (lf 2105583))) (node (node (lf 827445) (lf 1080963977066709046) (lf 827445) (lf 827445)) (node (lf 110514207752328) (lf 7896071253637961613364) (lf 110514207752328) (lf 110514207752328)) (node (lf 108807751488355205487820872) (lf 1044940128856637490) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375389) (lf 107762072190996) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1098959680724369428) (lf 1204359)) (node (lf 860199) (lf 918839888039215168) (lf 860199) (lf 860199)) (node (lf 129206509461643) (lf 7896134304032744914996) (lf 129206509461643) (lf 129206509461643)) (node (lf 137454927306954) (lf 13154902084) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 13624270987) (lf 3277139) (lf 127550328864810) (lf 13624270987)) (node (lf 12416622771) (lf 1008926174237950042) (lf 12416622771) (lf 12416622771)) (node (lf 134155184259220) (lf 7896134310629814681664) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250681396) (lf 6789068426640514777096) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 3557007381) (lf 3375485) (lf 127555697705016) (lf 3557007381)) (node (lf 11585104751532957843482) (lf 8855419019271705673744) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12839492374438441861196) (lf 9298276018015710412876) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2056315) (lf 1044909887320686600) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084564) (lf 864786796906020910) (lf 990902975944425546) (lf 990879889489084564)) (node (lf 13758931077) (lf 7379508373079091216430) (lf 13758931077) (lf 13758931077)) (node (lf 8929278100447367282850) (lf 12819005460) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 884748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 172037) (lf 3359031) (lf 101166210285606) (lf 172037)) (node (lf 11142328850567594852366) (lf 1135012670153392192) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 9150666023434607001652) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927727) (lf 14966931530) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 3178845) (lf 882803390747803698) (lf 1140973575)) (node (lf 101717107957927) (lf 6641530507245635469328) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 9150593972437638709312) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443547829) (lf 9002758780282980319240) (lf 16443547829) (lf 16443547829))) (node (node (lf 14429642899) (lf 810737552788455440) (lf 891820485607211076) (lf 14429642899)) (node (lf 16980123829) (lf 7896017197248293535772) (lf 16980123829) (lf 16980123829)) (node (lf 123709890863261) (lf 9298167939321234718810) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846119099) (lf 11140382732) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564827) (lf 864790095440904244) (lf 1098993765584830546) (lf 1564827)) (node (lf 118210990497927) (lf 8855337970971087274030) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 1004418176765280294) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 127554489745446) (lf 11208302727)) (node (lf 131954281660560) (lf 1135017070347386952) (lf 131954281660560) (lf 131954281660560)) (node (lf 131405532717199) (lf 8265060179407863906358) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 884831) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1187857) (lf 3342691) (lf 11946098738) (lf 1187857)) (node (lf 3825655861) (lf 8043591143241168617488) (lf 3825655861) (lf 3825655861)) (node (lf 51133398278219) (lf 9298086864632337252424) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 801715507710803976) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028833030750228) (lf 1008913528579162128) (lf 990899676335767620) (lf 10330573028833030750228)) (node (lf 1581121) (lf 8265006121918684200988) (lf 1581121) (lf 1581121)) (node (lf 12987084341976450695256) (lf 1004403881100640264) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980549853) (lf 97863783038988) (lf 16980549853) (lf 16980549853))) (node (node (lf 4362346513) (lf 1135006073083625524) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 7084369478396991160372) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 134155384815658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457297) (lf 97866467393556) (lf 3457297) (lf 3457297)))) (node (node (node (lf 598025) (lf 3490121) (lf 882806686598234154) (lf 598025)) (node (lf 6863008549520194945170) (lf 963883583041880142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16309248211) (lf 9150666026733141884986) (lf 16309248211) (lf 16309248211)) (node (lf 16577896691) (lf 134155384815724) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570256915) (lf 3178869) (lf 107764488110136) (lf 5570256915)) (node (lf 8120705081) (lf 9150449830861283524624) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029675210) (lf 8265069198701746569292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643491687329514818043960) (lf 882780301003620360) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 963859940924637212) (lf 13288439878) (lf 14698373275)) (node (lf 680003) (lf 8855355975473992138780) (lf 680003) (lf 680003)) (node (lf 942147) (lf 122607894986764) (lf 942147) (lf 942147)) (node (lf 2056431) (lf 1044942872669356044) (lf 2056431) (lf 2056431))) (node (node (lf 6912598055) (lf 1135014320695902262) (lf 6912598055) (lf 6912598055)) (node (lf 127556839309448) (lf 9150449850652492824628) (lf 127556839309448) (lf 127556839309448)) (node (lf 136905372803301) (lf 1004410481391730744) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490077) (lf 9002893894868871446548) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 909808495837659156) (lf 155653)) (node (lf 56628540137479) (lf 927843788759089210) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033081278475) (lf 8265042163909842763828) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461640) (lf 14966784056) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 900799099506311300) (lf 3293515) (lf 1044936275599491114) (lf 900799099506311300)) (node (lf 1482805) (lf 1117005970372755534) (lf 1482805) (lf 1482805)) (node (lf 16443482323) (lf 8265042170506912530496) (lf 16443482323) (lf 16443482323)) (node (lf 16577880243) (lf 882780298318807048) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 3252619) (lf 882806689282687032) (lf 14161191059)) (node (lf 136902151184565) (lf 8855337954478412857360) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 9150548943038434689100) (lf 1810525) (lf 1810525)) (node (lf 136905775456441) (lf 9002902895471056437256) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 1098987168514900038) (lf 51129237020685)) (node (lf 1613893) (lf 8043744272225569259548) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1826828) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 1044943972181000204) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3326251) (lf 990883183660974118) (lf 1597579)) (node (lf 860217) (lf 963875884313002048) (lf 860217) (lf 860217)) (node (lf 8634058123378647646346) (lf 8265105214304626065460) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824881924623630630988) (lf 1004423676336767044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143932939) (lf 3473751) (lf 101167015591986) (lf 42333143932939)) (node (lf 134702322573461) (lf 1080987066810892384) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587207) (lf 9298086860234290741312) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712114419) (lf 666607517547266056) (lf 16712114419) (lf 16712114419))) (node (node (lf 12147990677) (lf 3539325) (lf 101162318233656) (lf 12147990677)) (node (lf 1126004372998078618) (lf 9298275985030361579536) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890977949) (lf 9298167932724164952142) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255332443) (lf 9003056017858387312648) (lf 8255332443) (lf 8255332443))) (node (node (lf 221199) (lf 927837191689322542) (lf 14764703832) (lf 221199)) (node (lf 56630151028807) (lf 9150395804158429397038) (lf 56630151028807) (lf 56630151028807)) (node (lf 860261) (lf 1004423673115541524) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 7248478220) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 7748515307749944885286) (lf 13221666949)) (node (lf 1071961176664227982) (lf 963880282359513160) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120960038027460) (lf 7527136373262611120182) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 14093639762) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3408225) (lf 891810588660383794) (lf 5301723143)) (node (lf 100617327796375) (lf 8855139796094808195088) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 7600977402648716738632) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147479) (lf 74772696612872) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675913) (lf 864770297789153296) (lf 8117477227315245695044) (lf 1543675913)) (node (lf 2072757) (lf 9297969746852769595420) (lf 2072757) (lf 2072757)) (node (lf 9298167940976811278492) (lf 9298276037806919712880) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 1098969576328445964) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564815) (lf 918841538447507508) (lf 1044956067077619804) (lf 1564815)) (node (lf 8486430125394151096454) (lf 9150503890549486485550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798663) (lf 122607492284458) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 9002758786880050085908) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 91266713583654) (lf 13355901063)) (node (lf 63225878454323) (lf 981896879892283468) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 7527136375461634375738) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952553) (lf 1004423677276291154) (lf 17248952553) (lf 17248952553))) (node (node (lf 1224988445433233416) (lf 3260781) (lf 945853784188928050) (lf 1224988445433233416)) (node (lf 466999) (lf 7084369458605781860368) (lf 466999) (lf 466999)) (node (lf 104576584825608357357895706) (lf 9298122893429356281928) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 828737104132898824) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378259) (lf 783715955829489692) (lf 990899677409542212) (lf 1946378259)) (node (lf 1581241) (lf 7600959364060951412764) (lf 1581241) (lf 1581241)) (node (lf 141302345474209) (lf 1004418174752014344) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007735) (lf 12348489740) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 900819991971561526) (lf 15100813469) (lf 15100813469)) (node (lf 12101532535098123534344) (lf 9150404814656219037748) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642341) (lf 12819251250) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 7231952420594004721684) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227941) (lf 127553281785876) (lf 9518817189505810874372)) (node (lf 819750800901554310) (lf 1008913531397734458) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206509478091) (lf 7600977391653600460852) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1044940129259290680) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3440975) (lf 945863679390810154) (lf 1138699)) (node (lf 3557187605) (lf 1008923975214694486) (lf 3557187605) (lf 3557187605)) (node (lf 16443400341) (lf 7600977398250670227520) (lf 16443400341) (lf 16443400341)) (node (lf 9224480056519836713138) (lf 990866690986311688) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 3424633) (lf 111063023042616) (lf 14161240211)) (node (lf 136352328261814) (lf 8265060158517142978576) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718605901) (lf 9150566957436944203852) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185273) (lf 9127526408) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361557) (lf 1134996726765027356) (lf 13556711498) (lf 10537361557)) (node (lf 11953940559313576148996) (lf 8855446047466539712540) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892547) (lf 134153237331980) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 945866977925742604) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1089541) (lf 3522863) (lf 97867675353126) (lf 1089541)) (node (lf 1342104577880973322) (lf 1008911880586788928) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 59928551710789) (lf 8265123228703135580212) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788191944845590604) (lf 14966898758) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 81000833945388945089052676) (lf 3342681) (lf 7305793456577180106802) (lf 81000833945388945089052676)) (node (lf 16443154581) (lf 1135030262339436640) (lf 16443154581) (lf 16443154581)) (node (lf 103366625961301253300994070) (lf 9150548936441364922432) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028069) (lf 747672307753074696) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 188435) (lf 3473791) (lf 9003002001051137835064) (lf 188435)) (node (lf 1532085) (lf 8264925057125391384604) (lf 1532085) (lf 1532085)) (node (lf 139103053766861) (lf 9150566962934502342742) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599019) (lf 882786895388639244) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319067) (lf 1008901984982138926) (lf 127558113624156) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 8043645202929371578414) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852564549) (lf 1004400584578973734) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 1098999263142838284) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 882796793678037030) (lf 4764803079)) (node (lf 12953444497) (lf 1008916274136809539) (lf 12953444497) (lf 12953444497)) (node (lf 14765629636) (lf 8855301946572114755638) (lf 14765629636) (lf 14765629636)) (node (lf 16040911023) (lf 1826904) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3514795) (lf 111062620389426) (lf 13892722831)) (node (lf 9076653869361651925158) (lf 9150368766067990708240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901719) (lf 8855355999663247949896) (lf 8120901719) (lf 8120901719)) (node (lf 7986798679) (lf 6789203534629336137736) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825377289) (lf 918823943845543952) (lf 13154058308) (lf 3825377289)) (node (lf 516155) (lf 7084387479601361141788) (lf 516155) (lf 516155)) (node (lf 778327) (lf 666607515869544456) (lf 778327) (lf 778327)) (node (lf 14020102025499227553884) (lf 882803388063301644) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270365) (lf 981891933230809140) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 9150548926545760272430) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257863) (lf 122609103093802) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 81369766379540) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1140924423) (lf 3211591) (lf 9003056034351061729318) (lf 1140924423)) (node (lf 11289920815357093109778) (lf 1080976071694614604) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470512453668972421186) (lf 9150449853951027707962) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255348851) (lf 14966161496) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 3375473) (lf 97863783350322) (lf 9731956873)) (node (lf 4362543157) (lf 7379562399781945344016) (lf 4362543157) (lf 4362543157)) (node (lf 138003542139083) (lf 8855446071655795523656) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440295513) (lf 9002839845076273135624) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537361555) (lf 864780749122306076) (lf 1098986069003436100) (lf 10537361555)) (node (lf 2105537) (lf 8855337961075482624028) (lf 2105537) (lf 2105537)) (node (lf 1153045214564941984) (lf 1044940126038065160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 101162317971468) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1368227) (lf 981891933365026870) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 7379562419573154644020) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121098345) (lf 122607492595762) (lf 8121098345) (lf 8121098345)) (node (lf 3424537) (lf 828743702544842772) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1098959680724205588) (lf 1335429)) (node (lf 8486322024707295297670) (lf 900825489529700416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243915) (lf 8855355988668131672116) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 1004411581708681284) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3162451) (lf 720938) (lf 5033271307)) (node (lf 7852204085) (lf 1117010368419266646) (lf 7852204085) (lf 7852204085)) (node (lf 16443285653) (lf 8855355995265201438784) (lf 16443285653) (lf 16443285653)) (node (lf 68727597867061) (lf 6124985639985762959368) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1946329107) (lf 3539321) (lf 115461069619256) (lf 1946329107)) (node (lf 67623924949035) (lf 8265105194513416765456) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555702301) (lf 9298167931624653324364) (lf 53332555702301) (lf 53332555702301)) (node (lf 1121531563521933496) (lf 134149546344456) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506840682645) (lf 819750800632234030) (lf 9002956974950468698186) (lf 121506840682645)) (node (lf 15369576645) (lf 9298275991627431346204) (lf 15369576645) (lf 15369576645)) (node (lf 1990851) (lf 1004400583371014164) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 720908) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 801732000385220646) (lf 1409392645)) (node (lf 25841409253391) (lf 1080971125838446656) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710733) (lf 8855446060660679245876) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211047) (lf 122608834936902) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797112474236461060) (lf 3473755) (lf 882803389405626418) (lf 9887797112474236461060)) (node (lf 93696104730989123407855654) (lf 1135039058432458864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 9150566950839874437184) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 747672310840082440) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659591) (lf 100066497421366) (lf 7453376426261984362564) (lf 5838659591)) (node (lf 2072763) (lf 7379508363183486566428) (lf 2072763) (lf 2072763)) (node (lf 16980386013) (lf 9150666042126304673878) (lf 16980386013) (lf 16980386013)) (node (lf 16846315707) (lf 801731996492808204) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826977) (lf 1116999921649516590) (lf 134155988795496) (lf 1826977)) (node (lf 127007486189767) (lf 9298023799943902789678) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241477) (lf 1004411579695415334) (lf 15638241477) (lf 15638241477)) (node (lf 9482761497348356702400) (lf 747678904822841364) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 79187223900077411688054791) (lf 3440961) (lf 115459861659686) (lf 79187223900077411688054791)) (node (lf 1974465) (lf 1080973874818842696) (lf 1974465) (lf 1974465)) (node (lf 12322920488879339913230) (lf 7896107283534492270646) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 15570108511) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892706439) (lf 3228003) (lf 8560199075189475590194) (lf 13892706439)) (node (lf 1515577) (lf 7379508356586416799760) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 8043708267617806041160) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 7748434226463977652232) (lf 16712130803) (lf 16712130803))) (node (node (lf 5973155849) (lf 963877532305375248) (lf 134153572876356) (lf 5973155849)) (node (lf 1564859) (lf 7600923335263932383260) (lf 1564859) (lf 1564859)) (node (lf 1827031) (lf 1004393985495842824) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 97862440861708) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270353) (lf 1116991674574110772) (lf 270353) (lf 270353)) (node (lf 48933166964745) (lf 9298167915131978907694) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 122610311200810) (lf 16577781959) (lf 16577781959)) (node (lf 3375377) (lf 7231925398996240449556) (lf 3375377) (lf 3375377)))) (node (node (node (lf 139273) (lf 3408201) (lf 11945787434) (lf 139273)) (node (lf 133602810945683) (lf 1135019267223158860) (lf 133602810945683) (lf 133602810945683)) (node (lf 14698602707) (lf 8265060181606887161914) (lf 14698602707) (lf 14698602707)) (node (lf 8255332435) (lf 127556167499880) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 3482023) (lf 1098976173398786098) (lf 1543675923)) (node (lf 8120639541) (lf 8043645186436697161744) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 9298239987019668127816) (lf 120410684874907) (lf 120410684874907)) (node (lf 66527500640313) (lf 882780299661443080) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 918820090991370268) (lf 13288276038) (lf 14698111123)) (node (lf 565315) (lf 7896125283639350624284) (lf 565315) (lf 565315)) (node (lf 942181) (lf 122606686879756) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 13153894412) (lf 2105567) (lf 2105567))) (node (node (lf 160535408967684) (lf 1080971125167358006) (lf 160535408967684) (lf 160535408967684)) (node (lf 1044945627757707400) (lf 8043645206227906461748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136905372803303) (lf 105015306715186) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 801731996492840998) (lf 1335431)) (node (lf 3825524745) (lf 918839882200670272) (lf 3825524745) (lf 3825524745)) (node (lf 129207314768011) (lf 8043708256622689763380) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930667) (lf 13154115652) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3293523) (lf 134148203937834) (lf 13624369291)) (node (lf 101716973740181) (lf 1008926176385433690) (lf 101716973740181) (lf 101716973740181)) (node (lf 134154513055892) (lf 8043708263219759530048) (lf 134154513055892) (lf 134154513055892)) (node (lf 13724918087124272316468) (lf 7231790284410349322248) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 12348915768) (lf 10182836931262867980292)) (node (lf 12550824091) (lf 9150593946049359642640) (lf 12550824091) (lf 12550824091)) (node (lf 12839366271999406604316) (lf 8265105228598277226574) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8389615731) (lf 74774039166984) (lf 8389615731) (lf 8389615731))) (node (node (lf 270363) (lf 900815593925050414) (lf 120960372670546) (lf 270363)) (node (lf 15369543813) (lf 7527082325669036064814) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 9932890132) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 16375513100) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3408183) (lf 828753596807315494) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 1135012667535679552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625468941) (lf 9298239976024551850036) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1004423676739420234) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3244381) (lf 9002893911361545863218) (lf 3154255887)) (node (lf 101717107957911) (lf 7084252365015470014480) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040563618513076) (lf 828737101985300488) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 9002902928456405270596) (lf 12282159239)) (node (lf 1581213) (lf 8043591149838238384156) (lf 1581213) (lf 1581213)) (node (lf 139103322218653) (lf 9150666044325327929434) (lf 139103322218653) (lf 139103322218653)) (node (lf 9298289549712696230074) (lf 91265370996748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826971) (lf 864790088998453300) (lf 1044956066809086040) (lf 1826971)) (node (lf 127008023109831) (lf 9298059828740921819182) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 122606687289382) (lf 7047274567) (lf 7047274567)) (node (lf 3227907) (lf 91269397528596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 11140956198) (lf 13355786375)) (node (lf 1466419) (lf 927853684363739212) (lf 1466419) (lf 1466419)) (node (lf 1071978770998051014) (lf 9150503894947532996662) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 1826924) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9346855575561) (lf 3178857) (lf 120958225186866) (lf 9346855575561)) (node (lf 66524279136309) (lf 8264952072126085890064) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 8043744296414825070664) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330573028832359645192) (lf 1080953530431176720) (lf 1044942872669519940) (lf 10330573028832359645192)) (node (lf 1441187619047669792) (lf 8855301932278463594524) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 12986944728738600517664) (lf 1004410478170505224) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609606975708) (lf 1098976173398310924) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6509830161) (lf 1135014320561684532) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 7527091336166825705524) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 860288695843356722) (lf 1908841) (lf 1908841)) (node (lf 3490065) (lf 7748434233061047418900) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110510650499207) (lf 3539273) (lf 891813885987192874) (lf 110510650499207)) (node (lf 8929061901273753084066) (lf 981897979403911246) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14698569875) (lf 7527172407557188288576) (lf 14698569875) (lf 14698569875)) (node (lf 16846332147) (lf 666607512983797768) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570453523) (lf 3228021) (lf 7748515317645549535288) (lf 5570453523)) (node (lf 991289) (lf 9298023783451228373008) (lf 991289) (lf 991289)) (node (lf 8191345281055680184474) (lf 9150512914241415659596) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445145505848) (lf 9002893888271801679880) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 963877533110681628) (lf 134153707094086) (lf 8043618171440365453450)) (node (lf 1614019) (lf 9150503880653881835548) (lf 1614019) (lf 1614019)) (node (lf 13060808272824844976194) (lf 122608700391436) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056415) (lf 107759387836428) (lf 2056415) (lf 2056415))) (node (node (lf 3691307015) (lf 864793393975787578) (lf 3691307015) (lf 3691307015)) (node (lf 1663051) (lf 9298023803242437673012) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 891817741928415288) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522845) (lf 108861583835156) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 115458653700116) (lf 155655)) (node (lf 10847144912193109417990) (lf 963872585778118714) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291179273090748661770) (lf 8855337974269622157364) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 1004418177973239864) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 109960357789828) (lf 3391821) (lf 101162317971498) (lf 109960357789828)) (node (lf 3825639475) (lf 1135020366734786638) (lf 3825639475) (lf 3825639475)) (node (lf 14832787605) (lf 8855337980866691924032) (lf 14832787605) (lf 14832787605)) (node (lf 16846315731) (lf 909801896485683208) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3277175) (lf 9002893914660080746552) (lf 12013723795)) (node (lf 105565532897460) (lf 9150485859658302554128) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332555817037) (lf 9298122895628379537484) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283625) (lf 909801897425715208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10477894764999764770828) (lf 1080953531236483100) (lf 9003002008747719229510) (lf 10477894764999764770828)) (node (lf 11953940561512800755778) (lf 8265105201110486532124) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876131) (lf 122609640030220) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 108858899480588) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3359023) (lf 1044926379994726438) (lf 1335443)) (node (lf 860169) (lf 981890282822516800) (lf 860169) (lf 860169)) (node (lf 8634058124478159274122) (lf 8855401024664405458996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314408036) (lf 122608700719172) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559941) (lf 3490135) (lf 828760193877082162) (lf 15944059559941)) (node (lf 12416622741) (lf 1080987068958376032) (lf 12416622741) (lf 12416622741)) (node (lf 65426915254355) (lf 8043744292016778559552) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905641320629) (lf 8559955857719852957704) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12147925125) (lf 3359103) (lf 1098979471933505592) (lf 12147925125)) (node (lf 12953542837) (lf 6641611578635998052380) (lf 12953542837) (lf 12953542837)) (node (lf 14832853197) (lf 9150666037728258162766) (lf 14832853197) (lf 14832853197)) (node (lf 8255266907) (lf 747678904554258444) (lf 8255266907) (lf 8255266907))) (node (node (lf 188431) (lf 963865988708352046) (lf 15570108504) (lf 188431)) (node (lf 56630687899719) (lf 9297969756748374245422) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852630117) (lf 1044940126843371540) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 134148203937804) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 107762072748165) (lf 3359035) (lf 882796792335859750) (lf 107762072748165)) (node (lf 1581231) (lf 963880284506996808) (lf 1581231) (lf 1581231)) (node (lf 13758972100) (lf 7896071254737473241142) (lf 13758972100) (lf 13758972100)) (node (lf 16040943823) (lf 14966997074) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3440993) (lf 8117459203021131530290) (lf 5301985295)) (node (lf 135801968418983) (lf 9150287701274697891856) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288983) (lf 7896125307828606435400) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 1044909887320309768) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825393685) (lf 878307490117713936) (lf 8560199085085080240196) (lf 3825393685)) (node (lf 2072733) (lf 7084369465202851627036) (lf 2072733) (lf 2072733)) (node (lf 1826911) (lf 122604673818632) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 101158828195852) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826959) (lf 927840490224205876) (lf 1099005860212736104) (lf 1826959)) (node (lf 8486466154191170060422) (lf 9150512897748741242926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6912794663) (lf 105015708942378) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 801722100888190996) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098969576328855590) (lf 13356032135)) (node (lf 32439284424723) (lf 981896882039767116) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728595) (lf 7896071256936496496698) (lf 1728595) (lf 1728595)) (node (lf 140753663541480) (lf 122609640243282) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1224996691971784716) (lf 3309933) (lf 8560235103986494619698) (lf 1224996691971784716)) (node (lf 8120639543) (lf 7379517363785671557136) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 8265123239698251857992) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 8117396129536604045320) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 878300893853155356) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 12953526433) (lf 7896107269240841109532) (lf 12953526433) (lf 12953526433)) (node (lf 140752589668572) (lf 74772696784904) (lf 140752589668572) (lf 140752589668572)) (node (lf 1007727) (lf 101160975794188) (lf 1007727) (lf 1007727))) (node (node (lf 15100813457) (lf 900827140072210486) (lf 15100813457) (lf 15100813457)) (node (lf 12101532535098123517960) (lf 7084387492795500675124) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7584161893) (lf 11946156082) (lf 7584161893) (lf 7584161893)) (node (lf 3326229) (lf 101165002326036) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3260709) (lf 9932996628) (lf 1106053)) (node (lf 1035927981531652258) (lf 1116994973108994106) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 7896125296833490157620) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 105015709368376) (lf 7315742795) (lf 7315742795))) (node (node (lf 1006739467) (lf 3457359) (lf 1044942872669356074) (lf 1006739467)) (node (lf 7852171315) (lf 1008923977362178134) (lf 7852171315) (lf 7852171315)) (node (lf 16443482309) (lf 7896125303430559924288) (lf 16443482309) (lf 16443482309)) (node (lf 2007157) (lf 1044909887320064008) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 3449251) (lf 909828285704781880) (lf 14161436819)) (node (lf 136352328261812) (lf 8855355968876922372112) (lf 136352328261812) (lf 136352328261812)) (node (lf 51133398229021) (lf 9298140910026889052236) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284712) (lf 120955406614536) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506572230805) (lf 1135014318951071772) (lf 127556905664586) (lf 121506572230805)) (node (lf 11953940561512599404548) (lf 9150593952646429409308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892515) (lf 134155384815628) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 990902974870536204) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3162419) (lf 7748434242956652068902) (lf 872488965)) (node (lf 1342130966160039946) (lf 1008911876090257472) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 42336231399437) (lf 8855419039062914973748) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314358860) (lf 1004418178912763974) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9887797105876965343236) (lf 3359067) (lf 7453367409167124955186) (lf 9887797105876965343236)) (node (lf 1098979476296319124) (lf 1135030264486920288) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215151126) (lf 9298122889031309770816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582645) (lf 6789149491433807593480) (lf 16980582645) (lf 16980582645))) (node (node (lf 188423) (lf 3506559) (lf 1044936275868319800) (lf 188423)) (node (lf 12550840477) (lf 9150368772665060474908) (lf 12550840477) (lf 12550840477)) (node (lf 121510733389981) (lf 8855446079352376918102) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599003) (lf 909808493555515404) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319063) (lf 1008913530592428078) (lf 14764834908) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 8265006131814288850990) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 1004403883113906214) (lf 958565) (lf 958565)) (node (lf 17249018049) (lf 127550597431308) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 9002893904764476096550) (lf 2617368583)) (node (lf 16174817455) (lf 1008916280780783688) (lf 16174817455) (lf 16174817455)) (node (lf 1695823) (lf 9150449851752004452406) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 14764728412) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3539297) (lf 7748542335944778924082) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 6715425569931664982032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 9150503904843137646664) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 7231925392399170682888) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972860937) (lf 918841536031588368) (lf 120959433146436) (lf 5972860937)) (node (lf 516151) (lf 7527109337371195686940) (lf 516151) (lf 516151)) (node (lf 778319) (lf 860268901815189512) (lf 778319) (lf 778319)) (node (lf 14020102025498824900700) (lf 891810587452260364) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 2214830097) (lf 1008905283517022260) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 9150566940944269787182) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1564714) (lf 15638257831) (lf 15638257831)) (node (lf 3260685) (lf 1044916484390076436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 40133315338247) (lf 3227975) (lf 1098969576329019430) (lf 40133315338247)) (node (lf 11289920815357227327506) (lf 1080976073842098252) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 12470404365078690807826) (lf 9298023806540972556346) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 134155384815704) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3408241) (lf 1098976173398622258) (lf 10805715081)) (node (lf 66524816023605) (lf 7527136352371890192400) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 9150593976835685220424) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077785) (lf 7305793433487435923464) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 878307490923020316) (lf 909835983628353606) (lf 10537361547)) (node (lf 12953526433) (lf 9150485866255372320796) (lf 12953526433) (lf 12953526433)) (node (lf 140752589668512) (lf 122604674187272) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105595) (lf 1098979471933243404) (lf 2105595) (lf 2105595))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 7527136372163099492404) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161865) (lf 990896933328093234) (lf 7584161865) (lf 7584161865)) (node (lf 3490073) (lf 9002839851673342902292) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1044916484659019796) (lf 1597573)) (node (lf 466983) (lf 900825483422752832) (lf 466983) (lf 466983)) (node (lf 129207314800843) (lf 9150503893848021368884) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1004413780731969604) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 3195219) (lf 15570108458) (lf 2885804043)) (node (lf 7852171285) (lf 1135024764781297750) (lf 7852171285) (lf 7852171285)) (node (lf 134155184259268) (lf 9150503900445091135552) (lf 134155184259268) (lf 134155184259268)) (node (lf 13724936103172250681444) (lf 666607514460258312) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004465171) (lf 3187075) (lf 12348751928) (lf 29139004465171)) (node (lf 11584834533905444192282) (lf 9150548910053085855760) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 68725987057693) (lf 9150666036628746534988) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315186360) (lf 945830694444744712) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832378013) (lf 878301994572759086) (lf 111057922883658) (lf 14832378013)) (node (lf 13490495621) (lf 6862999539014284247086) (lf 13490495621) (lf 13490495621)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 14764703756) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 106501) (lf 3391797) (lf 9002812839971183280166) (lf 106501)) (node (lf 61026049810471) (lf 1116998271643877440) (lf 61026049810471) (lf 61026049810471)) (node (lf 59929625468997) (lf 9150593965840568942644) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 3490139) (lf 8117450195821876772914) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1135043456478969976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 9298140903429819285568) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980549861) (lf 8560036922513145774088) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 734172510832263184) (lf 108864805060676) (lf 5838921751)) (node (lf 16980074653) (lf 7527082315773431414812) (lf 16980074653) (lf 16980074653)) (node (lf 15101304989) (lf 8855446081551400173658) (lf 15101304989) (lf 15101304989)) (node (lf 16846250203) (lf 828753594659684364) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269911) (lf 1135002774548742190) (lf 16375513196) (lf 1269911)) (node (lf 113812943986823) (lf 7527172397661583638574) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 12819152934) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 6567788569145960087572) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 11140792358) (lf 9597689991)) (node (lf 1974417) (lf 1117002669690388552) (lf 1974417) (lf 1974417)) (node (lf 100949364644899552838074382) (lf 8265042165009354391606) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084186217) (lf 15571083368) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892968591) (lf 3260771) (lf 9002920932959310135346) (lf 13892968591)) (node (lf 35737953558581) (lf 7527082309176361648144) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691900407449987498056) (lf 8265069196502723313736) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130791) (lf 801715506368626696) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450144256008) (lf 981874338628845584) (lf 945863679793578052) (lf 10330428900450144256008)) (node (lf 1564855) (lf 7896071240443822080028) (lf 1564855) (lf 1564855)) (node (lf 1827023) (lf 1004400582565707784) (lf 1827023) (lf 1827023)) (node (lf 17249050869) (lf 990889780730806284) (lf 17249050869) (lf 17249050869))) (node (node (lf 532513) (lf 1116991671687995444) (lf 532513) (lf 532513)) (node (lf 57729259986953) (lf 9150666020136072118318) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 14966161450) (lf 16577781927) (lf 16577781927)) (node (lf 3408145) (lf 7305712375291212873748) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899086345) (lf 3424585) (lf 1044932977064558634) (lf 4899086345)) (node (lf 102816619585683) (lf 1135019269370642508) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309215443) (lf 9150503897146556252218) (lf 16309215443) (lf 16309215443)) (node (lf 8255332403) (lf 1099005865245966440) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 3506545) (lf 7305793459875714990136) (lf 3422724115)) (node (lf 532537) (lf 8265006115321614434320) (lf 532537) (lf 532537)) (node (lf 138003407855771) (lf 9298276015816687157320) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950943288) (lf 8117450172732132589576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 918841536836894748) (lf 120959567364166) (lf 12550627467)) (node (lf 581699) (lf 8043699236229295472668) (lf 581699) (lf 581699)) (node (lf 942183) (lf 105015306240012) (lf 942183) (lf 942183)) (node (lf 2105535) (lf 945863679390810124) (lf 2105535) (lf 2105535))) (node (node (lf 1368103) (lf 1116999922186387510) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 8265006135112823734324) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 122607492759602) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440925) (lf 882786896731209748) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 828753594659717158) (lf 1597575)) (node (lf 7046897703) (lf 918841539252813888) (lf 7046897703) (lf 7046897703)) (node (lf 8634058124478226456770) (lf 9150512901047276126260) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68726792478797) (lf 14966882372) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 111061010333835) (lf 3342675) (lf 7231952437086679138354) (lf 111061010333835)) (node (lf 134702591025331) (lf 1080983768276009050) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269451923604) (lf 8265069192104676802624) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936101522781798452) (lf 7305577260705321746440) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537312403) (lf 3416479) (lf 134152767569976) (lf 10537312403)) (node (lf 16845856947) (lf 9298167898639304491024) (lf 16845856947) (lf 16845856947)) (node (lf 15101305051) (lf 8855401038958056620110) (lf 15101305051) (lf 15101305051)) (node (lf 8389615723) (lf 1098953083654438920) (lf 8389615723) (lf 8389615723))) (node (node (lf 270359) (lf 900827139535339566) (lf 127557442535506) (lf 270359)) (node (lf 8412634141899923931268) (lf 7600869301964008489006) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 14966489108) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1044950569250865164) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 565253) (lf 3424567) (lf 828753598149492774) (lf 565253)) (node (lf 11745419407) (lf 1135014321366990912) (lf 11745419407) (lf 11745419407)) (node (lf 12249124504285601153036) (lf 9298276004821570879540) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194347) (lf 122609103372362) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3277149) (lf 7453376416366379712562) (lf 5301739535)) (node (lf 135802102669491) (lf 7379400270195359711248) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 9150666030031676768320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023543) (lf 882780298319052808) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 878301992559493136) (lf 111063828348996) (lf 14429642887)) (node (lf 2072769) (lf 8264952078723155656732) (lf 2072769) (lf 2072769)) (node (lf 16980353229) (lf 9150666047623862812768) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 990883183660941324) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 900827139937992756) (lf 120953527566424) (lf 1237135)) (node (lf 118211393151111) (lf 7600977388355065577518) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 1004423674323501094) (lf 7047274535) (lf 7047274535)) (node (lf 3260675) (lf 7748380189865518874644) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 134151559610406) (lf 11208351879)) (node (lf 32439284441139) (lf 927853686511222860) (lf 32439284441139) (lf 32439284441139)) (node (lf 999912930287337614) (lf 8265105215404137693238) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 16376127604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 18143082815497) (lf 3211625) (lf 127555295051826) (lf 18143082815497)) (node (lf 4362543159) (lf 8855247882485865283600) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961290) (lf 8265105225299742343240) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330573028833030750216) (lf 1080943082922860560) (lf 107759388000324) (lf 10330573028833030750216)) (node (lf 1441222253865320504) (lf 9150449837458353291292) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 106390194929471084095537184) (lf 1004411577682149384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 882806686598234124) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 837769597188259894) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 7896026217641687826484) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642343) (lf 1004403883919212594) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522833) (lf 801722103438393364) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 12348489770) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 1008919577168183374) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 133605361344659) (lf 7600959383852160712768) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 747672307484426248) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 3277173) (lf 882806687940509752) (lf 10134659219)) (node (lf 106115288719541) (lf 7527172381168909221904) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029675162) (lf 8043744298613848326220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955257345633878072) (lf 108860778528776) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 981874339434151964) (lf 945864780647383110) (lf 1286173)) (node (lf 1630403) (lf 9298077833243826683932) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 122608834625548) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 1098986069003108364) (lf 2056383) (lf 2056383))) (node (node (lf 6912663591) (lf 900827140340645946) (lf 6912663591) (lf 6912663591)) (node (lf 50033081294923) (lf 7527172400960118521908) (lf 50033081294923) (lf 50033081294923)) (node (lf 136904835899593) (lf 1004411580903374904) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359007) (lf 7748524305053594992660) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p38383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0420f51d383de474a22fc55708bd11762ab845c88c7155c23142cd86ae0b32168c35705a10b4e1ab82d2864b0d54192421383da084a107c1ed041d08560f6821484f707bc13d427f83de09fa240c383090108360f6820c878f0dfc1e344c18aaa130225fc555097d12f62aa84bc85970d5c16542cf86ae0b3a141c1ef050509f60f7827c850307bc14043c986fe0f221e2c37f07890f061bf83c087870dfc1e144238702108a212c381084912e62aa84b88977155425d45038aa6140a27fc55309fd13f62a984fc8a03154c28045698aa215a22b3c5510acd15b62a8856c81a70dfc06945998b324ac2903c555240d48be0f7922ea4230d5c908462f83da18ba973c041254e04a2972c15b25c7231c3f6c90f0fd94b868ea82130b9e0fda108c5d904214b7e2d9860325bb162c35e52db91f61a7240cc90f1031229e46688a6907f243c41f490192021a7296cc03d25af1a741c6890190ce240296ac05b00ce0fda069c0670bb20f22067c0d3019e00aa1c6c37507194b4e2c6801f24b54b462a487a30abd15ae29a856aa59f4b043334c4385ee0b9462152cd83a24b2e0b38188a59305e406481c8a58f074c46792c583121ff642e87fc8ac715242b152c38b9e181a960c6410c7e166a95fc8c7121b243c48652bd8b9e180a95dc05b2573010404052b78ee21de43ae52b587060df424e4b0780ea2c1a959c07516394ac62c6801f04254abe30880930afa08bc46d8825909e2092956c2f705ca313a955c017003e0202954d2a325494a9e00d8080a54b016c10952a38bae174c3c652378f4e48da950c2d1027a021a94fc1ed0b9e083a94ec0bd04794a6e3c886950e9546068e88faaa2731934324859a9f57024c118456f8f6215ba7c8cf9122ba0f5c89c4f9187ba0f448c04f8f89aa337a7bcc4cd098e132c6774f339e6605540a78f2a9e673d9c0a68f3288573e3c2158f79085a3eaa215cf8f1f2210ac7be4f9188623e3e7c88f8f086e3dca8e8d1e50f952f968e8929b17b60bec5f2529b85c20ba45fd52998ef21dbc38b52978f261d2a8b2c433085e459294ac039071d026604c8230871f16a41c747b9887616a43088375012600e43dc48679182219a3f2c8c10fc94a4e33286630f191f9e42787e6a52310dc21c8e90a51f16242c5873ca51b16042c1873ca3ab17648ea528b8efe1dec3bc820b05a606fc12248ef8f261c84311850d0e9a197448e891f11dd4a263cb8360a50f15243cf8560a50b16ac3088093243a08bc941d1e510114a0639587a50f1949fe1bf85570aaa0f2293ec7b324ed3f960aa814f1fc949ee382870d0f1949e604c822e905f245c41752778aa207a42b75275819a03c2939c223043240e2938d26f22a616b48db526f8b4e16a48aa526d821e120215bc34f056d47261a591c8a4d700cc1c5526986fe018406b83c8842307b403382410421499e15d91d4a4cb453421d8f94a4c72144413c929104d07160d981c501e14986462925f923e1fd291fc6c7247d47a632f91e911111cae396872b0b35497630b8650a4b707b410851d583da4752927d25922a6493c89f5259a4b210bc2168f9aa4b3464421d8f8aa4af1864211841f00461ccc2cd52558b661abc30152538b661c2c301525182d21392927c435085a3dd2926c6390cbd492e31c81f9047911862ab80d708c149267798f1308763a22923d24722a610e47cd5247886e10f47ba52459f2e46bc21d914ea48715240ef91c90ac2490642c88cb919a232a91fc34f03f218e411e81a7057148f6394816b063148ee10c9042a4730d5439c92378c7e1e3291ac5510a6e15aa919c55306aa1cec3c652318bf21c3a917c68b021e09fa910c57d244218b2916c29101ee0472915c2f705ca3112914c5c700a60ec238cc85f07191c5638c87710e29489e471880ca44b228449487e8a4471d1421e862c870f0dd41c3522191c2245c468521f8e8a1a7a90ec03703e9486e3078628a4330dd41c752178c2218a290ac38b0c5a483e43188e3920a238a40ed20f1039484e47086288f831f0447f869e8f7308c440e87b910be0e3a908c6e502820b3a907c91710bd4836344873b0501482e07c811ca41316bc14b81f4a40f1b940a084bca40b0dec33780f908e5480e05f862d0c521e4c3a580e9123a247c3eb47e3823a203c47587e290ff21fc48b87caa4031c04383878ca3ff061421e80b4a3fb04cc362815f23f71bf4489c7ef119a244a045c72f09fd0226045800f011147e62a8856e8c5f173c1608063042518ae31785730c5547de8f88128a3eb183c218862ca3e7166c328867d0f1947c608080ff039111863278460a3df155c3278464a39f07bc15291cea3db155c2304873918221ca8f5c76d0cbe249c8f4c92911d9479e48b887e90d71ee443551e5922e207248cc365061d226e3e0889a91bf16f41d747bb8f76237a418c7c1106121b63dd886c910b18b443f891711c1205648c88148f8b1f14442481f920a207a8f1c1d90a9201d42b091e181d6477e46487db91ea1f6a8eec13b027e00aa8edc13d027200aa8ecc72f02e213fa8ebc0bd01d14756033821286c70d2c1b151d3853a040c13f51d185ea0bb416d8c4ea39f040c340827ea227344c2638d04a1f3473c889843b21f1473e21a842f220947361e783dd07b23c021c4c3750711472e018803b006e39f28e4c1df06c1) (ReplayFast.packedGroup 6 0x2fc31b80e9044e197a9adcb4326d230dc9b68bfb187607449ad92f90a1630c49ae885711e61e849be8c090bde197c926863726e22e929bed35b26da2fec5a19369186e074497c937b8a0a4d0a9bcc53f26854dde2058500a6e716ac97492270c594db619f936aa697074c9a5536ba6b630ec61f879326d64db461b937317f6077c1b1885911964be42b18505268613446045375881e027a9b9c33d26d54dc660f936f881611829b6c53b26514dae61d8c3f0f262d0c9b48c370a2e074c2b092f9118623245fd882711e6094c1238ae1174a18e4926821b123d4da6330935aa6cf14cc2b6536588164d8e0bd873b0a01198629985668cb719843b1865aa6bb07449af535b982e30ec9ad8c3726ba30fc9b0d3612663074c28a9330a6bb1e7c311851326ba07642b0535d918a232447588f326b14d6e60b8c3b26b64d749b0c34716854d769938ae1039e02ac9ae87db10ae4d7c5fd81e90ad54d7e3d08362a6bb01d4075535ba56230ec60b8c3f0c461e4c5a18519039a4d5c57080ab00ea03ac3eb87dd11d623dc9acc74d0ece19729abc1e723f14d563ee8858a6a71e8c1b15351a5820e442218667082217dc2cd534f87fa112a9a6c6b70eb94d2e976926103154cc699892f98f464be29a4c0bf08a54d1e3ed80e8a68b23cc32f53218f464c829a1c39108994d060c592610ac14cfe3d182f7125d4cf63978500a67718dc1d18454a673216c47c53378f6e217a99ac5050acd4cce0f3856ca6630cfc5fd532fa4be1faa996c2f706b94c9e0f3856a83c71e5403d81d909a24c9c5708563118e232446787ed0fb6216c0749321034e2fec0ac81e30226066a993c4d103b201ec0f0819b02264c9c19e8bfaa6574c642b1532983ca15b2993c2f7122e0584992c7ef10b14c8e1d183e4a6430bdc8e4531f8a6e066a98ec6370cbd4c6e2b09319919623da98bc8890fa94c561298088a62717bc926531190ba092c5d2530f8c7a08f2986c5cf25494c2e07492a10cbd4c260c580eb260f1f6c3fc53059136219296dc89525b54c0e39084e2a6031d3497fc8eb11894bf697692fba3be03a297cc36310b24bde4658560a5eb219c40152f3904a2012978c05700b20722964c171259203c40cd80c90196048c08f802aa5c31f0c40152c982e20e4403e807f0336111408f8413005547868f092eca55b06ac46b52a981ce1974950c7df11f14a760d2818aa52b006404052898b5a4b5a93cc5a10d3a178447f857ca4d7190c3335257876612fa928c7211209491e05f80e8a48b0504372920708ee0b4c0878280a4871e5491fc5170abd48de479865ca4632134467522d821e1a2c14052238e96169c3a647198b5a1c6290ac3752429487e0f692e0a4130d5c95051ff83da4aa2173c2e7247d47f626691fca3af00d48ff51658b4e487a498c5a7244524be1a59242925b491c922456b8aa215aa495c553259124a621a9164924f10ec94a472d8e5a48da48fc3512539247617e92ac922f0d2c944438f86ea0e3a487c37524d5241e30a9278920b152c92848df86ee237a47ac03b241123361c09256918300f491648b78dae48c211dc351047521760ed91d68ac315242b043ad86ee0eb21d8c37707610ae61a782b8847b0d4411e440786f2101a15ac34f056908e61a8823886c30d2c1b0435f86960d7a1aec34b06b90e2e1ba838a88e30dec23843af86ee0eba236c37b08d911be1bd846e89c3152c27044e58a961392229c54f08a5137e2a584de8fff21743ff485b90ba216a426c85d1099211642e8844905b217441647f190ba1fc23efc85d0fbd06ae46681aa8ff723343fd4891919a224243dc8cd116d1f7646687dc909f233443d47ef919a1fba006c84f0019204e42788128fa7213c3e94835909e20d23e1c8c10f8522ae46088aa8fa323043e8489d9182227202ac8f500a923ce47a88f2911f23d4447487991ea21e2414c8f5105120e648788389147243c4514877921e21da475c91f123922c648f88b0910f247c4434849923e212241bc91f106d235649488d48f8f24a43e348af925222ba450c929114122264948888908f24a4423483b925220ea369c8eb0da523fe47588fe917f23ac45f48a991d622a245ec9051179220648288808f9b24143e64807922e201a3dbc9170f6d225648b88948edb24b43b648db92621db246cc92b0ed9235e497876c91ab249c3b646d3920e1b4a2bec8d70af9234e46a857c91a3234c2be480791a215f2402c8db0af9200e46c857c835720140d54801900606aa3ffc80703551f2640081aa8f8f1ffc0d540558f920152006c7c700191f0e3e1800c8f7f1efc00647bd8f7a00323dbc7b700191fd60e985490ac2231448f87f502ce062448e87230e96230c494884705220c62977c44d08490c5e1a6831686330d3418c431b869a0c6a271c54b09c512ae2a684aa895f153425744ad8a9a12b2258c54d0961115e2a7845688a3153c22844558a9e1152204c379081111ce1bd84728abf15242af455b8a92156a2aec5490ab94b460ef92d08117154c045456f8aa215ba952c1ed2549499e2ec9266a5db077494352eb8f46472204cc615013149b6345926ca5d316ac90e52b183ca48d2906c1ef241948f61a6923ca4530ddc91451d98a624762122c359048911962ab8464873f0df41cf44fb8aa613ea213c381084d10861c08420883f)) (q (ReplayFast.packedGroup 6 0x144c28a85071715516623a84b8a8af1e6c0ec84d3272d51562888408a8a7075c3cb82ed06c14ff606a864327f951460b884110a01513e2a0839b08994f8e03b93e2a3931c843d1816b09ca22e4457885b109a246c8e4923d05161d2aa26c541272a05b4015544b8c9e035c231537581a24dd2a11c13728454ef618d93b79092214a9c8c72927214e76296939ca763102c22152378a32188c3c981d3276e48dc9c547f9839e1e4c05593bc8c1318242bf860a8fe718e405e87f30ff2209c3ed88f3276149de0e787dd0ff649daa24d1df01cd511e0ee854901d21f543ed87c7119205242b1544588ea12f2a21c07702bd510608d81cd031150fe0e993b6a87b1c843a65419a8320622a1dd43b171e1464689543b8a2e144c5be54398082020aa1bc139059550d62299433911e2322a18c1f704ba0b4a0b6c16d023e066aa17c133035550b612f923c908b04dc42252ffa5fe4a5aa15c10304f550a60a084bea84f157c97f874a908b15341a686d104be0adc42288daa7171e549c55421a84211d43bc84fea84b0e0c1c084fca8471b4415b542188ea13f425e841323b9507e20981790a01505e00d8128a743505c0af488da7422232a0ec7ff1125506e98b80e8a8331fec42549d982ce1c8c4ec818aa82f1fb43e4523791921d9c91b47f58a2e1fd2a0ac34d108e1f1c18c812b04ba0b3aa09c475240d5046057940f8fa621a20b2c7c31045045e08b8164a75b07949d6540d80824bc4015540b808250269788080a80f079c2b754058f52159a9bbc72f26ed500e3d88566a803102c2b48567035a1dbc280536783d21ecc9b353278f524c9a9ffc8a3118d4ff61db8462a7f73c4410d8eb2a7f322c4462523583ca1ec491a53f7a6aa4baa9fac1d527e701d407453f186c64fbe0c593ed8ff621629f5c0bf01cd4fa629f844c8a731ea429c53e7a69a0e329dec623277914f63d4853c8f7f0ff4230412d825e04b413588310f7d4f960b6816f00554f8e098815ea7c31f7c43e53df83920b14122488b9162222a9eec7b30ad94f6e2f7807926154d4e9a980e8a7b3158c9718160a7af18b49eac7d311d14f4e1ff888908a54f4636e878ca79f0ffc9e6c63d08a54f2e342878c847718f411d53c990b24f1e4658562a78b00e405953c388ea13fc3bc84bca78307a42b553bf8f6e20240fa456b8f5215aa9dec0bd0c724aa29ddc16703154ee63c08244a76f145c9dac7950ac14ece46488f30fb6230c41380bd0c724ec6926891f044203a29d7c1670e460c6a9d6c7b10ad91b4e369857ca7571e5c9d353a98722110a9d3c3630e9a4e964758852a74718c422a53a1914612c29cfc7d310094e76397817126ed4e6e995865ca733077403b84d1272f158c971815ea72b048c0cd53878f3e4c049764ae18f422b829a9c7ed0fb14d460d28b42a69b204c434534980ee13440759331a3be158a988c8270fa94c1e39483ff09c94b261b0932502bd30de8ed82d0986307449ca4c298e76140a0b2c1650311305e3918167069a145c3ca81d30a92230c462884724be23ac18d83190312062c3a6874b2446024c308867101ee02ac31488e123ca20bc403822f04d61b3c31d88d498130ff45fdc63726912e9605f845507ae197a5a1c36326aa039a570d35d267219723a7c6230f2614640b4872107fe1d343a784e493b31d3438fc7fd1249078e0f183470e3d27560b5872906351c7e0f1871f182e1e9c6148c3713b227545a181d3259214142858c310e5e2e949a693511812095c5708079270e2fec9a988590fba4c42964cc29186e2d0c0e992f9270e2fea60bc1e3068e305c0f18c29186e4cc45a14c3f83164c1c0734ba58a0a1aa43ae41e38e3e30a461b938717f6077c61f92f90a26305c9a988590fba078c5708505049611345d2839110ba01e460441e3a72e30a461b8c3f270e2fec0ef92f90a1230c40b88513182e14144ec89d503c24b240f18c08a72f30a461b938717f6077c61f8b43272b145c97c53938a820e4424b539182d613929c7c391088d4e3602d925aa7174c042b0538784aa1c7a9bec6450ccd4cb62e7925aa53b04cc0af4c3b8f2e0d8a614c71f0f624a7429e8c290a7314e42b3453d83ca14f42b64c29982e30a45fd929d0e3e1ec45a181d1264e2b84055932d266a01d442c87dd0ff630ea94ed29d182e1c7c9adc7b10cc14a7638f87b1256230a438f8bfb187e1e5c5a181d106c621643fd87dd0a32095c57080ab24ef01d461dd29d01c130a638f87b124ed1c7e9c3937d26b61c7c1a387b4983f05c4280471fa6fa30dc38f935b0ede1e3c61d8b4303a64e1c5fd87b526ba1d6442c8857119623cc9a18c090bde197c97c85630c6e142c2618c1f186230a4205847509f54e2631b8452a70f0db49ad538580f203a29c1c5d9078d4df638f937d0a7714ec9c0c1e50ad14dfe0dc80f0a6fb30ec9ad87b317f61c7c3b9878f168607449ae885510b2215c43b87dd11e614cc9b88ae1268630242f780790cbe03a431b80b7089a307c1c2846307420f8a9b8c53326db079c2b4536182d2144493cc72109c91c7e9ad8c170e3e30dc9b09278a6d7089c789527986da1ed238fcc3b26b61e3c60b87a90f661c7c4ebc1e50a6e15a23a7c87b12451c7e5fd8c3f0c46275c5a1851926ba214c42b88eb11e61d3c3a687670e3e1c7493c8658a6b74dac1a3935aa6d3) (q (ReplayFast.packedGroup 6 0x624305925f1d4e0d9442985ef26ba31f21d2c011008a010c09a80f901fa3a64004954d0b5e19bc1cd83970026003c1bd846723ca479c44a83a9052a3a6c754953b0b161a1442484251d42183c21a84070812201c227846b078a3a7c25c83a5198d212633783970086011400784d908da128c1e38e9f094a3a921d4c66f0b5e00b4022804301f207d440788ff0d3a0ea41d38e9a8753004c022804301f203f474c91e507521db6a9d8ea88753010c022866f0b5e00b40fa880f11fe1a741cb839d0b161ba43b68ea4874f1bcc7524135aa9a19bc1cb839d0086011401680130c1a16242c8813501fa03e474c85af074e202440791e511fe3a941d4869d0dd21db637786071d4d0ea6142828106223eac74b43a78b5e354c6a785910b1207d41428295050209fc74d831f0576080674a821b1d4e181c302866324f504d6aa681350b2218343378397008601140168013001e0dec1d38ea10b5e02541d4880903ea0a14aa88295050209fc74d831105763a5c74a8fab0c2a208c10087c287531624306837b112a201c3db847109460eacaa443a7aa9a543c2d78297026a1624306866f07360e5c016800f06f6227c481880508e21a7425183c70eda0eac1d483a711ea5384662864708b91db61cb800f0b12128c1e38043099a3c02101c095086653f209ac20304ba004c016804500860e741cb954f0c1a19bc1bd85af026a07d407c80fb1012203c6a88d4d1d523a5c8f2880711fe4a147d5869f0d3a18ec39187910d86236442483188407010c022813501fa03e474c41358b5e003c009802d008a010c1ce83972a9e19bc0fa880f11fe1a7434f87910c1a0dec4048807112a162423984710a96128c39083c71d9204d476084a51d8904d63668093250a1edc1a8863b026a030c10183ab00aa1db2764cec91e06024c1d587b6aa9f553caa8c28f052e3a62aa7c2850b2219bc1bd828104fe0c441aa86190c2e162430682970b5e0a546a98ea91d2e3a6ca6182bb103e3a5446985bf1d4e49ec303554d80863c52305c6050c16162c2e48281063e49eaaa5c5cd07891f8e3f192e8aa930f1c74f4833913a20caaa3c7ab0e1e55163c08666aa871a5caa0c6230be554fe04a8435015d54f61bd80fb01221eda203c0950c1e101aa9dc29b05020c44a618e96aa730aec1095535851a3b74a9a953784363aeaa9ac285052609fc15d8eecaa670eb4a74846e880f10d42035531857609faa97c3cd2a5b10ec1c554678dca519aa95c3c1079201741fd4885812a183c21a8885080d54a601b80311d09549ea8f81f4902b205440555258f461582a91c5b1007e07d2439c67110e55486135951f905e20220ffc1fd03fe4b82a8ecc3b0f8e2142a8dc1d127e1546607e867908e5545e42d8914aa2b23fc472551384da20d440255118f3a1be448a885b06c1025e3ce8360809f025c027800caa1f204c47a550d8b16160c303550ba432483c3145509871a4c1423855078d020a8c13e550589620e84231550386aa0d5c150942aaa03095c30252a98c464aa2a7fc611126153f626d8408a44f489c314545591c647d68fa860f28a953ee1ac835304b553c604a84069b6f36dca7894a90f121ddc1ac8353038a199c12d52f390461f44a6248738dd21a72401c8731005185630a92f30131029605287b6a9f320741c554f7a3ca08c2452c88f1149310607e87b68c3f187c4034265812602ba130c35506ae09941308c40a9eb184440354f3a9de5176a2e8d00a9e3536c6db54ef8946133488953c78b12108a421d3c7108553b62698d2aa9d70ec423894e9913621c2a73c4c71a712c5626684d31629539658b84c71639538e2a780c70355538640488110f6e1f94052811ca9bf227440854dd8f862042a6dc35706b24a7aa6cc6010e1d515604a94550165535e90c94ad10d153569f68188a9a70f341c654d18b4a00fc1ec93e703e9533e02e83c6a99b0ddc02687c2a997043c3458282a9930fbc46dc043073d189e47186268f9b1f34057482d905a236aa63c68104f9531604980b2a98718447d547cd8f9a2032a60c3d70b7a01341d854bf8eee1e1438b54bd807e51b2a5dc5cd078d52e633c80fd08e152de47f880ea96b19c434e54b38b5e19c4a58c69d295f240ca56c81303e952ae1ab8353060d52a61ab8359294f016c106546f899a51baa52c34d0e462352a51c7a11687076c5a153cb90b6236a16ec68927950ad6363825f05ba0ad2a50c7230e99527e7f38297223d527605581cf0315526e3d893328d531aa435b9138a9331dc425f5497a3f206c48f652f7a5ee235a9e6c0c7279915f644d857ca92b026c223543583ba02fca1a8562a9270e84a48c5dd07e9523e0bd873b09fd52363d286af0e25509e3ca9426a9171eb438954898192032c01554878a6e52163d69328a9074d541b0548182ce51fe3918318a7bb07a49ee547d8dc60b4aa3dc7950a121582a3cc7ad23f151de3d19472a8eb07749f5547383ba158aa38c6d1026e0ae2a37c1330d8a12ba4ecc51913b151b62d8838ca8d71424686519b85d2466aa34c2e902623e3e36382b89a633de47c78d30a8c31344a30531d8bda4c72a33c14109814e5e0ec9396a8cb1c849c5546383b2057aa30c4c709a6338aa2fc6c50df1466e0989456a28b10ac49491450876466aa2ec4d32225042608681090391516e2f783e49717) (ReplayFast.packedGroup 6 0x381c2f185e11a2d381e2cf880710be34e470f4d99890e36647034e01a3ce101a6eac0011b4b124c6cf4d91892636446ccc7750f060a9c1b2870f061d364672b82251c0134e61c583d91c9934b61ec92d68f8b077c3d1836124824b42002d40f071500060da81bd0f8a00046d28d99033600142504b6f8aaa155c2df85bd1b22034c6cb4005886636ac72b87750aa21e0c6d1870f0dde34b45b78005072233be5be850b1a252dbe1ef83d31aa655246cb400596de142c67740018f8a00040028e3b1baa10cc72b87750f061c3c726848b0aa2155469684db1a7239041c891129a730f7c1e98d652a9238ba696c5510aaa154c69c8d0d1a5a0e442618e409bab00043e280051c7610cc2458e571baa15442aa85531cde39a426d8e651a56543c6844e658aaa154c26284cf19ba0e4467f46f58dea1bc43778e0a8deb39bc37a8e129c8315442aa8cef098e338a71fd41d08a538f644884529c2f02fc0ee8dd7a66203a2690c5550aae16fc2de8db301a63852002c0010f8a395c3ba87830e1e001470b8d21043636ca690ce291c461bbc2d083790aaa154c2ab80d31c2a16f46eb84db1c420e0c9368dcd1bc23484334880711f60a3c34e4dd78aa215542a994e71a5900163e280011cae375c0028dd58dde3932002cdd5000938ce2aa85571b7a034c7184dd79cae375c2df85bd0405375e72b8e6f000a125c6e6858b1bae0e841f88d669c4b01046f8c05b010d375e2aa85572a5638da6eac5a30aee16fc2de8203007215542ab93f110ca23fc34b87451b82034c71a42038aaa155c6e180d31c6d001601c85a306ea001472093f110be479c10188070c1e39ea690c5510aaa155c2018d23098e34826e6c5550aa6353a101c5550aa615e433482031a9e39a2002c0390b464fc443288ff000a125a6dfc103050100162d185550aa60e0c9368105090219a434b869d0e8a0a3c6fb40018f8a395c2aa85531c7a39cc2d08001000a38946df8e65070649b46f88e6b0ce20f64377828f25ad36fe71e87c5000a119c24b40059cae39cc3ba8783091639943878e6b0dde00141ef83d31ad6552471940058aaa155c00284a51c66034caa48dbf044235aa002c5550aa6155c6968ce31a420e441ff8d04800337340008005007200bc7128d6b091655247328e6b1c6619bc25283d329d537362aa85570b7e16f46df80d31c651f163e28d9e9107169490e47c59cae12542468dcd1c7e184444182a506223eac3dc88231c42385c71287c50405220e308859f091a12546ea8e3b1bae388426d82031106226ca8c8de09baf10f401c921910be21a443191e70fa651526eace711c490a963408103054a0a026e6cdc91b9a37542d18039085e54ec42f886910c6479c3e988e323ea375a738ce3d1cca025421d8375124e217c8f3860f08121374203886311c621a43e980390b3e1a3ca9f80b3044e073c9014e3f889615442aa85531c7e39c47368e671c4e10bc26d8cff098e3422aabc8690fa602caa2ed4c5281e0e3a95fc0530b8e0eba460c4d31a4121362a8855528b91ef63de8881080d185695f86fc809f19c43f385ad06ea0a4446080f70d3e1a740e681690c2a09b4135851109c604c445988b9107e21343ff9469009e4ebaa76c5510aaa154c26694ecaaab04cc0ec84c70f2a4b942af51fd85fa47f2aa9c05d24fd55262aa85572a911f063e08864aa9f304c59b850b18215536a708496aa9301741f583c2aa7710bc90c550f87221324673550b8b221202a7ec6810501539606080c50f6d53862aa855316294fc621c92188477031c11d53a78aaa154c67f85091a0d4e960e99383a41a1582970c0f90cde4b829bfc7a10c6e076c9a8cec106c14d163cf92ed241b4c6432f4ec98f420d7a760d34510ad3a7e0ef87a30e42142474cc9171d2b4e943a54d678dd215442aa84d31a6135461f880869a9f04142404d4d85760c1a662c4cd18492c561c1926c9243094c1874903856209aa44ecd7f01a635d2424c05d0785209628c80ab039e1e4c9a893f0903f1e5c39093a68edb16a4a854685852248f230ac6770e4609b21d4c06727050e9e3d58716874b06b49bf42018f5a4cca07dcb1529c90026aa6800901f6080414b85af0cde010c9748811101e23fc34e81351e19080601680092a9a16bc07d82970cde010c1bd88f51012204440788950fca23fc239847124161a7c34e854b0266060c0c081850f221c8409a86c50e9a248449188a310f612c427280950f8601446b381aa826b2274266847081f70024aa685af0cde0e5c0218045005a003c07d955103ea2024407889511fe11c434e84a31d4a12943778e9f29763a9a07dd54d0b5e19bc0218045005a03ec74d829503ea203c47f83a70d3903ee0088045008604d4004954d07360e5c1ce80150026003c1be8d531a9e03ec2cd86892a72080207dc5af0cde0dec2c580fb084a3a8414d85bb0b160a0418886151d2d03ee33784d908e6227c412876c801355342d781350cde0e6c1cb839d0086011401680130022003c1bd800901fa03e407d8e99074a1f2c40488e103ea0a1414a8e9b0752108c212920d1d521a142c585bb2a76207c46986111d2d1a166a98d4f0d0a3a9c10d95391d291a1630286070c8649ea1d4c5af03ea0a5474d82851d420ea4754460b8b9e54e21d4cd531a9e183c21a953f126218a405981cf0ca6)))) (q (q (ReplayFast.packedGroup 6 0x538a9e7c0c7279d4c1e0b59306aad315049ca52f983ba4be2925c3512495559e2d88386aa5300fca9455658a6615a2a28c52f28a130ee0e88c3aa6ef14b49bb492786ea249a8ecc55323b148762d8921caac7024c308822eaac3139c212555f881e034422f54298dca50a2aaec5c90b961e32a64c5b52991555e2959556aab71b1c15b55598ac250cc22a555788ea554e0b884feaa7f1e043bd868d2581549e03283c2aa1f06dc0d7819aaa13185c21354f58ba20f12a6bc0610391115e063863d08ad498e1ae9263123d53460f080cb03913bbe77794d129ae0f5c8a854d1a9a23bca777d4f529a23bbaa7ad4d7226d53ae7618e89250a3c4aa72d4e529cf0a3414b90e2a9cb40441478fdaa033406487982971fc14066147828d203144f689e828f2159535e1ee83d122f1534678883cf1dfd51566db821b042e3832a0ec1bd0376500616e828096cf075c0ad48bd898a2d9a44cc8bd11314fc65e980bd16394b6612f8298974b18dc05f885910ae1f7444888f3174a03a296bc6470b354b462909400a50702f4a2492ec925f1e8c497527f817e18dc22a526d813a13bc212521d807e535a901c7730ef61d728f0c7a50e1d3de628392ec9cd71ad438a4d7b8c6e4d126b5c16919fd356e0e981889a430774a3d4cff83a6062a671c1d127752e1605f94e50f9602ba5b3c79b28bd2186338826a880715442a98ce716d2145c675403d9c9a00f42018673891e3942201c57107a600f42a88555036a06f42a98505080612943398495033619d44268d010a1e34aa426c5550aa614542858cfe8ceb15442aa855316ea2e142838b868ce712942828555036a06f433a8673092a066a33ac4a50aa215542a9839119ba142c66f467387222d9a201c03d0912391a01ec5dd007a00046c484030bba00f46cf848d0002387c2d18571222635e46c3867901fa129401f95088be71294a5c44038bba00f46cf80011b72473c15d82251af5052e14f827e80a319fc240403d9b7219cc2b883a10aaa154c2ee803d0cfe1204009805b1aa100f67268571007a1294723403d8cea387c2b89113074215442aa85dd007a0fc466f403d8226444c2d1803d071a21843dd814b10be21ac10183ad0762014424c83770aaa154c2ee84d30be618dc3cf85611186231444488eb08a6348466e8ce30d6a100c600854102362d9a201c68f0aaa100c1ff88070e4a213435792971a0d19d60898505093119ce70f85712226168c01e838d10d21f9c08983a10bba0fdc3398505093219d4696c2271ad119d62a9867f0aaa1204079838324da15440a8814f1ab6355c146811d1a5a0aa460046738ce61214735814f1ad519ce2b883a10bba0fdc70f91130b4600f41c688610f76217c44a886b0aa21554726814f1aca129407c8cdf03b2080c2a384d3029e131c2f98d651a8e0eb423886370f3e19cc33a92f69c671a0435e4daf85522462696c4c71ef2046c35a8c049a430e841f8457d8afa11c244ec8f52506241a2dfc365061115de15d83088ae338b42aa855701a636e2101c5dd0b7616fc2de8571044e37fcaa98db5113a367c6908577051e080c712849507e134862dd85bf0b7a089c6ff8d21044a36ba690d5531a4122762df85bd044e37fc2b885bb1b6a0a341498577113a36ba5b7c4810939240e15d827f003654e22bbc5550aae48722b8c5bd0b7e38cc5b792d10b7a16fc2dd85710aee044c0a78903093a37fcaa48d219b6a227602d95388aef16fc2de85dd113915c62de85bf16de080c37785710aee15542a9838324da240c6cf848b1a59240e2de85bf16de080c37785710aee1a7447d882f0b76053c6ff91e11a4255246da8de3254a03dc48151e18dde15c42bb83d925b12dbe2de85bf0ae215dc2dd85550aa64784901838324da1234244867f16de3484240803d07b203cc00d838d24fe217c0a78db51abe378c41793f0a3c34b442de85bf0ae215dc2dd92d723c203e401d814f1bfe55246da92a505620aec6f1952704d54fc648192a4a5af534469052d18b7e16f42ee92d1113b000444e4d2d9a4200fc69652d18b7e16f46d781511c6548766f180d31b59480e2aa85571b76034c7174dff8aaa155c6af80d31aa936be2aa85571bfe034c6d7489d8aaa155c44e51f58436089c6aa4cc589a633128f0c4951b3d444e1e983cf1c453eae0ee91e09ce7167ca7a4e7181fa19e4a894e658c3a17ca720c7450d2d381e1ba94ff241e249a6e9c66f0d3900060008e5c8fe7008409440019b3e00043f98dd29bab21a43e982649ba7154c2ab841f0b12108400c8e57044e086c6b18db924b6092495d47f39ba6184401b8e570b4a10a43f9817f298a1f4c43488e90c52089c10d85ef0716387c6b18dd51b711fce2148dd30c2200dc72b85a50fe653143e587d30fa247944748811298618b497483110e7e08941428e0506ca0d223f9c0011ba6395c3f984291cae1e1c3ba8667089a184404980371ca2390447088e723ca1f441178e0704c93906a7f84951cc5381e11980db044a381469cc36504b51fce2148611012600dc2d285050882387c69c885f10d2218c8f287d311c6530c11782650c52059c0e786570fe606226eac3911c49366608181289b2303f413645e3aaae4862000c0011b3e36446ea84910f061dd43878e571cba00dc11284350c1e0de43c387750cce398c2238d990cde) (q (ReplayFast.packedGroup 6 0x1e8c2b1924126415a963d08658ad474ce49af56a1835e06fc078569f86fe0df41f9569d821e1272b4dc72102d214442715231a87e48c49d75699a88a1512b31c1752cc54d060b38505293a14fc64951498a2615828a2c5290eb924a60ee9340885710ac8a28929087a10e48a4545f9e064c1a71ece3d10b14d06055851526813e4626a8f9082bb13540ae427984f20d220aec07702b9244e099891328bd48fe3c884d3247d5a5e28f93dcad2b188ca505693835e15b2b48c525183d59c63ce9670ad1f1bfc698562bac563262b46c1d7039a2af2b39c11b2ce55a2e2848b58ad13077c2b1568791d61d1a071c0e30ac102d63cd86c5098a02d2b42d68505da0bd457d568583c60bec5695683a2aa45f41e88f14ab970cb4ae555a7ab4e47e2b40c7952ab159fe3ce879915f146161e89184acfb48b4903567b8a4e2dbab02c7812c0a4b5a5e6c4c717992f2626984cd179104160828496acf348b41528498acef184490a564f9e1a593c88b567584e61a326c8c6711b2159ce12f9418ace31e4465e558b94720b844fb47878f121e1c3c082d30392562c3c48787020e43e2b37c7a106c159b6916849cacd7030c3db566984be316a554c4d309aa292a52bca5709a22aa2b33c50b19215666acc84d3099a34bab32c5d10791598e23e8502acc3188c9c5565f8d0209fab2ec79b0f3a32e2b2dc28f1fc556363ce958cacb311e425e56578c46325ab2acc0b180a14246015653a2c20a3c85a51759e1a45341e89174aca33c348a683dd234d593e0a69008ac9b50a4698564b8ba20f02b22c57f2c8951865b0850b196d34c6a308d30ac9304cc0988c548dff57f437f5647839a2d6ab1ac6812c6959162c08650ac8714642888d08ac3f0744b0f93ed030d59061928348ac7f185c211563d84be508ab1dd319239958e6b1c8d35098633cab1cc4cf098a3382b1bc38306fa125ab1ad5fb093958ce0a095fb05a558c60f78a272b1e27f2b17c52709f51c7e390851102d21c7ab16c5130a123042453c8a710b158ae2888c90ac5301640a155ff8a5657fa4f1c2e913c5589e3c081412c4e519c1bf913903da07bc16956278c9219343c083832bf644e40f682d2aa5754ac1f8562583f251c2b11c7730f025362b10c5c90c09587e0e88360ac3b162c2c8865091b3153c983872911b11c7e0c4871f2535586e0d784bcac33059ca715617a94a2142b0ac2cf059a04f492d560fac1e0b4a23bc4770979584e0db808aac230e44250560f836e0c92b06c46728dd582e1d984b8ac1307b40f782cc91b322c446c56078b92180aa0cd48102ce5062b02c3b32bd54b5e32592d6ac07044c347849cac03215441c8298a5c74b8c0ac55ff88f6554a355c77b0f0211dc355868cabfb0e0c1bf84b8abf707bc1c1868b0b3557e61c28446abef09cc16755f5a40e0c1aaf9c06505a557c6394816b09c557be345849c8dff477425f46fb8dfe1d8437d55ed8a0a125aaf5c4770971579e3ca95e6abd314b428055e78a26156aae7d5cf0ab957968d3914d079e45d2446d30711164f3a09bc0c7026e2232af1c72102d21d2c38f8188abc304cc96455df8a821132ab8c2fb2ae122361d186d1111957763ca9396abb7446c88483cf21f514c62988c1eabb34cbc0ab55d78f36158aaeac14105a5574e08d943f0a2e231c46287ed24be05640d18d5aaba31dcc3c0870ea58f4b1c2b055cfa4c233faae6c3272b970a0c15755c99d123e641ee8f74ab8f06b427f488d911a1152ac4d58919da135469f55c58a2e1f12ae1c131272d5706098955a90871e6c42155bf8d8a12c2485c8eb1215210e0ec8842ab7b1e7c2b151cd8f3e156a421d46909a6210a7c8cf91239956ee01f9218ab7347c40a155b789a2134c64455b5872a1aec2dc55b38f2e4b2287cc10b0391244e489815e9ec743e47b68f5f085a3d8aad8c74111a9537607b94dcab5f057c48986f89efb00fc01b8f7cab5b050416855ab851e3d62041c01b010556a626894728c4f189c40640e3a3be038aad3c1af097d56960d791f8ab4743ec77183d122113f167db828f1f895686085958aab3f074448b5551a3823e8c21d915c9e0722c44294eab9d563c7478183cd1df53aae755913b07aa457a755c3d107b6460a0cfc11b02ad0586aa88eab051a3b720aec161033e05727adc28f1eb5567614b921cab371ba430447f58f2a1fd2a7ad3e300ce193ca7a55999a7e131c69a55978a0a1132acac06304254b260eb92c8ab2748b416946158f361852ac8c52d0eb9563e0bd8324a7c7019c92d51fb8d8e47ec9f1558d86c2545c37e51cd9e36473477a558b863a0a02ac4c4d109a633ca3fbc8390fed561e293958588ea125aac1c485097156060088019010d55fe3638131255955f602d805905a555ee3cd81d909a6158aabcc43508a555de266929ca793077c9e4557183ae55c2972d2e50ac555d61d184b0aae71c94204557189a64f22ab7c10304fd4f263d193c925d555b608484808c2b133c05ac6150ac502c636386fc800702d400180b0aa970fb402e954a84db19c407b826caad703dc430471986ea1c62738c37b1ce11f8e01b87e2a7b307649ec534983aa4d2290ac5a92429498e0ed92629c83169c720552f807254baa32c50928c94f8e0ea93e2a3ff52a48ff541d82165072941c1dd250535ae2858d6aaa7700e4a9d54e386a2) (ReplayFast.packedGroup 6 0x34c2bf1c5550aae0fa4be74dcd9b9a125abf0d411121d5f7e25294c088e719bc23957dd82ea0442bedd3e301ae5e62becc51703a6509abebc7490ece1962beac1af0add5f4e36c84b8afa31ac4352859aaf9f17341e057c58a5a507a0bcc1792f895f36492885b06c55f2e2e694ceaf93545c37b57c791c2485a92bc7730ee2495abe2c17500555f0e23a95eb28b212ec3bc86e1036e47742cd841d0a0558be208962eaf83190cb1057bf897612e40df878108c55ef60f09274a3f70ba48fd561ba8f21b64b0d57778f525ddabddc3b50c96118a614c17b18515ee639987370b355ede32191ecaf6b033423157b38b961b742cd57b184924f8abd7c7ab0ccd5eb63d59774af571eb4bba57a980ba0fac04352138c1e484a44cc54b0a9a19bc28d889908d9146e2a585490a354c162a5854d0cde4c141c7451b8e8a146a982d30508d95e9e2a5854d01f211babd2c7b124d55e8e14293e684d719e413544098c1e10229ffd5bd27fe12c2b9cc0c72e715e861ab86db0f1947ee26a91faa3fb075403a91fcaf33019cbcc579f8bf617d42cd579d852e0a3c7ea4f57851e3d5abcdc07515a95e662ec83c4af2f1b8425f57958b121604303579385ba09f2a58c5af29615e4676b8ed1079a3b3a341c6870d061e32bc7c5cf04255e3603a8afe8cf719f433d878c906719c407e8861106611c2bc5c6010ccd5e260ed9384a61f047c09180ce9c17031c9874e099c1638240e457878c7a07e448f57858ed21bf2bc1d25f10a60d72bc0c6d70daa166abbfc361034e21543f69442a64b0bdc992577d8742512abbdc6370cb95dbe0ed976eaef31b1426686fcaeef14d42b357758db21c3abb9c6d924af0ecc92b81bf08c50e9e30083a6aee3076c03a976fa90603a2992c07528c64c9497555bf82661334adf576da6564932a21c1d528855dae992966e8ec31d841b057678bf25d9abb4c79f28e55d9e2ff872aaecb1e943ae57638766512abb0c637017e4c2abafc7690cbd5d7635191e0908b1b6425f447f88fe140a16bc2d71089517621d945caeb71eb42b357598c7202f49ed57578baa1e328c2d161230a3c7abaac7ad0ad90f0e0f6824480a31284028849880c301841e1575383b60d8a5d2c1db0f422e941b1558b8f32562ab9cc63d279a5ce411e482d8a9e0d4431e882d04795d46a4180e6ae9f18dcb73574d810a015c02e8462ae970f1c03091ecae93017404257478f2e3a54a2957458c32107aba1c76f0ef21c4aba0c5f70bfa1caab3ed67d24215ace3cc96b2ab270504a14920727c6564ab9fc7792e7b1abc8f0573b8bf617d43955739912220aab9bc03d1cad5cd62e683ed0c094e963cf93a4ae670694229572586fe5c92b98c79f0f2a3302b97cb5b2e5b32f42888cb09a6f34dc6a0851117195cae2f7865aaa5f16a4a9756718f3659c2b46c1d52d1911de36e8476acbb1e64b2e55f78dbe57daae0c2e92b8157ae36e95eaabff1eb49ab55ad8e6657fa298c72f0a61514637295aca7c717649f14b858e6e5142047c08f170938fe2a78e3e826b03e409a5421a84a50829efc35927bd04b6098812cad775aecade54f58ba653d2b94cced19d2142c5b65727844a085c8315047842e411ab92c5d10b355c6eb8d8d16ae470bf417b8c96ae43446c10d903aae3f44747b2843b21f55c763cd855e9bab37541c552e383b24b8ab8dc4d31a215c6610b905a99df33bc68657178026006c043571584565c4e40c8854ae23086c7cc5633ac66481ab86d70d226e0f4c8a8570f802a0074043570d879a0f648bc570b9f2a4634217914cae13415c10d91a6ae0f17243285705876650a2b81c4cd1a455c060af96ffa64a0d72b7ec05b2dbd5bee0db84feadf30274b7bc4f502f95bd68b5821b209d5bce821821b22a15bc679c821b1ef54126824821b22c55bbe2e9820e988f04cc62356e9add259bab76c4c719555ab62638c8eaa470b94625531bad5a32ea81fc79f26361972775d5232cdd3ae67758223042e3ae2775ceeb043240fa762d2851d895bae82e82191e2541aeb75906b04323c8ab75c22704363ae2b74d3392d495b9ea91935eadcb01ec0af5523a6725aaa7a0c2191e8141061118219208139fe73f821b1d1d4f9ea9185b1007e4f9ab71ca91098e2a929a6d523269a559ab6dc8ff10413ade2d291c6845308a4b6d8225042e3adab6dd6db1dd15b862d285ab0b6245a2b6fc5d324b55b762e9824124b55b6e10d8eaeadb319bc94456d7aad640a2b6ac6710d3d3ab6763821b1d595b4e337869eab9f074cae756d19dca086481e53838f3e4e0ab67c92f19d95b36786821920ad5b26b6296c884535b34114821d20b55b3688d822120755b2e17b8c7cad8b088cb6256c9a076086477156c7861a0a6caea53fba4ba4feab62c2171d655b0e87d8ee307ba446ab60c5f10bde345a813c2270432409a92ec2270432416a22cc45924b95afe7fb814d21fd5af601d8e9ca7af184404993d7015d23661a688d8ac8f075cb2356bb8f3e4832760c7a11d824d72b5cc5c924b95ade0b3951aad6b075c17d966eac8f0764b23558d8d8a5632b59d5bd0bd64832ac5c5eb0cbd278e4f1958aad6305a42858d5aad5f27c4540898514d6283454e86c70a1e2362b56c4cd1951278e17d89e2ad571e8432e51cda39a5aa698c865aa7371e7c9cd56a789a61354642524183be))) (q (ReplayFast.packedGroup 6 0x58de30083f0a8930774a248560943f0df41c08447143d52462998a3e943f287c9cdc37d0702493a985c37f07026102012c24900493eb63cc80bf0c6e17b49854f578586084a7a0c1331a43131c9cb49ff87020e0c4ff8c291491305e1138f409567305c555879f1565305e3cc879b154d28662ca858506fa0e0c24c8a19092d00961238024947f00a41be80170706126424b86b5025128e63cc85ed23f928d67ab8fac946318dc9cd4a2ba87e1fd460b488ba712222c4824a2381564eea012c24b0049286609286bc92df133cb5949478db257f2012d845144628d431b8947017e0df41bf92ab004a28fc3c998431a4228c4515896f01d24f6c3ee8a1911ee524432f496f839e14ec4b74a2b946a28fc3c9837d0702287c3118efb1e125dec21788f70fba0392012d2ab146a251c0128a2b308e01e4b4f8a18804b251cc218a35308a288c31b80bf147228c43d480252712224c3ef80e9039e4ac44b740258f5200a400f8025002e0ffc3309802947307743cf80e90fb61f7446488f725da197c28285ed14721abcb1b584787020e0c298872f12de13ec282852d0a46287c51880ab1f555fce1be837f2fe60fc2c22c64f3089348605f81dd01d21f6c46492ed1a4250fc2828a2b284a25bac22c37f0702035c232584380ea251ac20c64308b950960b89424a3df035c8f75325898e4c92045d4fd245a042c045583f86061b6c1ab82cf059a070c09e96dd0f195eb630097acb07b188c81f583ba43a43eac1cd3b72b3d60de0098011032205f2c1ac4d509a6301222bc89108ad0bbe17793c8b06705dc04f4e7583a6142c9634d8b9cea10ec6c5538b8a2e074c9c54f73806e00fc7b944f3813a109a24fc4f3093d60c618394fd05a550862939420ac670ee43729632a02b40541478fdeb05f1dbc346582d8db65232c15d76d0dde5ff2b76d6ed197160a644b810f240d609e296808a97c72f8c17082db17f1596636c9658b04b1e043b98716a8b70344a2d58238f5e6032912c133098e057c91284acb03f131c96457dd827612f2626c6d90dca0c2a5f1cbe305da3132bbac72130215db6bfd8f98a823249c01c9410acc71b6c16955d789ce1512aeac54509ce1272aa1d6630a8955061538128aa6716a41c3545b883647b22b9c039012602bc3e587d323ca21a4117857307154fe6aff8080a677190cb3253198db212f2979c16927f143ce05f84c3267650ccbb450eb83a6142c2b050e5915e069427150d5ab7a231c43b945aa1a75f44bba50cd8bde1e7c268976c9ccb4c6492648dd83ba575a44bc6e52ba921c697994c290170eccbda47bb8e720c9230fc4931fa9029621d80a5216111f630c84ed08490eae2769744873b12942de83770dde19bc1d58007076221c4435886d11fe23744688e650d2d029621e80a521ba12447ed40a588520e7400880a508fa187c1cf85b521bd187e86f83e9218111f623e80a521820facc108ed288fb10a421e839d002211f401a8113073e16dc87190db29ca1bbc2bec66f296111f623e90d8875719bc2de85a7094a1bbc2388897112a1eec47d9542814b202c2be848306ee0a5c47a8809101e225447f90d901f219bc052861f075611c230fc5a70cde187cb69480b8afa123c871457d887a437223ec48321b90e76c10839c88e70dec02684a5075b003444f8470873b0e742c0860d087a10a486e848f09063b4c86d90d921c6532446d83eb06f603e42d3866f21be430425285bd0af90e7621a843d0852607c21e90dd01f210d4214848f073a60841e58ed3219a436c87194c907d6109421190df2182136422785bd094a0eb4239439d891e0e74214839f304200221cec5b721c610d421e8429303e0df41ce858708fa00ac02480a581f20dec01a829711ea1f8c052880888fb0e542da85b70b3a15fc01a8435087a10a423e880b21a2433c86a90d70cde1bbc14b94b09017006c07981130852109421184d92fba113c09d83c7101643ac87790f321960f4c2de84a52a650eb61d6889690170a5c47a8809101e202c44a88ff0f7611cc87390e521861bbc1e985bd2a8111f6241847d084a434ac10c14f21b5607e86e90cd2ac243621d6c86d07595506aa086a0b03b02fc2a7885510b21fb43ee81ab02ae06040705355a6aa03929fcc1d30a164a1c9fc84e2a7a315549e8581b85ba0a0a954c793255160661ad8be5122d06862509561093903ae11f925a81cb03940d080eaaebf1e6442a8857121a23ccbaf86fc8d271a4c3108746b02f1e5c0b485112a35528e05f94a2b02b076ca0dc0bf283649fac09c6df05a20b4c139830eb02315849fc84e4a77b4d740b393bc843b087411086fcad2b1e4cb4a56a9ad524bb2c07c1f9017a18e448f9311a62203a2c06c30330171b6c38b580989a2158a906c6390f3e4834bb45807a99e5ed2c02c5890b220a04b0a57fdaffa3e72c01ca1f143600aac00c6c5294a2424bbc57ff8bda08aa135c0fd04d55ff68aa843b236d5fee8a8843b23655fe63c096fd05a15e7662282db17dd56e6adc81c8a81f503c0564ffbaf3a42f41468ffaafef0bdc65f518da352463421a8f94afeb16242c08602afe716342c28602afe3163c2c38602afdf50a49f19450a1f30d5c09c90f92fdb1b6c167427184e20b2abf5c5b50b9a0fa430357e9870a24b209bc63d026d18b6308862cafcf024c3db57e58722) (q (ReplayFast.packedGroup 6 0x7c19592b50d1e1d6c16a89cd09b2141430f86f90fee131c29b8aae93c70b5414285050606287c4c786f90fee14dc4f1861f098e2aba4f1c4c71539263e1c08383185214ac1a4461f8a0a187a3fbc9e3131e2a8c08d816905321fdca2049e3ae8e1c844c0811b2c02567a37cca8b1532187e3909746880b53dc42f432b803e0a1428285950b0a0cec95a868f0eb61af419584c7080a521c2958a9d155e1c84ba3857d867a287a202c4cb098e0a1419d8405148e187c08d857d0a66261230fc37f07063f742528fd68afb0e040a8811b1e96278c8514405850a0cec95a85950eb61a3c282802907020e0c1408c290afa046c4c0898f0e425d1c202457d87060e042ca828500520a04614833b256a16143ad86bd04fe1b6c34785050afa261454e8aaf149e0734af183a70f262a9a2bec28506764ad43ad868f06fa0e04299857d14ee0bc47b1457d8b2a0a140148281080a514c1769600880b0ca450f433b8052005c2cc432b803e0a14282859500520e041c1833b04fe0a041ab86db305a30a418f8a9915161c84ba38a1f0f5e6034195897d02360734af187930f2a2a4c547855125250cee00f837d0676427c85e82930c3d0cee00f833b12fa521c0cc85410a562a3c5318a8b03b2150c54c84051e960a4c79444058876519219dc2850052005c0bf811b02520bc47e9401f86fa0e0437c8a0303321014150801f21ae3d7485e842f2439007e37c8a0303323a6420282a7003e044c4be833b05420df41c18f011e9a42cc01b857c9e030dfc9f38f0109a20f345478f4f0a6610bc531433b839a14141be838109a62a3c299851f0a6a298c5458a990f22578c3798f62803f280c37c81990a0a101415382a102260df41bf83810706519c4a3801f0676262c4b584d305d2261484f8f4b214614cc4f1c42f12ed0cee9f3894706fe0e0ca33837d213e42f44f186f3064e0cec55c8a11039a506200fc37d003e0f34858401f87960dfc00f837d002e42b41ed80871da13c061be837f070242bc1e690be9d33005c74c82a11b313b5636d948a9d33291c9f38a4706fe0e041c184c9079a42fc8618f4f219616c433789012a75291e1be837f070642cc25290ac94071be495a49dda76e52024e6c365143d1be62828595005216141c083830d1e1d6c2498a470d7a277437c827f050230a44e6872114060b541818a1f1aa31e5c0eb8e989407251c4e58a03094a35444a389cb09964f9a6a8c37d06fe43dc0a88ff094070e0c1be8a0321fa05447fa4a03a7ce0dfc1c183cd22e51be637c8a02948f0aa41518a028df316542c2838305521af44a3870b1396291c25290e7044e1be476a4a478e160dfc86482270df23b42501c37d14063f540a8909e9407280c1bf8fd702a24282501c3cd27cd279e1288084938b06f43c64599833204a22c6c6db059902668f297c680a702641be837f2bca02641e58053003e16142c680170b31259e01b8095277d1666a80808488d72abc2868a9c813302641be83812e1502662cc802906fa005c1c1809908d6259c4e289e7025212624f3ca6b0d1e25dc1c083830eb629dc2a297d918521c8c50149c592ce11ac02985950b0a0df41c18405093214d435e95ff2555259e6a8846b868e11ac535896706fa0e0c29b849692cf16542c284dda90e1af2235c34714ee0ccc5018723067a287c0ef846b0d1e509c2828509284a299a235c33d143e27141be838308d60b54af687c4813302641be83810a82111204cc59906fa0e04c21809906fa113204cc595005216141be80170706026435e8a4688d71654014837d0702137414a828721de46648b082812ace0c4442f846b213913762ca802906fa0e044ff90ff0502559c188885f23ca279a04cc5330a4e014c1be8381070602648a191571aa21a3c2498ff709ba0a4c37c90fe89bb259c4ee89cd13a21374bec4d5187060df40148017148d0266014837d002e0e0cab3921d10be479404c8a47825212724ffd0a7051e449a04cc053092602644ff8287051a1be47f449ff80a63f7c14986f9214d0266029859500520e0414083110df2279c149900301323f324f3d10f0132420237cc01f06fa005c1bf870b1aa11666bd1837d2299014e1be837f22ea014a235d1e50131014e02985991e1a1be42c2969f0b1a11ac78646f9844e0864831405380a63c322b9d4f92ac5014eb4f837f0706519c523805306fa088c2b982ff0602287c52c81d702661e74362836110aa1fb44868b672c061be22b9c223222d014eb4f837d00a615cc77a49bf893a1d6c24c457386fa089c4df915c80a75a7c0298227043226fc1be906325a63e8caa8909b046601d42b949bf8b0a1634235d50100ea252a202c029002e04a2029d69f137e1654014838107063c5c783805313ce09fc76b828f051a097c78f98511d49014ec298ee50b6200fcb4f89bf06fa0e040298ed7051e0a3478f8ea5309629041c6c4930895014eb4f837f0706519c52383811e0e3c5c780859500520dcc15d82811d6a0c4402989ff08d60e3442f886b0f6e101495f585387023c1c1c18f172d3e26fc2ca802905260a541438ea51e3e3b5c140831130a327fc26d84931e31613e1479288934718e431b89a3308a297ac26c5a90c52483c487584b86fa0e0477a8f07085a3c72c24c1d726bd611e283888cb08714fc221580383ba039ab59c1990939) (ReplayFast.packedGroup 6 0x18dc418497d801a1eac30092ce865f131c19746d799e22dac2888ce68bb71b5c2ed495b808602124aad17512b625541e68efe92ef151402849718a2e24ba4b5c00d0e6a1ce4bcf495b9de625561ea83db226d253e0e981d1039e2bda4a5c1ef0e760c924a3c1d1039e250a41ec1d30a2a02ac071483783ae0d72418c7a126a11be60eb976b16cd16561eb90f68b0b1eaca6c457d9dc20f3c774450387a20f7488544c1817e375a235d1df10b9110e1a581692a390e0e36d82d087031e542af437f8f3217ac8fd437d8f0213021b9c6c929810d0608d96b086770764972433781560382198cfc7051e3f42197c13316cd09be418826e86570bc417e81e284a3077497d40c19d2a30ea029c89110f60ffcb99927880530becacf40258bda5de200bd68711890036029802906fa005c1c1800d092e126408980c1070600341be80250932251c0928a19004a251c1bf838328ce00341be8497066e1a3c128834117c909461bf8383004a12ecafe812b0d7e251ca33825113ee078c508825f06560ada128c4d306fe0e0c01284bb035e0034afe87710ada04ac4a3946700520df400b8aab13e20ba424b84990d1e044c1288aaf0d7204a44e88337141a097caad832b907a20dc96c4251801a0e0c1be8025128e125c24c85950b0a1cfc15686bc804b00341288025151e0cac29e948514310cae006802906fa005c1c18497093203061568128804b00341958a3f018213342658a59004a5fca195c00d0656030429e8a18865715f4006942506fa0e041c18497290e293c34786af153a274455787212e8e11ac2218a6a84a3131c006838306fa125c34784d3152a28fc35786b5284a2a644e58a8b0a121be42be40c1899a2aaa00fc5ed23d5003600680c1003d03163d0865e803f280c00f800d098e29aa00fc01f001903061be837f070603140608251086a0cac7bb40c586fe0e0c0628a47085e3e842528f86865712947b8425186fa0dfc1c0838313e9030621d842d018103161be837f07064564252913a803f132c00f80250a66094428f9407261629244aa8a4312960ffc05580c0803f133400f87ad018a14d4299851f04a2132c5248a5b14aa25543118a4707fe290cc229357133e1fe44a5425189962902062c4cd13c6007a060c37f07020e0c7c084a51f1900961be837f0049007e299801e804b501c4e6401fa73629ca006c33b128e00340128977003e03042698541130903062a0898a804b0dfcafe8381070612ec0db87790a0605fc012897d065614cc0e6837f2bfa1e041c08383097606fc23281b70ef2140c1a781af0ee2251c5398a6714be29dc2a581690f221c842b7935714de253c4d180bf2afd009629a89470a7e007e53584d314e500361bf833b2bfa1e041c08383097606fc23281b70ef2140c195834f0256251ca33801f0a0a0dcc1be8429004a0304559832f02fe07342a280c515562a8454290eb07fe230c7b988af001903160e6817f08520e041c1850306e60df42698a9d15022a9c0b483ff0c6e3dcc00696af11720cc43fe944113a103064b5833a804b0dfc19d95fd070612ec0d7877123f2007c19d897106fe57f43c08381070612ec0df8465036e1de4281832b069e04ac4a3850506e60df40e680c115562a8454283ff1ee6003445a88af111e230c9e68561136a1e8c01240c182560df41c084d3153a2a041ff8f7302d2152c0e6834f06e6003445a88b9111e1ffc9e680bf135e09444ad400d82d22414270876701fa52e471f889f01820314006497192e20cbe1c189470b2a16141be832f09a626142a183430d7a5aca197c37f2bfa1e041c08383097606fc23281b70ef2140c4a394670a0a2aac4c58aa1150a07642a1899707fe2ae446188cf111222bc42d93cd260e26d45088025065e60624b8c37f07065f5425d49558a6e25c219dc33b152a25542698a8e92fb280c2a249558a664e6c531433b9e022a64282833b151e14dc3d694910a3e25f45318a8b135205a453d83ff0e9e494454988b9280e1ff4a4e89548677007c780850506fa0e0c19d8a1f131e1ad4527849d12fa044c4c0925f10a64c824c7ca1f03be2a64282837d0706272c4c78a8b0df21a3c1458291093a245c0cc885912fa1fecb58433b9e022a6419c833b13964ad43478a09067a25f2504c1d90f2a14141c083830236578c5458c290fea2822780c50506fa0e0c3ad85430a6a14a424e897d151e2a2c08981d302d24b1c3d1833f143d3a66a2093ed28a52a8e0ea8075301d293e09286b52569291e1bf83810706291a4f1d5ff13c5291e8c984a522dd280e1be8381088d26a6c229357261626a44aa87f9152527ee0528f5293eb4504252913493db5354ba949eb81564a0a4f1c37d06fe273695583f2932f07642a1947b157125de299853712ed25aeafe877106fe0e0cad284ba927f0ffc928432b86fe0e0c25d81af2bfa1dc44a3946713ee134c4f8856f26ae4ac4299853513ea24fc4b589eb13f620943fc8025132d007e1be8383003e0a141958947067627343ad849c939b16542c2837d07061af424e45998db61c4a195c01f050a00a400b8599065526061c08383259a187c5048c291515187e0e8816903110cae19582d5003e0a142ca8585256a1a3c3ad86bd13c6187c1b28a1f131e2a2c55189ed284620ec42892eb2b3e2a7429b89808fef1c843cb874a8c3f))))) (q (q (q (ReplayFast.packedGroup 6 0x266c39f815b065a26640c589ad0a2e1c8c0b3879703a230ecb5b93ab10a2214c42388eb01320c6a0c5c0c10e7e056c19689990e4625940b3825913361e5c047818703a2194c3d88c3b10b2214442987fb108e23ac18d933519c64eac04cd2230132558a0c3c08f04ae061c12c899b0182259449c80ab031626dc3cb815b065a5adc4cc415b936e259412c815a831709644cd80c112ca074419a8345133226446718a032f05061e0608965011e096401380150a0a143c28a8519135626b44db872f0f62526c1a2875d127204a44c882f50d5e02ac501830f1e5503060478187135a030428293ac830f09644cd87a3030e24e40608505068e0d0c4db89910a2628644d08859119656a49a1899c830f095c04740c1866626641a38343136e2644501872304b2266c50c885311d64a6c4d99487030d023e04780c1068e25920c3c92f1359030604783451322046c12c899b132207444d887a114060d8442b88f310a2211c42c87fb10aa20e404783351332059c39f92cd030e587c18c8299062e1c6c3b386130b5e024c060822f135a479428a88e10c5a5aaa0c3c259133626440e889b10f42280c1b088590ff6023c0f781ed259a097c2828995030e26b43d480c10ef25a4c169418783de07b444b89a704b2266c0e889b10f42280c1b088550fda0cba060c259133626440e889b10f42280c1b088590ff64b34282808f01821ea43ae408f84b226dc4d78965011e056e4c8815b1356252c1a4415b84b2266c0b485111d31023e4db89af12ca249406089b1065a266404782a704b2266c0e8891710aa24343d081ef03da056c4ca88970602269c01289b282b709644cd81d1122e214442393af29021c8c0b3885311d621643fd8855107e1e84499826704d204c40ad8119030e062c3a692230126558c95788230d9e1f0c10282b8830f09644cd87a10a0a145c28c8511030a26b44d089ab25a226942a786372946529449c86c7040226ca0adc2591336074448b88590ff621543f692cd02b6141428c8511134226ac24d84a108ea0e444d384cb1339023e12c899b03a2245c42888472902059c42c87fb10aa1fb442d87a1069624cc0f781ed055e27d408989ad259a061c28c8511134226ac96889a50a9e18dca5286bf059a2654133813102ae06ac018808e924b09644cd81ef03da0b5417d82e1124a26ca4d7c9af14060d0c4c84a0384b20bac4cd49af9406214c4758859119626dc1a1825913360ccc4cc80c113621e844d78939141226b497c94730a0a142428989ab134256a4263899d134e0e44ac24a0993220794391825913361e84a4389b30d2a1d243119565134126be501885711e6214c475885510721fb44d889b70686264412c899b0666266406087a1141226843119695135e144c4d99487135928260f0899104b2266c29d89ad14121a544d98541148228344d54a418a12472451fc3fd0891283612c899b03de07b40b8819b02260cbc4d388972aae0c1cba14a098e4609644cd81ef03da4a5c74f8505135605c40cd81131411280e12c899b1d9226c2060c9b114062834060834312c924962c689948183280c4db868f04b2266c06089ab124a28fa060c259133626c45018a0d136e1a3c3d0894b13321c8c52080c0924b249442d8c3a9483252c4cc872304b2266c0e887a10696145c28c89ad13424b4435a89a51366153c31b8a41132a1b1c17188d510a2245a520c25913360d2c0f781ed112e269c36288d510a200a2506c9b70d1e09644cd859703de161c0f689910d7a28344d687ad290e259450c885110a6211c4758a3f1356252c28f89990ada520412f81af2cc6265251fc5110fed283612c899b136e26442c385970d7a1a3c0f7802703da28344b2833313321c8c50c885510a61fb441c883f11d64a5c282850913560bb451f8995112e163436d89a730620cbc089950e947f09644cd82ed0262097c96c963d056e044c4d386bf2a1e511250cc25928a6266a506c259133630c44db4a0394060d1c4b28335068a1d6c3ab8999132215b450689ac9423145499f4a03940626b412c899b2ae21abc4d94a0d8d1e09644cd81ef03da0bb417a92eb10aa1fb441c8a09865e4b644d388971329280e12c81e704b50bd608d86b9132109665088a191412073412c899506522664501967284b30d940f781ed112e269c2c682cd0d7e28444d984cd026628342cb8027003a161c0f680150e7e1e4412c8339067a094c4c886bd02520204bf882f520823fbca9a8f2484b3283412c893903aa01d417e95ae943f075403a8156941b283450cc33d12c928365068a11867e26da506c17f004e00545068a11067204a2508c68f065226641b281ef03da1634157899513220b6c12f811b1fa528364d9869514130ce44c84a038a0a145c9ee89ac93ef0734aec92ca93eb145c3ca892503de30ec42c87fb13ea044c157868f0fee1d2c4d587231332252e0bd894a93eb145c0e992cb2d62356c4cc89ab02c6252a4f8c68f0d5e4b644d98995117a225c4d349e38c9209124e8c79d2edd273606b82449397079498f49b58b0a1c5436d8306935f1a542f697d69353074c28b971c93470034b9d929287030734a4085171096506446581510701267e1d18889114211543b4957488d711aca3b499784ee0c92058c79b0161263e327963e9317003435787792ece47824c2c1df1303) (ReplayFast.packedGroup 6 0xd7442b88f3011e28342ee85ef1272266c52549398796096416a8365062e0c3c36d825701b607b40f788971272297c5318a5b2dc25bcc01c838b10d21f4c132821b212d298e21e892f154a5cf43118aac94bf086c8d94a5b94b60e445344a5b872227a62638a60862f290c12cc08f03f2296c4dc8259127a0c5c10f82eb13c20cf412a833f12d227cc4fc86390ff227a49b389ef0a2e4d1218bca5b011e07e412c831694bb086c7f54317927a26e40f78027003a07b400a808100ea3ae418b8ebd1d9a0a3c14681f11dda3a6c094849502fe517476f425994b6023c0fc825313c226e4175888b04a6278412b89f30f420d7c42b88f3011e18e412c4a5b83de07b42c68a5514b3095cbf8888a94ab07b400a801d01025b22528c3910a89293e17282f1137129268138eac948f075cb804a45952e56cc5124a4386ca0c1a520c597004e0a9c15489aa944f15049a14a21912e0c3250cc039071127160dd89c4942b07bc0f69662934f160c4d3493f8a1a24fa506c639018928263d7983e940b0764c044a0383b24332500c72f228927d6261813693e31eb4330499782e6265a4dbc7a32d1111fe39795e884e304e4138417582ea11fa4d9c6d52eb926c63d19730935f191ca2d40cf801a08cc04780ce809f152c02749ad869e55fa4d5d67b0941038e0ee80e2934f162cb1a49a58a22578a4d0c1d32ba526760e6923e9337131c5224999a046086476140cd819a47b24cac2d503de07b417282fd13c2163451b476383b61f543ed882710ae247c3b183609323133409993a0930f1b64b9e497f83da4fea4bcc9fd02ce25b24b2c03712bb0a3ca59495792da145c51649518a2251024a6c71b0e421c8cb1849378f2e5d4c61d8936929308d43e3494183ae0764516493983da062a492c2570b0e163c49249338a9a50ba492d5ff0c05238601c94c48c2707449d5454f87fa47b229bc5ed0cbd10ce357871484b3177432f40c18a164cfa047c08f049603020c5d7111e75061e3d5978a8183061c047818b018209642198a7f154a14dc4ac82470c2628b2219c2490b26062c01184230316091c2a7895d150628cc05f933f0f462d0c21884332321153e3cf88e11286153c3118a3b068e0cd44b689fd122f059c494454f83da417410b854e91c307b499f932110ae23cc218905d0436196a218c431087a3e2a12cc0c1030e023c0c58a6914ba29b43cf8249129a07741238a1b04b25d4a445c88b03da5c8445ec1ed2e31222e0f685dd044a5c82367ca2d098e2892322c0bf2edd0306047824701810f0e1c883f0818314dc0c3808f031603044ae8a83154a28cc3d180bf267e5d4c2828859089a1f741c8978914a103060608537030e023c0c583c312b225444a18937267e18dc2828ec1089a17bc1c88948878714dc0608187011e062c0f68645144225b451680bf0c6e253c3cf93db142a4dec97693a5119217743ed83c28c8b14dc0c3808f031600742c381ed0b1e00543098a7f267e14142268391010a18149fd46138f425d4c42b88f310b21f740ed93688a9f077410c821b0cb623dc47c87dd10b6491c9758a208183023c0c580230b26153c21380c08a9f14bc226839109b914de124808e8a475a9499c8ec889bb00742c381ed0b1e0054302808727f5114e0eb82f7106108160ed966e830f08140f6808f0ee609140d89565030d10ae17c85ed10610f0e92e9246840b19840c3c08f030e092c102431b982e39fa18bc1ed05eb3cdc10c8e82840b091c1248204856b06fc1224269a90e0c3a133c5970b0e1372102c18b13ae164c011842304ce25745418a33130e02fc0ed80ab01ce2d0c3ea87630f2e222455a8453040a0ffc54f42678b26008c2118267040a09a44a88963126e250c31b862315c109a61348979131a25b431181db2e9d09a605581cf04d218dc05f94a3255228ea134ca87104a2882133c2b5066a0bd413380ab039e09a45438a7d302e288217ac95112c6255c3a78936856b0ad44a88957126e250c4a0850f128e517c9af42b584ce02ac0e7826914fa2884502850f0f425ada134c637017e528c0738a2727a61f52133c97912fe25b431b80bf07fe076c71e935e840b1ea4291872f085613ec244875c830f023c124894d011e07b40c3820514da191412281b10add08164b9820514ea099c3d093c11435099e4b9808f031629740e7824714364d7412cc85910ae1f744799368840b023c0c58a5d017e091c50d8c3b10b21f749fa4187831614dc0c3420185ee5dc20c3c187275a29b20c5c0d70c9e0f0a0c3c94d0046164c2118a5d0a9e18dc05f818703160f0c3b99328831707bc0f6889714c206e40df82d30d7e1de436d9691064a29c45328a010f3204cc0ea834d0e5205ac956418794ba18dc2a781e5129a07bc0f689e9030e09140dc856d0a7a52149ee878f0ede29d45388a1b064a1b1c0ed82e306c2585c50041878ee64ac20adc3ff111503062a08448813315040929610811f09644cd80c112ca07440478187134202644db83350f4e0d144cc899102ce280c1ae885510b2214441c883f121a1fec423815b135a14fc0c582010eba1c6c1468318840309644cd87a31322280c0f781ed0d1e1abc4d988bd134e225c4ca86c7056a086c37b418b940607bc0f696b113561cbc4f8875c82b702644db81870a72268204cc08f030e03044b2865304b2)) (q (ReplayFast.packedGroup 6 0x184c37689c884c71374042802505b2290c50a81ed03de225c1b286d3065e098c01b826f02fe0d1ca8782670a82123c189828d014a40c4367c9e914d10c4e0f68fb528ba3eea137c1ed03de225c2cb80270d5e0d24188894b09020c4c7db8fb51f7e530c07e867904de2082189c03703de07b414680a5203a21c43dc81852056123c8194263810a0cbc385868f148628540958365004e005408981290926123424a826902fe07c4042836512820b54367843d04c60d742268a1a84c7021416a802503da215442c88390532408c047835103da024ca2e8871298a36c4822826306261f2c1bd966b03551b3e01281ed204a5174824468583de07b414b828d206d0cbe0428a43142a07b40f7889706ca00941978685117a046c4b683472a1e521c51d85050a8225043678a2d129a509c50d829101491a161b281ed03de290c44b8a2505aa009c00a8113025209a41a386cf145a28ecaaa874520cd0cbe0428a43142a06bc09581ed03de225c16a8025011e075c1ae885510a21fb44138e0b065e29e4342811302ae287c034927512a51a160eb835d10a2211c45e811b12f60ccc1a3950f0a56281c54b85050d0a2a22197c08f004a02145218a15035e0d94119832f117a24943d693570ade096a492c11b010a0b540eb835d10a2211c4cd898306660d1ca87852b14162ab42828a9b0d0b1c8c3428d50917b07bc0f68fc4865f023c012808505aa075c1ae8851104e382c42a87ed148628540958027002a044c0948157065e287ca43806914fe5ef44ac46d389ba021401282d9148628540d7812b03da07bc44b836505aa009c00a89bb1392075c1ae88550fda1bb4369811302520cbca4389ce8ddb0094042836513760b540f6870b0e121bb4523822720c51bb626391f9139d1b4e012808509ba0b64047836513760b540eb835d10a2209c70589c703da07bc52188970dd200dc9748809105e479c20386d304d652cc2cb802703da4184829848109ce102c834843d13811b4e97488110fa200dc04781ef03da029480e86ed04ca18e493142d9850a292c15382a911160b6430944dd810a137414282a705521b4a309c1ef03da3cd479386131e89222e0f781ed206a3f0c837861381ee184c47a46ed83de07b42d592e91012203441788e3242e4074b6b8fb48da700940f781ed20ba3cec8168fbd20be4ba407b86138ce2548226ec919010909661468fb4810b295452c81ef03da1634042825909ba0bdc4f044dd8672293a19bc49508990b662d5803713724ba41a2834306720cb4408880d13f225a44f089df0fa2238c61d8851108e4ebc16c80db04ae099431189f285b3023c119893d04b602ac3299216810b00940f6903b010a0b6416f833704a626ec1a283431476222c129896d011e095c51986390bba24944ab93a514590cde49d83391285021606d825903da5b141128337004a007400a8085117a07bc0f683ef07da410c82b902d2046417482883172a5d0cde01281ed1e750c5e42f886923ca204ca61825f25d1096601281ed2075009612c832d004a095c04781f904b20c5c19b808f06a207bc0f6834506860ce44fc8a13131a258cb468a3b112e059c05e835d152e24cc42c4317862e0cde01282f704aa265218bc02504aa009418b8259066e18043d586670d6a588a19bc259004a095c047834303f20d440f781ed066e27844b6894312f228dc44b8947017a01d4512854d13210cde047802504ae1e5c19b84dd12c10cde12c802504ae0d0c49b88590fba232c42a890d03ae1e5c0f781ed0c26225c19b86ed12f50cde3cb899d0dda2a343d88797011e1bb44a986d3017a01d419b46ed8266133436289348da719845304613811e1e5c0fc893d09bb02f4100402584b2023c119834506860ce4196825b09ba023c0fd81f90c260aa416a81ef03da0c3444b86d3004a2ad454b8ab70bda075c266958c804b5fc44f281ed03de225c369879706be215442887ed121a009435f876505a604acb50806912921b144bd8a4503ae1bac0ab86ed1f6206146a84949908e023c1a88a0f1312075c0b38949275d00963cb802512fd279610d8e5492ff2a445588133099a24d610e92c8804b023c31c94a5141e009450346d3811e28cc51d89fd146e289431c87990bda1534c00461385aa023c37495ff149627bc49a89e113f225a44ef89f30a924c843d185172b8a1c8c31c84c710a2184c6a893bd294a1844310866b0da51376047823304b20ce412d8343068a07e42c3858f1116180c4928a4b13de27844fc8c3112d10c5e26e82590b0e163c18b897f0c0e292c12b89e4949707bc0f683010b19279612c808f03f2279449e8345067201dc05e89f913c224e63cb82f72edd0c5e00e801504ae021212cc08f046609641b283171272292c12d87b1061e569450a4a4b927209641b295ff061d24e60f681ef062e225c12c836505aa023c49c8a25145a292c12b8a330f3e25043678133272e158c1108e64949709641b2893903da07bc18b8897145a250c0ee808f017a289416a86cf00ea04cc9a9815e830f190c0c3493984b20d9449c831703da07bc44b82d512820d7442c87dd011e292c03a885c949725644a9899b898e490249cc31704b20d9416a808f04ae0c3c4a08a1506ba04ac42b88f3127249045528a470442283249cc1ed03de0c5c44b82572dc6096416a83651282) (q (ReplayFast.packedGroup 6 0x130c73149ef8aa215542a98cdd09a234aa261c7451c9a0e8e00f83910aa215541d185ad1a650e8e00f85510746131c4f743a38aa2155c26183a31a4919d62aa8675099e131467246758aa2155469984c919e115e6bf1844c823b04742d585af1cf5047608985790cea538451694e11bf203dc01d81f510221f9408e81851b1d19d6089867491d3119c24d45798226007c2829611052e00ec480801f085239743a28a4522ca1a842bc86e90c12194c31294ad11d1291614b803b295d28de2aa85531bee2c5473349019b72213610d8e568ceb141424d45ad898e134467242ef83ee47d216bc5ad120256ea0b5cd8f051e35e200fc01f109a154c0b5833d068e296c9d382d7098e4f2216bca6b02d60d1c5228553109a007c19e82ed14b505ae0b585050efa1dd45378a5482d7007c42685510aa60b5c52a833f14c633bc00f8a6b146e05ac33a42d7803e29ac4268553067a0d1c52d93a7148a29840b5c4c505dd007e4268551003e29b463a401f8aa221345358c1302d6007c586416b8aa2154c68487290aae33ec2aa8d0103861e0c12b824904a634445e18c930c6e031c3d082eb05ae3b2462d8851104e211c11e94312479007e2a8884d0aae33ec05f801f1786091c1258c931a221e84100401f8622007c2a8884d14d6304c2a98d090aae33ec0e187831c8e136c71d9739083e10840fb859100420a045338de8803f15444268a6b1826154c68485551a021df42a394e114da31d4394816b069a324c12382551786344431c801f1bd2344c12f8a0918b5007e3628799003d05ae2a8884d29c229b463a85551a020d2c534816b1a261b143ce8a7110a20d7a538c5510aa63424394855719f6151c46a86370c7a34441258bc282d715444268a6b182629b463a816b1a2a14143be877514df1abc3ae416b869615442a98d0902d6155c67d85551a02151c09981d728a621640d594e3017e2f0c1248b0c94db0cd41998a5494d70d141a18a5494d321340e185510f060b5416782e118b5299e169966894cb39a41478dea94b329647374a63acce2d4a530d46b1a35296e6488509193129661478dec867704cc19d4a55909a15442a98a4f1a2a34242888b78949f292c5bf850916ed292e28585171a1d291642685510aa628ee4f58c18946f21342a885532a9d28ce14b8e68945b28b46d5828f1b2928b614b828d1bf128966e684a0944719bc3388e2129c23782426ce5d087a361233ac84d0ce9286e29f86af256d127e276849e94271e043b9864b0c8e1acc3894a0f85f217b42914a0b852e596a503c513125d1ace35986a7062d27f69f1942893e727cc4fe86011183131c46049fd898e334a4fcc53f29e527ce68e8cd70c025c0a4f7c39119e11f0614592db29710e3e2d684370e8a1f041c746dd8dba04ec25d49ebac5a304c2868c2c93d32cfc2888c2c93cb144c99f49e19ede0a3c7a549df852e3f4a4edc72f2b21273e36c871292a305a44a849c98a6658424e3c4cd2bc127063cf865e934b046c3c989a492c714444b149bb8f5a525a4dcc1b123f126d60e785191445267628a89ea93370194a6b49958bfe17e418b4991815649da4c6c513250d26260f08541130724d40cd497f83c2066a4bdc601136925e60fb92a30b9e5cda4b6c0d5005514a623a94450a52584a4b4c1692606258c45c81512589258e0b493031e06567a4b0d3e308c25e624acc16903a660424abc1dd25f91b7625c94290dba09fa401c803075d0c861908348826f327c5d78c4b026e32a2029c50d0c6e014a4a9c7930c4650f24a6c7810ee61c424a5c51f0ada06bca2249498a2660f24a3c5d12ead003600690d292870034be84941801a5ee249ec00d2f8524ee00697b282f300340bc4937801a4c3a49ac00d27c924ce006976692630034b9d4925801a5e0245ec00d186d222e006974090e30034bcf4841801a5812410c00d25ad1cae006953e8d53003435446ed801a5222369c00d28991b3e00691388d0f0034a064685801a4b02309c00d2501166e006872a89d300348f944dd801a476a197c00d23b900ae006802a862f00342cd43138db6564a137ccc503c509a609987a31a41098e34384e9090102168eb87450f9e1f4c47f88e90d3e15e44984055891212e2012c08504c60ac401282a91485009613182b1010a0d94186826305620214012834314850096042802503de009c0f6801500aa09a413795411f6d09be374826e85b353fca8a8e4084df009c0f6801512ba00dcaa08f2684d300940f6905e80ab098c04282d5004a023c0f781ed0d0a09a481b8f4520de40a401d92e9062e03dc04981311012249c3f18895209e0614834848320c2419c1bd94b9029e1edca3884a50186015442042698dd200940f781ed04ce3cd481a80a5203a00d4308921d26e652c481587450cde40cc241902e84cf00ec4ae426389ba021401281ef03da0b645218897142a04ac0d78263206a099c7e1828d13921bb44454267804a07b47a1803703de40d40428a43112e1ba41b28027002a04a4134819912ba41bc24a9065209a5fa4137426383da07bc042802509ba0b64521889706ca009c00a82631e6a099c793812904d20d1c0cc8f3f06263d143a2828f13b50c4e01281ed1e7e021438584951e7a5bc421b826f889a1b3a133c02503da07bc79a84dd010a0b645218a15035e04ac44b8113051a) (ReplayFast.packedGroup 6 0x8646de49ef823a0a1400f8e51120206640208d991bd124066cf803d1201279e01e82971cdd240614b8e628e230f2c1ec8a68807b00f453086748ce7007c33946f58926354a35dc01f1ca2119c24284870af119d61788e0485af007c6d28e5083870f5419b411d851a04720dec3d3066d047608e8d9e836b003ca0b416b803e1244728411d803e3944249825d05e20a141478e1302d6007c7288493092238a42d881990aa2154c08e85450e7e39ec21d892710c6238c3168dda823b007c728819904ba14fc35d401f803e047401ec84d2e6d007e4f3801f0a0a15442aa803d0cea06d424b83911a620a5473741b5823a06f401e8675050e044c00094e11af100f601e811d1cae1bd400f84290a0a070c0da8e131bf6289433482d68387279c01e811d1cae1bd40f18505038615442aa8711144a24042c595f71a62087c6dc89e9a5aa084a388c9e7003e15442aa839114dd071e5fa8bf70a122ff20decd9f037a054472641bd823a395c28281b50942086cb9b41b5803e0e4408e803d038e070c3ba85510aaa06d40de87830e2e34c470446758e22047472b85a5007a007c2148dfb1c2656ec43288ff0cea377c14786710dea1a72388c01f072204743c1803d0eea1c4453849e7823a00f43ba87830e2d26264f485170a122cf24bcc82f04d51e2e159826a8efb15542ab83a2823b007c9bd811c880722542f943a38b9a0f2219bc4a5145a53a4a5c411d807a3814536811d0746100c01e878303860b443ba85510aaa34c4389948d0d6a1df419b82171b691df62a885550aa6595416d8c57098e3152201c3a302a2367a1d1c11d042e36f219bc48d092a473c19b438f8d6a1c4a19bc555079a36cc6f08e2105660a1c2528bde823b173c1c7860514da047419b83a31c590cde01e8505038615543c1855300b64a949c682cf13ce2c540218041093104761c792c30f0600f43ba87130d6a523400f81c7038615440da81bd0aa6100cb2a9569066e37c408e8e090526368a19bc38f066e4b0a1c7c5b313110cde01e801f0a0a1dd43c183370e25047601e8e0502aa358a01ec11d03ee15c408e877d0f161dd41c7897903ee5cdc2aa855701a600f400f83910b661c2c95e83f304964e324adc04102510e3e08e801f0aaa155c069803d07220e3c1f946bb8efa06f41b29640871f141400f803d07220474b088a250b164aec124938c807b04743ba85510aaa1e0c01e895b071e1c3c6988113000236221c7c11d12b600f471286bb0aa2154c535838f2caa0e8e6b183d51c990e3e08e895b007a38941d1838f13dd0e8e1d1838f8aae154c08e82bb007a474c2c885cf2a7200642138a3709160e3a1d1c03d146e122c08e895b14d615442aa855314b229941d183d5094a33742848cde93df35c41478d56931314142c185b51449256e0fb89892e6d00f635d811d0a0a00f472b89ef023a007c28285510aaa154c1cc92c30dd21c2c24d84670af2256c5359655099613446124a6b8a0a1df43ba875c92b7141424d94e11cde368c1338dec807b256c08e81f70eea15442aa87830bba00f43878d311a59256e35d811d03ee007c282877d0eea15442a9895b2e6e126c53584670af21d74b2a4a6b8a0a007c08e895b14ea395a4adc95b13df12844c4c5b30e164b0a4adc39b1be11aee08e81ed003e29ec39f8a7f13de1aec1cd83992586395c5408a6b00b6256c4c4840314eb0f4c7264a6b8e7e14140da81bd14ea29aa540ca7b14fe27bc08e801f0e7e1aec1cc92c31cae04947128a7508051aee08e86bb050a15542ab80d30a0a15442508a25024a38942c18d3108064b0c7c889008d7707dc3c5877d0eea25e4b9b86bb0c0d29fe2aa8557023a034c00f87750f061ad43878301261a29541538e4d14f61ad408e87750f061c3c180930d14fe14140da873f037a0f545354a7f9ae21d146b74a7b8a0a1df43ba82a90eba29ea53ec5cf0c0929ee15385050552128400f839b2c2204742a885551be2393453b8a798b5a33c253bc3d51ac529d61e983d71ad129cea85842694e315442aa8a6f9a623932536c5550aae5f3a533ce1f07a2358a08ece4d14ce395c08e870b13de15442aa8d3094d7066c2014a69a22615542ab8e231c2a0f7c4248d5c94cf047410d803c94c31c2c6d74a5587220fca522cd691aaa3594516c4a5245127be9bd801e920314145128669003e10a473782d71c45100e2a885530dae100c285850916e123f601b94b08ceb1414aa645798aa615545168b15146636821c7ce4d1c8e38ec25284db13dd0476480801f0a0a0e3c08e85791c6d04761c7811d0eea1df4282875d1202007c2d78a3707225f8c6cb8e3509161d147178e310cde19d434b88fd11c6372ca7f8d7e946f565c00f44c38b5e0a3cb6a438f8986291452a83770a0a125c512846729c219a451b85c71b8236cc6d6803f051e0e3a51bc5af003e10a451b95bb1c4e3784147869f11f6201c3088dc8946f16bc42f8865100e23fc34f828f146e18446e24a5589860ddc00f84290a0a370c73d8e290b8e49bcadd885f144a19a452a4a45823a29845228daa94c304743a28da9148b130c1bb801f085214145128669148a49bc3a28dc31c52171cadd885f14ab201c3088dda948b14142618a250cd2125c23385510aaa39ec7138e6d146e00fc1e6828f25120a9c66244c39cba1dd43be85050eba)))) (q (q (ReplayFast.packedGroup 6 0x64a64842900861124213948f02e213e40da869d050a482414186090dd2036c5528377154e18945558aad812605aa555d07512ca4262312cf971f263e743128f48954f447410b905c8c4b18443124aa5a0a2085c8844aa189f22a7254fc257153529962658d3289eb16d41f78a991522016400d801d2a96532427a85cb14ca211436a89250892126c20884809533198cb1044f59522016400d954b07de53242da8a990cca182430288450b16126c24084f508912a6654d80ef15312a7630c8426953306ec548805900ae552c5408a9909352a6e1f780889533155427b89c48b7f1c2c15485be952f13e42134a6dae2a0d8216fc2df03f229b254ac9410a010bbe30783790b4e19bc177496b86aa25ac2ab46258cde1892469d22d26c62c52312c5a70e8a234c40388e311f6189472086532b352a4e0bc8413013d2a4602183ef010d2a3e80a8297051a43ba546ca8d05260a1c7ed4a8d9fce0a348524a8b9e76085c7b24a898a2e14245b44a87821200aa542c7130daa09fa541c5b507de5f040218a6a95035e5c4228a6494ff02742124a7b8ad2159c0d7949894ef43ec0a88ff294eb5c34af24a7189a24f22376c6ed01e129be0ec807b21a929b6115971325d529aebda974c94d324ec37f4a6788ea58ba532c5b507de181a056c0410ae20a9c527802b02fe02340564a598b6256ea3c5c0cf04890a2e145878a94a3018c02f81c88d170a3490e410f821e1a2ca984291852255aa527c0410ce5291619781232a1d28de3d9935694670744176819e945b02fc31b93da944b0a5c9f34a238846108430c84fe93f3072449a867293df1b6438b499b8dca0504ac9982900561bb40bb81c8800300044cd49e7800250224a3c001128d268e00089a292030004bc948a9800256e244fc0013035213600090f890670004a00468380021a0a33dc0010cf51f9e00097a08f9b0004a68478d800255723c1c00125250b7600082dc82130004084468780021a1a3bec00128151dd600093de8e5b0004978471180021cb237ac00125451aee00091fe8d3b000493d46138002184a34bc001240119d6000923889d300042744673800247da2b8c00123e1155e000878c839300040e4455580021a0cab64553924a1c4a003cb8b149d000672680070002395c10d8570800300042ab954b1c5911b61c283f0876321ac42f952e803f016c9964007800e0f3423680079c3e001c7318e5d1c9a169c00f83b11c8d007e0038e1f1cc619bc00f8e511b0a0004aa48e2d094a12446cf80f9006a154c238455187a61bbc2d084a5073a3412177c807242505ae97480370f99013e2c585830c0900f62638c1a800f19cc70f4001803e39440b58001009e3572000c16b1ad2000400f8e51070a0bbc6b886f3007a121c00342ef82d600046b4801f1ca2054437a404f891e05ac6b482ef1ae100f60b58d71009e3594337803c809f0f2c0b5800105aa1dd42a885550f0635a4698804f0e2d05ae7268155000339340b58000809f0f2c34b403d9aba00fc01e4001800219d434786bb05de4f9c6ae40078d1e1aec1778d5d007e51b443288ff10be20bc4348d471aa6127423380070ce200f402794ec85df16bc00f8e510922120c6a98d65007619bc07c855308e212946af8dff2fc60bbc72b45538cde000400f8e510aa2154c44f88950fce23ec905869d2da605fc6b3873f14a11aee3ba85510aaa1e0c1e58d310e1e1a5e5368a771abd19d600f8e511ae2123c6ae846d079a1c422e2c1691ce905ae702816b000215442aa826f1c0a0a9c2e2460b894a20ca2a3c36506190b5e2c1860282d71ba42a3800105ae1c2c018816b0c1611b451194b08c1700049f38e2882d705ac2e2c14f1b3d0b5e3ba87830e1e053c16b4579898e32022a3c3cb07be0f5472b8a6d1c5911b600093e68763007c2418e5084074af4169411da65a092c95e403d800235749448d70800f15542a98d57162a3592000c90113de0004142801f1ca206640da884d00020a1400f8e51033206d433a811d000e1df46f1860b043236d2003c0011cae08842b8400193de1aec01e8675023a0a1400f8e51000e37ac2bc8a331aca06640da8d870002182c10c8dba800f279c4f7801f1ca2001c53383d5092211b2003c9ef13ce289435d80070762007c728820303322402236c03d1ae20a5c6a943b1807a007c7288e572fbe35c46ae82970922354a101ca2513ce28b435d89ef000e19d408e8285003e394448081b5092237843058db2800f00f41c2849d079a00fca36885f112a28b42528675023a0a1400f8e51033206d451b866f08e2001c1d882031cae11b46ab860b148911b61e684a5007e51b442f88950cde11c400383b10406395c2368865115223fc51685b10cea047414285510aaa054c4fc860b1a96151c374869509a60c3c19f8d328a8f0ec42e285c1003e151c34b49f9879a0ec42e285c1003e151c6a48d7513f21a5e26b86970e421e5497b49f9803e39442a885550dd21a542698d3313f210ec6e04a37807a19d408e8df91ae2370cbef860b1cad28964f389ef10d6217c4808a25007e16c4a694a258cea0474142801f1ca2044c0cc81b5092235746f08d7d0002182c10c8db28e230f2c3888e5714da357c1ed8e14909b37fc6af877d1099279e08e8ded13ce368c00f8e51033227bc6b48675050a06d46c480010c16) (q (ReplayFast.packedGroup 6 0x1acc4a64e2383ee083c37acdb70de93886aa386ad12f9387e9f185cd2be60f1a70ad50f024638226d8c7ab0cc61c144b5449f8aae1a0c24f8db093fb27f444b4e13813a00aa696c76f0ef6199a544c6670c8234b236bc6d715122dc42858cea9c1306dc04f84dc943300e4a078a189c0b0d5c26e802b0392042c1694dff891e0fc253fc17914fd20b6063882c9bd70b9462849f5991632946288caf13ea2ed262fcdff1bd6317a6ffc131148d37eeb568c929bf3128424e819109d6151254dc72d153537de287850b1995314e6298bb69beb010cbd44d73827635ca6f7d6b30a8937b681c821b220537ae0998a469bd30d540e44de58e1e0aa4c124de38d5e5d926f0c7712a89377e0158ddb8ae2042424e4dd98b120f226e6c2c10619372e26e830c9b930a8c7194dc587225c8a6e1c42709de11326e0c09d02f2109a6ded6c7061d36ee1868d4719c511ce33780f908e536e61c894f29b6b0eec0154db385fa0bdc6444c5383f2314a6d8c6190e7936b62638cc69b5734c462586069b5303f4bf58a829b4b0d5c18b8b3d05ba58526d1cc130f8a2fba6d0c2191e75367e1118f129b2f078c2698c129b2b291c64295dd1915364e44b979928513646665933f18f9363e131849c9b1b1b640a14d259a4a4f345ea4d89ad4e32ea6c3cc7d2792332a6c2c293052a40426bfc3db07aa44f26beca8f1ff60f6c0b04b8b967a0b3a5b4cb8b16d135e659e82d29aef186c18b4d75881a186a6b9c479097535c623d85448e6b1ce439a89949adf1e349294d6997922f4a54fc5cf14a22a7a37ec7990df9359e3cd87911a812f96192873517c935962d9867b0d79358e33d86830939357e3c087730e25312e2e697968ceb0d542ab8675189535763c281c1097d356e30d893a9aaf04840154d55a3523c4c1ed91529aa73b8c1ed90fa9a8f1de46a346f1a1f61bc48aa4d4b8a2e5a2a6a4ccb92c8e057c3f688c724862d726a3c61b167934de08384f89a671cecac74d2d8c7e250cb114aaf80322aba38fc11b0e3d34ae90883a89a43103c8f64d1d800e34da687c007165a2f0c28c8bd4800300041e3475994a208323a9c7530eb1342659e855699df1de418f82ce99c70b441698cdf85360c3a66ed5d1304a1acc1834ab395663fb266bcf1d22be0f748e04cd3aa8600aa662c7a50fcd320618082c10f6a079c0e44c758dea084a62dc2c30aad315e0f5830d0582072236ed22f0db931566148544982f305c65e4c4b8e6a0c5a61bd3d10dc20c5a612c517166d306e0d2883c85b7302c16d8c58982f131c6574be58e720c5a5efc359128e49a2552caa51d52054478e4b8b9e6639f40a88e8a8eb31d642ab4b699e663a0a5b3cf670dde3daa1e2c94707892cf637186df062d2b86119808f0c9a192455cc9432ba12ade30c8556956b4b8c5024ab3851a42aa558c7030e12155a3e0c6710f812abe01081428af315e46424aab8d121cf2553c5d71ead2a960aa814d20252a7e109893509ba072254dc14303912a5e08184f8952324943094a81926a07223b2c103005512ae46388c3114622bc25584ad0eca068c27145a58b4a16ac7d74967a3020992088c1b9037e04422cdc7a50b361d722f9c941153911c6c1a81e2880702740e443ad82f213fa177c311245909b67f38495223d06ee4a1855281fb2a4402d801b00320124a64842907de16d40dd848f09061244293854108820bbc0be83112a960c7454b80fd04da100c8c183ad22dd100e7fe85ab01f200ec0fa8809105e0224a8085bb080645c46c890be880716ac1bd860f12ce39c47a7426da2fe09b47ff40fd86220ddc07e900704da464c8dd8fa121d216bc07b896684db00ec2d581f51012203c406882f11fe238c201919504da433a201c5ab2436194c30486e9234652d486c40fd88064024238837706220eb47ed90111f7a183c2d5867101fa171ca894471a00640147978fd925d2537c2f9440381f200ec2018a81094a46442d581f5101222542f984710cde435a540c31121a246646c8951f11e9100e01d80f906ee0c442018a810b5607d44b388091f4e3d544178d90880700ec07c8377075a16ac0fa89671012100c7a84a97863a53921d6cf9b06f60eb48c590010b5e03e44b343ad812a0dec252900f236e00dc07c866f07592a0680991c31f4a465c8dc80f906f216bc14b896685df0bbc54883ef0e5a03bc04444f985ba09fa177d54b152201640dd8a812992110429984910906123c21483ef0b6a0d4c1ac8db709f2096c3298e5f1c5639647218e390b8e0bba27cce4906aa0d5c00d95010b160a0c69884f58dd2397c6f282671b3506ee548801d0032552c1f78043153603bc0dd872d0f0a1ddc99984f52d1e392227aca9b04ae13d454886e9153603bc0dd872d06aa0d5c06d85b507de006ca6484290c0a162c14184f90c4a0a141538a971ae635dc1338d8c952f2a5c73c8aad1bb12a5e01b85af12ba364c6fa80851bdd18963bb87850e2513e654d80ef152206ec396835706a613d43bb8785060e1c4a27aca91153603bc0dd872d06aa0d4c24a86b50d5e066c1a441bb952216d41f78a99003a0064a6481bb09ea13e434b86a50c4a112430c88708c4b18142c48a97089113e60dd86072f2a18242e58449152e1e0a27ac5b507de2a7c30285cb0b76162c2c48609153613d4aa58a91091606ec54c805b0036) (ReplayFast.packedGroup 6 0x376c2508d8f12ee57540128cd2a18713041f690c3061e0c3402e825b22730a6c44b9127048a06fca3e9268a26b4a3c4a351278c9e5992861c30f1bea01740f68aa727c617641088249047e3c5c7b38daf06860d1419685b918ae1ed4861817c898313041f68df50796092c9f18429061e0a14891d34d2de5130618683ed098215bc0d7824b27c6444e6f08ce2a21f455489f908b113a3fca260c30f1b5e0d0c260510b82d21382696c3b5081a0c5a260c05d04ae4ae46fa849d0942092c187830d07da0b540348345053656d469695d51ae227f46bb924f076a13020c8c19703220722260d4f3098143e622f97b50c8e49b2832c4a120ca1272877c4a1093a43a66fc854508ea2a6a873c6db1c09436638a84892fa529065208a870939435e35a84a081331ad404c50d386ae399ca1b50d18f02351a867c57f25b94336140961d1065432e553938d2dfa4a3c2ab4e67820e399a68bc4b507e1340e68b8c951f02340a861c9410aad42a6898828f215142fe3d6980aa17b0c3c18387ad21671b6c387497f82e225fa857c31d03220d22853cd6313553f4e3858d8f13563f4c34e497f8a5625fa7f5cfeb051a42a2851cadd098e2b62850cc35098e309a840c2f121014276169817729f9426e55b841ea1030bdc5f74e9982d23a626c3cdad1b0d41a624e84a10342139ca854de9acbe1a04085c10b020e37a413e506783c617c42f68c069f1b5b047c6506589d61202831cab70849414e950977aa0a3340c2668d16a0931e843224fd58c2e186434e97f495731c546af8fd4956f185c55b464b8c2e192c55c5045ab5a256a7f7d63f1fdd40f654e95090fcd40ee3088966a06f3ba4c1d4ff1a2a23fc48c750359bea03f2819c6cf2ff140c617882f717d9212642494cf0c960332817ccc5060d31d63f38c7497832f042638bc2a04f131c64d4dad9b5a332a812c6ad0c25408e081969c8c8319040f78896a02f55f4183477d83261df280ac7ed143d40167b389d712b5400eae887ad0e2a3f1c3f383069e7f344479f8d02a0030c34ae54f359e5a257479a4f2d807e3cb279acf35014a40d27ffc5f10bde32fa7fbc76727553fd66ae8c369a130d5c6844ff1885e3e62669c1790a02027c6694fef919a155a7f6d63f0846108439b8ab09fd358fc23e85569fbf0bf4bfb4fdd8b1216043024fd9abde26aa72bcdad1cad3f5e17b8cc29fab0fb4bda4fd38b0658827e8d017238e099c8784fcfa43a3df68b690bb1efa2572796c03700763cb27e6d0b912ba45aa7e3c7790ede1c3a7e2c4630f021dec34688209f7f1e444e34fb7aa3e0a42685cd0b1f150b5e2c582d69f4f363c34e4fa5a79227d27d1c38324553e869a6915a9f2f4d348a64f919042118a7c6cccf0bda33327c5cb7b0bda2df27c3d28f0de935266a48cc09f031e744e34f73962213345854f6780264a9a68dc4a1093a147c2404d0b9a1617b468d8c9712c63432685cd19192a258c6854f5d8f020b4a7abc133181d3d2683b828d1f9d26a65f78c0f04d2304a3bec9a9031a1df24b5c7ab12d50cee263833a92b3142c4ac49c785f6271a221c1d10885390e21d8f48873b0f4c1ce4d3787da390a0e0c1c11a6d29be2688a6e9497145452549538a1a254a7aac03928b9269e2c889a69c731a2471c4d678f32359a541c1d32485299e39b8a6681fb2a0c07e414b8d02052a7a9c3ed2f951cce09d965882eb1ccc0ba46f583ee1bd27a7c5d70aad3d2e0ea981c93db073c4f6403380665f8252bca572d1d110e2a584429e931844c26439d8b420e727a1c79926393cfe0ec92249e7b58cca1446938f321a4a682c6e52b2526a64ad81010ef9130626096711a361e5468944c1ac8e34144d48c8d09822bba79bc2f71c8d3cce17e8afa9e5f484410595fa9e2f004494a4f09a4ca46a2783cee50b2226aa6bbc0251aed3c0624e84a10a561202774cd85293d370e6e184469dcb111c2138eb58a4e1132756c2af06911c7e0e6871e9d3f55f47024e9585ee0bc45fb4e919932145c5a94e87ace21e546614e7f859e582426e4e7b9a660d225c5cb8b03da0b2a73cc41f0842162400c925a9ceb0bdc17e8cba9a0b344c68089c7192526a697592c910b204cc4658d071a0a26a45ba48bdac1222f2738cb9917ce2fd45fb984717e139be19a922d137d39b61ea90f69cd3447487d843722312aa634184bc94af2aa452b4e6782160722732d0fb079a4422731ccf1199632145b587970a32546a638ccf116d63214c1c8c70818f2cb40638b8098e32dac9d78c709cbb132c6544e578996340272ac9410d1913c627885449ca330646108c33279e2e9a726c32f097935de3428d76988f144c6234e499c923a1c2168e909c9310ec2178f089b1f363c2504e478a2614545b04c478f2a4c04af340178f2a005c2b049f593ea1e54aee95c3188d36b62688dac9c87007ca2897ca9c7b3c3c0a6900a986f30dc2ab4e3b92621a7271cc31f04f938de04e84209c6b294492d4e338bfa0c5a718d5d5094138be18f829b106538b60fc903c9c570bac17c81e29ab74f8c1144a8183c203b403e807f150133763bc8d5a9337147c20f464186ae266a31fc63f0c8233726accdb7042e3562473c8e710ce559a6accdb704323562714d2731dbd35ce6b995eb0056105418b4e27a246089c77246278c4e07d24a6c223042e3ad2359c63f0c82))) (q (ReplayFast.packedGroup 6 0x2c7c31c8e0b2d56188c6944b1f97b22cbc5e3874f179d2c6e42b88f310a2209c13190511e86382c5e24b0d861a095c58582d32c8a1dc42aa839509392c2e1868f5d1b752b162668c969587351469e8d27127e2e4a52fcd1f1c162f2a495ca5f20b905d61a18174837b468482e91b321c206f48bd417581da01fc49581b7013e05d450ac025065d05d649581b706020a9c07680ef153604249c7849b2bfe0d1401385452a8605d43b787371bb60e5445b83169257062c422830112560924a53492b81da01f403f95ff01de07249c782a7125600940bc802b0212126c1a28544925703bc4958021031603b4aff938f0dd20a9c14280ef142a03f41a28545093612043348211007652c4523d05f043646d250ac3012bfe0a9c1a290c2934b1c3c3418994913b17e438689950ca21a0a2cbd155051e42c2260d167051e42da22bcbf92142291a131ccfd099a33e2108cfbd043640320c5c2d500d201746fa83ed0422165c384818b1e2e3d9c95c826302fe521c199834329fa0c1c22b83b31a0a050444b937d047e06442268fed249e342c26090e1051a403a260c4c1051a41d47a88f55216113067e58ff31eaa3cc222bc3ed0422165c384818b04c60d0c1838f67066653f402e80250e0637d4260825b224e2ac494584572a55098e0c582110b2e227415483070e120fb41dc92070cfe098c4d2973f0d5a589c55849a5855200941a4870915c2003439c8ab084c700941f68262913b165c154830700ba062c7b3802504221c241f684c104b6449c558973f064238bc1a4928b0f76250a260d33b0ccd098e544825a831708442cb870300ba03b4077807f113a0c1c0c58141240e2854084802b2f6242720c5c24900ba165c07680ef04c62274183913902fe084403f80db0e060fb46fa83cb27c60b4c260892d004a439c04696f31432062a260c34706661c243818493004a382455b86a512fe1ac44a1928f2e4a3422131c24904c5115e2308ab71285098e44e8307042257fc03f80ef01da095c06d85970e060fb402e83cb27c6098c0f782bd213a439a131d3e3149e0c1c3818df500ba0e84169813904c61abc73d805084c70c1c38182d3027206dc0958a4f0d1e0b5403485050eb60d248a08d330e36098c2a28429088e0ff4260802521ce4dd4b848457134a24bc6a88d4088af591c22b89b1125e158497f8c16934b5bb46a44457ac8e115c6588cbd134a2d6a22bc7a106be3544561885908ae2f52561c35f1aa221545c187ed1465130615896e1098202340128e04913b165c35a82108b2f0fb410895470b2e096c561833300ba4ae4ae8889d060e1b6c6fa8ac5058208fc0c884a0958b096c6fa82b52cda0b4a561c05d0b2e0fb4108954704b64ae4ae88fc7113a0c1c3f3878f198a1b6c8018df505aa01a41a48ac305760c946998ac50766481c23394e516162c34282844d000d2c3679a8b0d125e02fc5f84ac581a611841fe8163069234cc24e84a108ce1414a729647158a2c2c97c8bf52eea2ff2585cb3f185a2fdc4b18c38958b2b4c56e90a30f892b0e12d8f6707da37d403482452c1e02dc0df80d7158610a492795d512592b0e2dc83a11616481c79e84670c360ff425094450a0a3cd45618ac52ede2d746598cc119722c663908958958b2b145918b1b12c62be2561d64715865dbc074895719621f545ad88af22152b0eb238ac3125e2bc431b955895872bdc58c8b1f1d322b0a79acb0d2ede2fdc4ab8bf8961b2b4c4978adc961712742508fd908ce141479f97090c82255cbb78c928c832c342638b0a8b2f01fc07780ed04220fb47e395d1113a0c1c66286db1bea1ba402e82d504924f8c3208fcd22820d2489c8f350b2d44e60f782bd1501165e03f80ef01da036c80186db05a6543c282813902fe0f2c7808a270b2e2a9c873808d22714506b07913f857a0c740e44fcd84924f8c077889d060e017403f864101da08441f695d11f8e1f9c3c790031bea0f2c16a8a4f144e06340cc81c9057a24b407680ef039204ac527817f0ae2036c0348fcd227202340128686a2735bcc50c91392b563ec289cc21b1e753f365f78c13303e303a44ec21107da551c374805d050a0c048ea889d25720a6c12d823300ba020401683ed1bea0f2c7e68f35aeda5ff410d8f349f9b4d347e6821b209a40849428f38a24752c4bfe489d842257fc07780ed06020fb46fa8345065a0a9c1a18ddb21de127444e96f9088d430e0108a9b013a111c877509d804242740e44dbd8ce223f2685c3a115ae2fbc60a981513520ecc6064aa7981e304c2638da294832b5c5f78c0f264a304a44ec1c91bb6127468b8a9a89833cb4853934d1012204441787d1015e3ddc1358f4c8423290410893570ee209249f183ed07960c3c142830d1bea36bc1538dbd19c604e468d866922463c24bfe982b1e5a52c2108ca4109820fb41e5805d01024ae47b38f1704b637d41878285061a0b546d78343068a0cb489c8aa70582084411f889d115714cc226489dadc21564853881111562274784924f305641a425184d6913b4d3411984a10a3e1274c1b84670392159424f8d0b22d6451c847889d1ff1429e79681f494830c3c1a284c1218603b4077807f04921ed4187830d1bea01746d782a7053627f489d84471bb629044d590a7081e5872853cddb214d44ee186830f053627f41a182a71b5e) (q (ReplayFast.packedGroup 6 0x7ac12190ee821327c4084412ba69a443a084c12b031602b40848f6704b6113407e81958086020406795d1031f016c122412b825605ce30095468257062c05682a71ece3c5c12d832d0686512c0f5812b00863c1a095cf671e2e020406789e700b605f412284eb09ad04261c89636818f01040ca818f13cd02b60c580c7060e50a419280ed01de01f403f8173018e0c3c18382d52bfe009436d86e9015a1e948f08347156e0fbc4998995149e29fcbb286690392141415e835e815b03b4077807d00fe05cc063830f060e0b54aff802504ae04241928249056201a41a49139150204ac05681bd1306182c547850508ae368c3118bfd0f8a30e20dec0c7060e0c3c01280ed01de01f403f817302120d2454082c1031606f407e9708837b031c18382d5061e57fc01280ed01de01f403f817304ae04241a48a810272066426e808d058244e40bf83250dd2036c0c583cb07e23c2424b8fd5132a22743349045089e18f4260878f2ca502b6063830705aa0c3caff802501da03bc03e807f02e6095c084834915020b0489c83250492036c0c58069015a03f4ae88fc708c61d3c4c1848b2aa606f43e7888d115a10f47cc8f931f3a0e747c148ada35a46748d8839d22ed223644681f103e6291c14787451ea24f5c83a488da35a086c82c47cfa14226a47388ec90c4621644488e508e9f0d240cc850501fa01a429584830b4a53948508e71037a24bc3118c388b4b53944d440ad818e0c1c03f82d5061e57fc01280ed01de01f40b9825702120d2454084dd011a0b0409c913902fe0c9437480db03160f2c1f88fd5132a19a42d28983208a107c227874f125a13043c7888d03e244f43e780ad1e9a0a3c7bf47cf8f961f3c43588ff257e3904827488da2da0a3c85d478f94321e1c937838710be219443588ff1c823d1495f8f888f0f3d6c7d944c1946a2864260474f925a18f651d8aa68b4b14140cc835fa9ca2a9c7969122864b03b4077807d00fe05cc063830f060e009436d8109064a47841f793e8821344fc0844325944e0d22084c5a5064a265c70940c78316031c18694290e9e031c0b980ed04ae062c084935726da1dcc23187870906031c0c5825701da01fc0b9830d0e9e04249b693570ee6118c3c38da9068a01f41af8257004a2a8464097088c17470c80990ed1f6e23d21afc0c70316095c07680ef00fe05cc142829b054e0c34124874f02124db49ab877308c61e1c6d4878f06860d1419682b107fa01f406d82d5004a2a840e48c8109ba02341af863d115a23644468a15014a46d4305917891b31bbc10d905e915b467c377821b20c122368e391890c1643c231ec5050a3e223465f8bd71a8a34f463d8b931a6a349c31e88d9094e258a446cb1f0c7222347e88623172a3b04661488d843622321afc50500d2340c1318a5f0a3e18dc1af885910f622b42f68a0f02d63e7c50acfb11f0a182c7ac48ad98ee4e44686478787e25fd44cd41098e9e0d0c1a28249018e0c34153829b02e601fc03e80ef01da095c0c58025227636a43c3849b0316095c07680ef00fe05cc14d82a7018e0c34124834506861d3c012807d227636a43c38109005602740e482c12e1236e4acc88ad142a17b47cc843d23652856a1d8b951a86284466148adab322b142f691ac8f0f591c1fe82d50a0a575c2a284ef03920b0426e84192e12566456181bc8e9f031c153817301de03b412b818b2c220a9c22083f105ae376c4d545a58e6a3f1a26bc7730f0237941f7849c818f031c37482a7053640248d5826721b505d608496f91535031eaff8343068a0c04153807f01de03b40c581750db25f4c4228109018e5ed492b8de507de43bcaaf8a14818f062c0ba884502565f4c36c84a306860d1412483012bfe1ba4153829b050a05cc12b83cb05aa1e1caeb8ac528b2435c84d80fd0f1e591c0348d1d000e135c4568813018e0d7c6588c93197a2d6c3a78c9e818f001c42a88510fda209c0ab8d0f1a3a1694063924b1695169608c81850b4a07d244ecfd511391e1e12b817304921e1c0c581752fa60d1419682a7150e5842562d1b12016099c86e4a878db211041e1870d093d05d61a18345060257fc153829b00fe01f407780ed031600940ba97b50c8e1e043b9877b1bca26541f7868d21862a1a0bad5ff004a0d0cb2383010492529c1a2817307fa01fc03e80ef01da095c16a878702ea2a840e48a9b155e04242118a231faa14144958ac32dda0d74497885518c22f44697883f2c492b0e5618c170c4637ea561c35d125e21644488d250c462f049e68cfa954305e471b47878f021dccb5c8de482eb00940b980ef01da062c0ba8aaf078617fc2fc85f30d3905d60e4809d15421a741e1417381da062c22f8175061e0c1c01286db00fe03bc0768257049238240b991e1003e24cc34e961d0f0d05ce03f807d01de03b47048a8103920d240b989c7b06600aa0bac343031603b414d8175061a0d14a14832d04920a9c142845f01b6271c84a91a91f2a463455649c7861a01fc03e80ef01da095c16a80251c1207240bc8b0d03ee432c3c787b526da14149b8888d938e297c4468ac3099a32aa561c4cd195e329c64d874f16ad22366518bb3196a22346364a5f958a323a4e3c35f16360d7c428882710b221ec0348b2314be271c5614b2386be215c4798851104e215440c80692ffe) (ReplayFast.packedGroup 6 0x89c77144e98a1251ec4ab88c3034a22bc98144e784463c6a26bc28f223d130617882f705ca2f6a22bceed051e0a5c7668a971d3510c641080cc87a704e41c1439d94a24cb21afd32d00366012198d1d52b2a2112192d20723aa12e425d85d72b290c761ed83cd1dc10c4ebf7820d27c6083c09f97968557399c140429fab6e36220b9c1731b590846410845c837b127427384a082fb0254849405180a20d5c183830d0d6a01441ab8307054e0a6c0be418f9c36360421d8e5882fb01441ab84f5061905ce1e58e5682970cc4146829720f104264d59068810b113422384ed153901460288daf010903f66688ccf18fa3efc66340ad991217b4643408580a20c3c1538051061e0c34056808901de03b412b97172b025c3c1968109068602146fa8043005637c474f872d0ee21e040be8a6b01fa147c99940fd861a225c6e586091a6203f41cf8581084646340a540fd82fa0e642938b0b2dee126a042c051061e04241868285015a022412b860901b65b840b98897031e22ac0de892d1f1a03f4108921d2dea3dec0428ff8842348748b141bd815a01441878109061a0d140b98897031e22ac1a197172b0206f4834924e837b0224b8b9581031e147c28288ab04ae18247c6849d20d2119c42491a714ea297c6648cd116c6075c4b4418f8112095c3048d312e1105ce056808900a20c3c1a28343061a0cb412480ef01da5c5cac093e31b9a5bf49c681c92f6a16242c5817d1dca37e4a098d1a82973e348d3410980a2337a07ed21d22d10146056808901de03b4b8b95812e1e03f4381810900a201041558e251d3e0c1a028c0ad2e2e022407680ef01fa0424aff87090e061c2c34782492b025c3c16a86b50d4a1abc35883072afa27f4043804300a20d244bf944f2196052c53a8f911fda5c249278dac80a355f40438043011209244fe95ff01da5c5cac0970f066634cc02889770a0a10a42238ab7207a0c5c7c885d9128e1c6cb848173031e5bcc10883d9032b0a3486f418fa43a5bca0b9c5791aa229e20a5d135078d042614f814b227e53f207ec0ad011203bc07697172b025c3c08480fd149e063434340fd82120c1c36d80ad011203bcb8b95812e1e05cc6fa80fd00864784015872d2afa0c7491690af093505ce0848307015a022412480ef01da5c5cac0849d031e11d418989fd066605ca0c7c0ad011257fc084830701de03b4b8b95812e1e0b54034818f20d2065492785a4832b0af44d390650391063e12b844713563c1c7e9864b0b16601a0c5ccc10a1232ca0bacc8b190a14246414173857a072418e817c82130a9c1a280ad2b025c5c04480ef04920c041a195ff294e0a1437480ed2e1e0b54034817302ea37d407e8043073e5744015859d0b02160cbda804900b21cb4211884502c60cb414181090316395c0ca83d3031d06568be8ffd04ce43020c5cd870af224ac1088431007624bc0fa8b6b18e2398c5268809022a5f9a0bac49d21d2435a0b9c0ad2b025c5c04480ef06020d0c076970f02e637d4021802b00b21cb4422832d02fa149c24d8175089105ce21480ad01125604b8b80ef06860a1437480db1d6a0a6c196817d0e5a021c0168fcf243a0a140b9895d1efe2ab48484173a0e62ab47a6413796d6339c4b18cf0821304dc0848fa518bd04deb248d94821327d409b40ad821202b40c58daf04ae009438587030e120fc402185b70102199c4be863f0d0255f2084c0ad021236ba095cdff26d90426056818b0e161c0c084807f00fa03bc07682a9060e00940b98e05213a3824095864b2f6904ae05687090e06042409582a9060e009403f80ed01de05cc03e8e05213a382455b818b0e160fc42db84e90bb61dec8a086af091e1254a87834882e70aa4384807d01de03b4b6e8c7505821d445408321039104ae1248109815a062c12d8daf0e161c0c1f880430b6e020408486a70d02405a084c08100b63d9c067802502e502b6084830f12f6062c084830f060e50a40568f67025651e4a439005200606b41f78d1b2eee363c4d396408257062c056825b02120c3c0ca80fd025506560c580ad04b6512c084830f060e50a47b38f1707e217fc2fc870d032a4ae43be81b4832b363c24e8f070fce41a4324924f2bf653947ab8a4082573d9c0ca4109831604240959429061904ae08480ad1ece3c5c012818b06021b64be997ad0dfe211412d8041008606bc0df8d170c5e512ca3c83450686278c77290ee821304ac192866507de042405681bd003e0d7c8fc81af054e0c34c098f671a350d7e056802502560c941a285fd07de04241868f67054e12843318d8f0f061b7c1a18d4713565752192c12b021202b40c5830d1e2e00941f880430102137402d9112837b092c095c109050a02b40c583cb05aa04ac2ee83ef2fea096ca258f17037a108c92783251ee6098c828937f14bd0c969278f96837b3c5c772412b815a096c084830d1ece3c5c012812b0086020426e80cf00b6604cada8172831f3e648c78435236505ce36782448257062c1f8410982e6063c3d68109015a0c041428f1703160f2c12d8233289606f41f785ff0bf21c147f782a7249e04aa0ded47903621eb4ae88fc70d7609120c7c18f0c021eac0128a88831f0d14056825b1ece062c0de80fd00862b8404080cf031d06f6056825b02123d9c0c583f1054e0c046c783430d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196a562d31500a12b0e18280508f0b1de43c08785186d042e085827e9553512c8ea878e85ff0bfc0284aa78f1e47548f7462b85ee0bf465146298c5618a2552d2911df610f47424a6b95fa145c55e45958d0216322bec2b50705140e2ca85030af9295e0d78fa281b3006c06c8e6694a31eac012896b106527ee3088a888efb10ec77b476d8a26005a2cad1030b2a3b7a344c6110ed918ae907838a8af306fc70444b5836224dc0cd44018af203f62688e5c80e7325c2698c9280cb03f40328073049610049f1825514d629d46d940fd80ca03f427344b3a206089c76f40fd80ca01cc12593e32bb61004189825514d634c49ad82572eee5c7c07e44018f56609494c87e71c450f1e12593e28507127425a84b283670a0ca6597dc80e708a4032c06514a218042fd85f500e61a240078aa5080201ce0d9807314a2180403287b1049609549f189550c5506ce52880650f6247e40d7838314a21804039806504aa310c6aa89550f6247e40d981b12562159c331824b0bea17ec374802513e206ec3be851f245616441e397cf0032006c8f6848108fa1a5c24e97fd036a0a1419682832a5252c44ae866f13f501ce52885f50bf6180403280730d12003c52b8aa58496496a52bc073080301942008a508d1327c41cf440184aa18042fa85fb0f6247e40d78383035a4ac42b3802513e25ddc0dd8491091e0e7c2c880132b9609fc200407394a217d403287b1004a092c33191f9035e01cc92d929f00361b6c3f397ed291625ac34482a3050101ce52880650f6247e40d783830496180412b89f114ae5c7c0394a8f98960c5c49d8aa8951316ac91381f495033bb414b8e9a94af354c88b4a5180ca1ec42b3851f0a665ddc8fc81b10cc6095412582572d920c4c9f184631cf2294424883f312aa493c07e4a5180ca1ec42b3851f23f2092cb6485330cc606c49f184631cf209544469723231a05445528b6902aa10d47504a47911a2274b2749cd85ee3cca44ec15102aa3a8a446ca47222d03f6bc680fc89e30a541438edc88e7427c1479106863b0c747368ede88af34cc2a244018f760d22039d78d08e50196125825500e6115c20085fb00ca0e7c007932d2d910196125825500e6115c20085f50cca13c488b862b0efa25541e393e300ca0e0c784922a89e3092c12a807308ae100433284f10c5625549f196c48efb1b64bf787130daf1ad4260462b98861df481844f1804a092c12a807308ae10042fd85f50cca06ec6a996c929b64a7c18986db1b5a2adc7b1447398a63aba200c4010b6a13c2200c401222e3c24b91445788e6198c332824b08ae17d431584952e862a02315c457004a2a3a22bc47300e6115c2da848b2fd6181c96185cb097234c44464457885201cc331866504aa092c12b865309e216cc6ac86d712aa36cc88b8d312c9a0c4c44e862b050a115c583869520811b5e1258a5088e7295c33286630b6a11cc2fa80250376092c544847314ae199436b8713091e112236bc4730bea295c2da89cc88e7295c2da80730c0e172c96197eb0cc61994239888d1b5634c4b268471038212e424494e488e7295c039839b04aa11ca09bc1370dae24ba239c5b50c0e172c96197eb2a1a22342398d312c9a008425c848920012a866989116952f5d2cbe74a57804a295c547c5fb0bea19940dd86630496111c544c61915031f9c10796c894af01cc12a824b2a1a295c48e8db32fde25542e683c70c0e006c2d989aa94af01cc12591170803100469844f1a5865b22239c6072586172c2e68a57111901ce125860104aa01cc48e97ef14d611cc2788a81150f46a47ca843d234913c653580730496180412a891d2fde11cc33286630bee00942fe8da506ae0cac5438ab70922123c278888c950f29ac039824b0c02095448e97ef08e6463453580730c022a0612a8dc488e718046dc847302aa3c4c787843d1d1111ce30082551b720cac12586650cc617dc01285fd123a36941ab8491091e11cc55b96c909e30b1c15744738c0209541958025068a10a412586650cc617dc2fe891d1b4a16441ab82550496095cb6482af24b60d0c162805f1aee07ac27881c880e7445c0398a6b0c0211cc6dc88e7a23a446446cc43d1ec901ce5358473091e17dc03983fd09220f2c12596c903ee496c9fe89f31dd25ce446c44738496100618996c880e729ac248866307d2117430085fd0796095c012848f0906239c6dc89f301f63b8c884910d222a3f9c88f8073080211ca473ccdd097118ae75c8e2911ce18aa53fd01f04323af2535c24b07e629469f196c8949b10d48864a479dc629060a78fe69433123c9ee4a15891e5d6a507c2f71bd527f637a8e348f8b5e643e244d789ae42921c6c495071927d68bb84a5233927363bc86d51aed26a66af85b32c41265e7158c8905e62fb24b1c9631d0525f6243844c92d3085c7584963844e3daa4a6c5570ca31e34328494792ba4292499c0d317be278a495c46301aa4cb246cd11d115b41fc9428f64913b4f9c714488d929a5b42424c5b525791f3e59e82d08f8b51441e095270baa0b423c7c64f13991df636d838e89cf389c11284e68967127425084b32d311d3e2a0812509411aee59e82cc8d4f585494f46a18b66180a34dd429066118f69f183f28c1701d40ea8fac8aeb1a842ba869a8bb7049c6ab45a596ce3dba27ad11b09d7) (ReplayFast.packedGroup 6 0x1441ab8ab89de3386c1428e03885248723e0c2530f810cde90e90ff213e40e487b90fd1cca0cda3e0c249003e01447018285135210a481a825701b60ab4150844d088e3ad424387c107962ab6ac08fdd084d1f069388ef127ce23f43e08217209d23f67af8aad20f51f0682386f311fa3ddc7b887c11e9923f60b588fd012619bc8464ef1a7ce45b4882915f0de63df2002c039000a4f1276fc325277212e2701d03501de03b47018a4f03321132701c35306ae52ac55cc4c11c0526a6076825708c6557c2e48647135201fc03e8edd157216ccb038edf1dc300940154edf804e250a55cc0ed08c601fc077807d0f1240d412b8ab92fe2377a76ec25300a13b6e178946293bb277461d49a9958a03b4231825713521822768c1d903ae324a75ed0891f92567483d4eb1afa62a6a757c2e105da2f72750c4cb26451f0625287c0801b17fc006494b8a3e11d44a5856d0ef2571a74fc557057e2402697cd631a350ef61de84be9a5334a46974e9b8586083a74cc397008d3a462f78d449d031dc4c174e7d808a33ea291c25720a2297c13186370a4518563b4861499f716d41cf45d1890612f222cc5d108b12f0e6438b6d19d2605c67a413788ce04da11dccfb04762f0a73dc2572dd9392674080a51db51d764ed8a9d0eb935fe6058c070c462ffa1e6cd7f0799296e7248a5a9cf344740b58f649ce308941118ef888130254204458f8b1e161c3024a0b941643d4146901a9cab5914b104c5b8482316a71bc3d11ff9389e78a895d1da537c64e294bb12a930966128df11ca9309660c8c251825342e78a828f1da50f36bc88d0b1c4e0a3c1e69184937f149c209844a8aab523435787a5137e1e0450085549bef085c8254a1b94365232277c4ef1c6d33266c88b631bee3322621c28f188539be2a281049bb300646ec4e6d94365cf2731c3a9048a1e3cb254bdb8b522f6a72ece5d1ef63ebc21b8fa89cbb39748b484392389397621e843b22c5395e3858fa69cab2d1428a8c389ca32fe44978c349c5f1a743044e279da20a3c7824e15a18e0a3c8c34e138bd65d7a056cfff0159379607b87e294c7156453185151bc9195632a95b098ef075c0ea8af6964b2c9458e40c7818e4b9a31ec01f0c7925ee63b825512f60c3a704c665156d38163ca85629b432bd457b850915f9352e6a594608eb3368474444f79c4613dc3ac4c7784aa0f2c02883f304aa0f1c028828518ed1f8643687e098ef31dc9f3923a9a2b3f0c21d8f2694b73bec77884351d0911e601084791c991b76a1486dc9477296c2898a3a89f3345427c4129831a04a26fcc53f094130ae61584c71871115e22b834896cf37e40f149eb93d62d9a60dcc1b1251359e5ef884497230cf41a1830e92271e444894a3b94b6141c65b49eb947627ac2838c329713359c5fb4a4b9496001c5bc8b910a1a2e22070c1db290603826ffc20f2dde4a3c7a74df995ba131456c4df18a26146459f4d718a8a35c472a43a387460fca6f5c2f72a4513d627a8223044a3c42492cf63044a3fc20ddc9250e2e17e40dd4111848a04443c5409b81363e426f2cb5b0a0e2d626e6c57907052f3678782272359292e5258bcc9b9718041fd4dad8ede36b26e2c79f2625354e3708d5298e3156463849ef8f5a27ba3b2c1ef0ec92a7e0f68a9e9b8306fc70a4c3f839e30fa401c377100536ee1a28e6e956b134455a4913899a244a6dccf2f28a136b63bd8e2e9b5736e46984da98c6618d44034da39a1e345e1db8d1697bf06dc0df8bde845f024ca6291d1045d365674482271f3105f6049817c8fe700443f9411f8246047c0154d89a69a43ea6bbc579059d35a601c96d88f0b1dc43c24d6783ba2b4a6adcd5b07ed01761f883fb00ba4ae26abc57905951bbe89691210dde44a25e6d6431799354e1dc84b880133a240048f0a9aa349a406982449a5f58ac5a94d299a5e34a45b04d498f420d841008855034e40526a3c23f05a535060b7809e9a7b39f414b8e9298ab31541a4445d88c24f8c22e4d3b904247b2697c50f0a3232da53dc4bb090629ea25dc4b909761dc4ad24d298a1a2d62693cf0b044e467a692d0231fb134860c9818d0e59020e00980829a3f078c2668c0e9a3b06e42318dc09a2f25b42314d1586aa09ea687c02b12da3482190c34906aa0c823d4c7a926650da61b487b49a1b5e4485a83d121890f3e1e78ed0864307241908556820b125c08284809a173bf41478ece979b34542878d3a979335a45e48bcc820b04142504d098ece40fa681c533094133f60d8947899bf1bbc34c4cdd9c8e3a4222ec45f08ba0354b6f4ccf8f265d62663c3db07aa42b24e2d651138a0f641ef8ef2938b45441ed8f1086470af415f8323138a072264dcf25043241b2640c2272a6d31de9f38ef2964b145c5924c719ace1e543cf8d4492db03444b64c61860a096a62fcf1518a7086482f4c4ba36a45541ee8f14988754a42d781f5296e130a61bcecf043240aa616d04304323bca5efc09f065d2f6e049803297ab086475f4bd186ea0dec8a5432383920c8c15544dd89ba0b4a5e5cf8724b5229e45395be95cf01d45734bc1837e3e42101cb3d04052c2e585966e972b17b432d480b90162dca5c1c5ed24992d9e4f58c38969705c427e4b239dfa08648274b1f83ba4eca086c10d2df12c6e05580e4961b18dc9544b0ba672)) (q (ReplayFast.packedGroup 6 0x3b4426802b0bfe17e41ab9035059a05bc5278199092e234c58a841d2bf505be07781b328f204eca1481431abe5d0c66280ed109a01f403f8025206a128424e89a71e0257546698b148277050c0e0802501de06cca3c81bd206a03b411d8285066e3b7409d817300fe01f413086251bb62a6cb14802b02de05e44fc855512ed0986a3c81730bf239941428de9128618341d88db71c3637f46ee83750b620e1c2e3826125e90ec61428de9151a15c409488a882773b7411d8285004a03bc0d98d5d108a04ec36e81b707621a9421395810d0e2a32213c1b30e0e1b646ae802509dd0ec611d82850dba06f476e84d6866f06f449d9116847707040d981bd206a08ec56191171cca362211dc1c101de06cca3c81430bba01a46098bdd04a62fbc16f8249173907060de9035038106ce0de90350366070676e971e836706f41298051222e095c16b80ed2fe207047c89607084e094c304807f2fea050c0d987b529e63fd4534893d0e7a5d14c1941b384ae070430185cb05ae03b4bf88f91084e03bc124801f04a60144304807d00fe0f2c0de8143206a17749ab85690eee06cc24292df09720a1411d802b1cce0cda11dc25301b602341d88522836703b4077814304ae182416b97f52fe201fc03e825300a2109c0e0860313ae4d5c3b787770b963e442b4899b079606f481a85dd01b6376c015808d03650706213825300a203bc12482570c1201f403f83cb2fe206f40a1903501da1774034859d0b66445c11d81c126ae1ddc6ef814304ae5fd41298051037a445c03485dd206a18241e5807f01de09242ce85b3047603b421381c10ad24d5c3b997b513361ddc3b789d705ae036c0468021036760cc0d98d1b0a46293c14283b1a69a05ac7af41b3a85212ec25f81b3090e06dc79741c1a22e16cc2ce82570c120f2cbf897f50bba036c76887b529e65c6ca7780731aba1bfca2c966f0f42023442a8857103223cc11584b708c618c432c83b10c22127c7af90f7220e23f401b93d7015e0ddc0e043b1a0fa3d1c83d83b1245112deb83841f0aae60cc946423b84ae1dc43c093572f6a3b44b8d94ef00e659bc3d0885510a2215c40c882711e608ac25b823b130a49345df44b781b643ec24fc03f070e217c434886b0fa648a41328f60884f094c02880ef04ae182403f83cb2fe25fd40de8143206a03b42ee873f264e127c2d9911729e6357421392b70a860d145278d970dba3cb475e84b71565109e99380731da2095cb8d966f10ae23cc3d094f30e7e109c25c84630c62480c1a28659090e365c36e8f2d1d7a12deb3b8ffa893f4c9c12b97f12fea0b5c3018f910b96445c213d4f30a5212fc20f8bde837b050c0de84f3037a050c21386db093d109e124801f05aa12dc6af974301de51e40a181bd004a40d438987a50f5e48ac84082cd04e60d0c1508647132a5b2c17b84268c8f38c430d45c98d6a5c8a25bc143037a12dc279c2532e4513be03f8995156e359a25bc143037a094c35a9080893f094c91541bd85aa050c81a80ef01da24b492781bd0b66127c00f84b70e02560c277846321f2172432384f30b2758241668681062d13ce07780ed0f1216cc12b96210c8e1c1c16a8a9b004e06ea277c7070e02095c1d584ef09e60d4c36b44f3956e2532277c3570fce2adc32844b78b660b5412b860905ae5fd4bf884f30c06581c7c8926d084612142e58d530756072455785570d761d546e4449f8b66493c49682d504ae08cc1ac824d2896023c24284ef1dbe072424f97f5123a581c95e87750d75127e1d58233011e0d642d987010e0e1a5c7f482410d9e2abc34082cc837b092481a924f05aa03bc0768257003e127c16b84b7037a094c48e41bdafde434c0de8b6e896f127c81a892d090e007c25b44f386a60d5c48e44b784ae18241e58f092ffa1bcc14a84f305aa085c545843b2085127e25b903524e20b5400f8d85214e2044433849e896f050c81a924f125a0b546af97b509de189407780ed0ae212dc3d280ed01de0b540a19035249e24b46af97b509de18942b884b70ee21cb402080870bfe17e4a3c9743003e121cbe98eb1153607bc3b28593083a14ac18b9675149d164e2438dee89e746847cd8d6922a512de6af97430c4a273c3f38a9a893f085c545905d124e410a213c257192a2eac5018c92880b41fc7b280931cf107062e38691273d050e81a844713523c9424f807d096e2ae43e0903501de03b412b81c1080a5fd42798427039200842c9814292770d94028459384ae5fd416b9379135616cc53092df05464af435d4405838226a479284b7093e3be455c87c1206a03bc07685ff0bf210140108415013a250c54d8df91a4a363c5f28a0900a23ab2202c0ef13523c9424f807d096e01fc55c903501da542454e802b0d2e376a0e0c9a91e4a127c03e84b700fe10140e044b78b26008c213449f84ae2ab2202c5ff0bf235ca0e0d42913523c947838ab90f8203bc07682572fea13cc0e4893b090a12dc81a825705ae5fd421380211bf218244e4808d01de03b427981c9085249c4124970704a601443da891d2b96127c0e083111e663fec0a58ab31e5a486430884049e67036c73c493b84ae5fd4bf887c1206a12e449d85b309393cbe15796409e4b149c783d03508993c169a691009df340d4aef4ef19abe581a758c58d1d612ae681a8ef106a6) (q (ReplayFast.packedGroup 6 0x26a2370c07d14a903ae02f80ea877b1b841de49b983b231da3bfc77f1b5926de04f808886bf0d7c94f49afac1235da314c5a90c5126ae00c8a929353003c68b499f8b42337a4c1c5cd152d137e390850909bd246e1fe9360884b109ca2b409b884a026c20f48e78f8a50a2426c1d72dfe28ca41ac0e9254227023d4c6b10bfe1c523bcc5050892292a073c1dd2662039a377c6ef0f421e5c68c46ef992a1e4c64c46ed852e45aa35dc32d1241178e7048fd48b4b0a1c87145899b36567472f4551837206c40cd406187521e3c0308e6281a7034c16642cb827a0b2a276d2bd2fea1aea202c7ab0e250e061c08bfd068e2cca1c0c34506860ce45b042dd8072178a138d1cf150904a61128dec8203040409441ff9dda0a3c766416b80fa5a82095c2a10dd9042e5ea902080fb3b7403e40ef85ba042a076c03704c901fe33881ff100a20d4430407d80fa09c404f972080fb09c407780ed00fa01fc06d94a90492529c0b582850256100c1e18404825709249f1809f07e205ac09582af0492529c9f19429070209c404f839109164474884911b222e447c2a89114825705ac1a2824927c6094c1c0809f04ae13b409587b489db09249c6816b068a529c2eb807f03da35dc03e832d050a09c437a8bcb09da239c06d840482d703bc124938d0bae162c2c493e3294e0e0403e96dd295207b4076807f0ef235dc68e816b219e1d443ab89fc82d703bc12494a7271a162403f807d01da52a42c5877927c65b740f685d71aee34743d4816b04a603bc076935713ae1dbc3398f2e82d71ea40778249294e4e342eb807f00fa03b4a54858b0ef207b46bb96dd27c6118c1298381013e095c3da86f502d60eac22083f082d703bc12494a7271a175c03f807d01da52a42c587791cfe0234908838104e2027c26b80db03c609bc2d286ef224a10f40b547a981de0924a53938d0bae01fc03e80ed2952162c3bc92112dba0e0413887530f52445c26b826e8ef307b47338403138e0aaa201c1ed1cce0b14201802a878744745268f64876b352cb974381849201fc03e93f903da09c4077809f27c61c5421983c325320fc424a8489091e260c1d68a4b223109c612983b5123a0cac13881f707020bdc17e87790c5609245d993e31c1620aca148cad026621340e69618905b0d0c195477981da01f413896dd2f62118a1c0c381065a0caa138c3b506560cb4138838185ee0bf4636427185fa1de41da8fd70492095c1da8fdf05ee2ecc31c82d5123a1c8c3c9832b00fe09c403e802501de03b448d899f11da26a4b918381059a1afc3c08d0f0c5620b410f865e87030cac12e884d0702559473a49a9ad2a1464426499f84ae3f7c31c82d5123a5144656854d0f260cac138802b108e2224a5286bf059a0974a40923d16be32d46a0841907fa4f34315491b85aa2474a288cad0a9a095c7ef87930656246c42394a50d7e0b3412e9481109b0d0c5af4779876a0d1419543b5804a0b5404f8e6b05aa027c38a929901de01fc03e83b50ef212241d68495130601fc03e93f92c8e0b5404f982501da1de46fa84632532130466282492fde0f0c52591a51d2a4cfc73d8c17204e0e4431b894921010ed616a809f098201fc03e80ef01da213401582492fde1c54a5f93f90d4a123c1f883a127c616341c182ab0af20ccc1fe96472e4e267c1da89af1285267e2828e95267e39ec813863708a250cc9434779925a113484044ef8f021de43b8800f002613ba4cdc7790ee21bd474d45998f5e0c0c2cc498589aa3c6a171c7a106960b8c36393cb040925365bc814316c524f603d81d70f4217bc5364903817a1e6c26780791bad1bb608181ef0dda064c6cc48fd804200443c548d38af2434416848a98b9a0fa4302481d813e0fb4ba447c1903a558a3c4c72327151dde9aa82048ecb2f9c9c88bf48eab16a400240e781ce600c63b46ff8dfe11e46da46f7847e2a7a36bc28526991a1e3ce86f68ca3095c04480648c8f398c8f746258b6a29f22b8cf2d243115a6a6293d50c59068631b81a08aab18dc31c8bc6864742cc183410b8646042a0e0c5830afe240a0a1c1430381148e26889b689e707dc6db81ed204913be3f38d8c896f124c9ee43ff87fe2fea24fc3fd271d109e46481a7268d10761d08a6e876304cc26594428747075c26686c505f6544219bc13309965b92130c7930c465dea11dc3032fdd07061d992571372118a0dec1d500ee13543ce82fb2efe5dba0d9c0bf248e267c3ea41a1817e075417d96b51dd621643ee88912af2039a0b7c79f26563d0a0a1c3b302771dcc3c095a6819b0e8c1fd409f813e0fb4562813b013e0fb4aa58f53077e021c02082570c125cd42d98fdd2b0240d46af81a1019904ee09d809f07da552c7a983bf010e010401682570c121ba4b9a85b30b3a013cb8b903501de03b406d8429139e1ebcae584c10216050c90c88690fa648740a582651e560a5c7b74143a20e257484f413b813e092469b409f81de050c0de81b328f2070409d942902de027c0bbc173222d027e09d81b3013e05be1818050813f01f403f81b30276070401280ef037a03b406d884d0056023473c807d004a01fc09d80ef01da06cc426802b0bf21b6c1ab828502de1c1c4a18ab71b9a027c6bb801f048205dca0e416f82de092400f416f81de06cc09d94290db60a1403e802500fe) (ReplayFast.packedGroup 6 0xa0400d81070dea1f3cbfa822881b3036403e8d6881b31d6c3a88de305460364371851d057e1b3c151875b0eae346404593331a620cac88b4d698116346619a82a51b751b8e3ab868105461d4437183350f020a0400d81070dea0b441b28ce28dc707bc35446cf8546481c19a922c84fb0a8c06cc335298d022e34082a3066a09f4045851d058e1d5c3a88d191ad2100a045c75b0b6e1a0415183350502004c37181ef1042022c01095091ada1b3c3ab80d904fa48b4903801b2cca35a408383470ace0fe4819836786ce07aa6b6c449073d35a63718a238ea21d5c3c692548dc71a041518335050209f491685b72b421d6c3ab875103de1a1428e8d190dc6004c1cf82c70042288c6b3c3ef2d91288e0f7926b14464342371c27d0dc607bc34287e70722181c6f049c78db6268a4d6c5b30f1a181237ac6f524b5175e16385d70426239600d889e91af477cbb448d58466023c36748bfa63603ce26384d3195900ce079803285c703cc171465581e6195245dc0f32559226e07991ea913303cc4d6480181e652923ffc0f328291f2607987c88f8f03cc40041ab81e606aa3c2c0f30f8d153607987fe8a9703cc46b454981e6235228ec7570ea2155a28dcc5b061911be5338784887b16cc33d8316845f1844117443992961dc447240f39cb610e46ce851b01e6123472240f3887a360c493885f112a146c2a5854d08de54640798de7138e0c443dc8dd08873146c44c8e45090a360c21e83850a96152421c8e4f030a147445f886514b122666c1843d2f4e226c43289271cb510f670e8d830a36123c28d84951b3a393c72d8185087a152c2a4851d0a36226445d48e58ede2a5a292c52502e207960f2819a91332254bd384891c8922162cf88848a37360c7308e5b1132393c28d88bf11ca53fc6e848999cc2396c6b38e1d0072169c21d921910d2204c44c8e4511ea121c6ce4d679132120c72248999ace387444c8e4f1c9612444d58d9c913310f444c4d67807210ec982451b887a146a21ccd831c9e10e470e41358b5e04d26b2c7ad139d358e01c85a92a59358669090429abb0b54b91922b0db60e9a6acc33d04b5350617b8c8a8aef15dc120869c9a77076cba84d3780ee075446388c90fda1f6c0af81a714dd34be34797aa91431e944c58556880b013c36a84048ec318044d98e208963075c099833709961fa43f688a110aa1d8425849d98f262762696c6070ea21e324efc9df20220a3487149df851e277a18cc1670631100e2019720825304a46f64d219e7610ec82e4129825237da201c217044a416a0c7c18f0805178e0c785e29a3b063c69046f7831e1bda68cc18f1d3d03be0c780ee9a2f063c6974c5b831e316a063c18f018d13de0c784f699bf063c71a4cd3831e395a63bc18f1c5d31d60c78dfe98af063c6b74a8f831e2a3a155c18f055531060c7906297bf063c6ed4bd5831e399a0c8c18f03212f2e0c790cc956f063c55b4bc7831e426a5dfc18f18e926960c789a496df063c71d4a9b831e2a6a3a9c18f0ea52c560c78d628003063c0004ab9831e3592558c18f18ad2a7e0c78a9e878b063c1e24aaf831e2ac2548c18f1521279e0c789e69347063c4d14901831e240244fc18f113d20ce0c788328d07063c341467b831e19ea3e6c18f0f991e360c7878c8f07063c3c1472d831e1cb2388c18f0e211a760c7869c8c27063c3094697831e1a5a339c18f0ce5155e0c785568393063c0e44aad92b64b9c03e9716952f511423a96fa9527145c0e9943f24c24eea542c28705263f8206cc18f219a008406c4a6f83aa4e1252ed3e32dbe5ed2068c0d1023d295674982191e8929461b7830e949f063c3318a5092df07640e68b788c2b25bc2f5861493073abcbce492badb652d2483c6d9288909de00982771cfd22a641189068f7b102c232468b9a5a34ea344cbef182a30348248ad68b7f190ca25892a8b1316d4454437984824cb21abc0451b310d4e32189833081056e287815a831f063ca2a8353031e394a1a9c35300a216fc6b0418f831e36dc10c8d6086ab0de404a87bc831f40d40c7858906ae35b470d835306aa369ca8180511be638341438d8b24390d5670d8357031e362cace8e7706aa1a2c6f94357843636da1aac35506ae541a2dfc2211b6d162610c8db686b310e499f41c584ae01943008088831f063c2c481c51ab20d641a9809f04b507161ab81c48b1339642c486111b9d162670d85bf0ca600fc2c48629079626da2dfc43b1b0116260c7835700ca07161538a42831f386c6db8357007e16242df81c5031e53ec3298a4f0d12085c6e34a4f9b6e085c7074589831e162470d41c5813e07121ced4db07391a9e2e786a6949b29747dc4a33854256823bcc05b1c4a01f495c456d8ada1de2504c7851c99280e03a8aba93fb01ecbc649f987b646aa421c5a905b914de03e808087eb01d455f42e79c6e3a8a11ed3e3265a0fd210ed57b118e2434269879b10861b1c10e919a81eb209c41d82e681bb18e411e404b8f3214da019c0930b520dd43088183030200bc90a8629121e00cc3c9885f01ba4794ab186390cbe23dc0d580f500965f9a4e3c2a329f926ae2d589aa842b0ac410a49ab91ea04d640788ff10220a5c33781351ba5008e01189aa86f70dec62049a983ae0d8a323c0d70c8d11e600984788dbf1b7cb3a401d803a)))) (q (q (ReplayFast.packedGroup 6 0x1c5ba86c50dd23e2c37e891510b6148c764805d85fa061a003c18701022d4c0038b6300ba095c0de8ac080bb061c0038b6316f602045a982fb00ba2d2437281410dd224f40fb8ce2810324840c382f3000e2d8c0c3927d16f2077430a876b16f5017600381870d8e2d8c26a82e900ba2dec2f5837f0dfa2b0448a885b1d922d4c1268b63030e0ba402e8b7b09aa1b1c2f586fd01ea242202ec18700ba1e74058405d830e095c56085f123f5001e0c3805d16f2001cab88b52800f09545bd805d16f2001c56081870dd23e2c06c405da4fa061c4b98b5303ae1e7417d836110aa216441f887b04761ec42b79403035a06bc282805d285204ec25d8b4908ce570412e894b14f62ddc1f895f10bfa2a3c3dd8b4e80bb0b8c1f581432a960eec0038ac116e602fc5a9818705f61e7417080e10476075c1b08855107e21441a583cb12ea0144040805d005a0e545a491d5026251a4ae081fd025229343c280f70712024499b439584965fba171cb53030e0bec3ce82e1047615bc0d781d706c2215440c86e905c61774bf5822b03ee019418686e519c50b8e11d856f035e500c1fd8de10ba10b860038075158108ee5a9800703ae061c3ce82fb06c2215c479885911222b040a18b73017e128c4ba8b7b0d7618dcbbd938926fe49fc69d860f0bbe17941d094c1012a50a4437886d16922204468957305c5001e0c3825716f61e64374823b000e2de4abd88c7119e243442d87510095001e12b8b7b030e1ba49ab93270f662dfc0038b528477095c5bd818711ee23e4465885b2af62de49ab87b32d6a2d4a0c3c23b030e2dec3cf84b105c223e442d89a90a450b862728b7d047615640c382e108d6131c5ba84d116c612c41ca89730db20b545bd879f0cbe1774b9e86c1125e148e1298b5289cb12c411d846b09a22d8c2638b75030e2dec318863710150e562ff86b1072a16e2258c23b030e2dec5608b7d08d6131c5ba86d909a22d8c2ac896f05c20b543cf897300ea12c45b986bb0c6e491c05f8b530fba255c3d788f7001a197c36085dd2e7912c603a823b030e2dec5be846b098e2dd436c84d116c615644b789732e0a582c5a4846708ea2a8c5bb8b2b09d2193c4508b7e88d70b8416a823b09ca4f245a9424d849a2caa006c57f0b020032170c18716f608ec2358b4909622d4c1708ec910b2232c29197690cb22b02291c4b116a6061c5bd823b08d62d241708ec910b2232c2918b630ab225bc3cf8b7d12e6131c5ba86d90f5252342b086c18a0a292c54b84751aa6250232cc4b116a608ec2358b4905c2061c5bd8ec910b2232c2918b6300fa139c124929f1c5a2caa258c46b1692061c5bd82531582091c510446b88d612c4272c921047615644b7818716f61e7cbb493b30ead12c65a9846b248208ea235c23b0ab225bc0c38b7b16fa131c2688b7516c650a490394132e0a60b41d0846716ee2dcc5bf8a4b0e4218dca3d968121ca230a0c3c255030e2d8c2728b5304ae2b0411d824b165601e4235418789622dcc0c38b7c89cb12c45b98b7d09ca061c5b144e589a208ea258c257158202fc11d8b530f46080211dcb7d16f2139412b8ac10d822d8c03b876116fe12c45b980bf047624e45a9423b89622dcc12b8ac10d822d8c03b81d5248e1f6443b86590bba3a845ba87d5104e093c595823b1221196612b8ac10d822d8c2588b7300ee075492387d5104e02fc3b08b7f0cb22d4c127982316562446bc38b488cb31e5cbb782d50cb112c63608b630f5a15bc321927d035e06c45a997b708c60e8493589730bf60bdc2588b750db22adc54747618a6a500a360c56f03d22d4ca01860104ae2b040ea87ad12e60bdc0c38b7304962cac3b08b7f0f2e0d8442888272f0e2d2485f90b300a2123c6e544e596fa2de45bd927d16a61e8417b89a910b21f7443d95ff158201d435d975b0a0a14d428f8b7f16ee1c8403a820110ba069459587bf09c91aee5608b7b0f4219145b9465985c242fc5a440b184aa2d4a003c1d716fa0becb37800716c61354709400783ae2df417d966f10b221ec42a890d10a20d2c3c9865312ea3e2c00397790c4218745ba814316e618dc3058ac100fa4db4282851f16ee1c842a486c10d861b1c4028b490fa6481c001848708ce57c45b486bb169d001e5be82fd0ca63e2c3c9873f000e2d4c0eb8ec92dd221543b48637121a1bf45b9977909a613544a68b74800f2df417e86531f162444bbc8b750cb223dc4658a3716f225bc269855f0162001ca098b48946f28dc59b8ac08ea31da43a8465996fa0bf43298f8b0cb21da493e86fd09a62de2488c6531f16244447986590c721d5a3a8c6531f162df417e89a90dfa2d4c2698750966f036c5be86531f1628e4305807516ea2dcc0a18b630c1202244c24a2195462caa490c2531581240e03a95c285e70ce41798b368ed70774127890316551d5e1238b2a87f317741fc4751a4fa2de21c7c7730f020e3a0bed63b138102be06d817d015d041624b868302091bd6107835f1b490f7e1ef83db07b23c8a1efd16907be3bea371c36505362882367d791198e3432140c0312d7909f678a87451e2507be28c8f18820f487488040d983ba1e6c03a84d305fa5aeca2b93d90ed6069c0d1944681170a8c357808b124235a2045cd1901b21abc35b868105461d5c3a881ef0116095c13e83350492) (q (ReplayFast.packedGroup 6 0x3522274c1dd09d11c3e1ca84728deb0bb442646eb879637c20ddc7a9037513e627c82c7063d1b3e7f38225042e3f02144d01121c60a244ef46c7a3da1dec60f46c1872a278235dcff72dcd1ab698b94748d4305a449446858a26598233fc7952291127e24f93608c8b01ecbcd46418f2a56a230ac72d010d175e282975a8b73147cbad43eb8d1e1e4c1f544a381760d521f5c5dd07d6195220ac2d50b7101be03780bb2edd0fae35f870e875b275c00343978db25eb43d5898b13661ab43428556871f1c6c3a5417783ee1e3a0a6c0750c89005600a83eb02ee1ad420a8397071e0d142fc860107d2053424d97d3024a0eb488b9119223a442488a84a3223d0eb608997d3004a5d0c1a283390dde48ac36d82a1000e0b34b0a8209075a292c33f8614829b0fac245814c882b0fac248814c871f00540bb83eb0c025d6caff87ad24fa51e424881b1091e0e3ca45832d04b60abc2eb824487d739ac0bbc3eb2992291c0bb83eb2992091c3d784952e86166471196c887d705dc136c7af2532608c1238e23080505de0bb848904da420488b426da10209b4c1297af253205dc24a80151fce4454523814f00fa0fac247802521b24424bad8de30c8212946fd86ef2ede191405b841519f109b60bb8495029905de00a81770226122c38a83e909225d0cbe990812eca445c1369109222a446488e84a3894a128a33fd1a5267e27d468041778e2a0536a648a46802b0054a648e7d148d005638a85b7092a122435a88db073e123c00880150cfe05343d787170db205cc273414d8e2a1abc94c81770ee2420488b8fe702e64c6454b8a45149605347734177b04a4a6438b87e70db2260c0bb467f8e2a16dc1cf8013091e1abc35a9299290e42fc50c97552cbe06b4b2046598b5e16ac8db464b8c46276230bc48518a9185664985c5192117960e881db15751756375889a8ba334ac2c645b9ae463b5491543cd879a1b3c14791848a6f17dc71944d7872a135a279c03f006e3dd222fcac31cd50cbe0ed832e8837525404e81c888331a94410869686fb107c6ec8420865f1e5cbe687f680570cbc015896d077e0df4232441588be192c2314379881a084218ec8d92239093e107824f0611021e29b8086823b196c9508b1a820b0e0c260402d8c5e04142e7806304260474374802d058a3f9c01d8947223d047601681050b9e018c109813902824cb4125884905ae346c31780630b72173c1098141058a00b408282af04de445a082c105091e16cc2dc80630c5e06bc2e781ed023a0de4996821312861ad4c1697550d2e092c39b8625072227ac88c42c98cfe121424083170c2e2a52082c5b30b72018c317932d0466092c53e83cb2e3e03fa016c5cf00c6084c164932d048216e431781af03da092c01685b30d421c1c34b84f314fa25040d983cb0af201147b18493055a112c782975513d500b603185cf265a092c3178213058a0b2401682d70e263a04245862f0b9e018c10982c9265a092c01682d72916160c0f682410c260b1408284291cd206646b8410580c64cb4125802d009e0f2c31782330b7203fe9a6907b220a4a147af402d80c6173c99681ed0c5e084c162824702820ac412087790b7206dc2ea9271005a15e4a948f6301fe17442438d4f1b82049c99e810481ff173c031821302821de4317831d222d00b62ea85cf00c64cb4124824b048e084c16282c902820ac43bc80ff0b7218bc0d781ed0bba105488b841b090e353c734802d083217fca458172805b26fc01644199ee6347c8288a5f26fe176c20c8262883718bc03187790b9e084c0a09117063a54a493882c5056216e4b8f85d0863b0f2ca5d831c805b445c015802d0836176cab2826e883710a488b92710bfe52ec18e897d0ba1105603185cf265a092c2ea927104260b141648141056209043bc80ff0b7218bc0f68a7d09da0c5c1e586132916106c2148415082210340158a73005a174220dc3cb019a106c20b802b090200b46f78e690ba117562e78063265a092c10982c50b7218bc42486e9223e3d946de90a48ba307d49a68809213e25e487e45b98b9e018c10982c505920504996862f037e07b412085b90b66092c08e86050e0e06cc8f685d10baa125406645d59d3226ba2e8c5cf00c6084c162862f0ef22a32082d64106921dbc69981048b73173c0318213058a18bc26b45a5831a064c0e4457f861a445a21cc51f0871148e5698bf9173248345fb44e5a51e1e3225ac7a5140112c63ce87971a8905360a6814f2241128e3a28d06863f155c18f883288d731c42b143d3854255ba1e4d02f061d0e5614a85a4871306e425a437f83ba20d2179c0bd01d24c5c9e642e99e623fcc21d900e85c7111c927800685c35c7c7b2907f223a43ec0498754849b219c52c423b84825bf20fec1f9123e1da415c41bd8ce200fcc2741b38e022adc21e41879b0a2a02069d211079217540694129842e415a070c5b512a902c61a1832b0cc6199401282d50bea17ec058896b01c2092c09486f50277198c012896b0cca24041e98a4e82530b5412a824b2c2a1302070c0b105aa1ad4332871281631b6c12a83430981020628f940280bb04cc0ea80770365001e0c3800716ea017404082571582133403a81d5253a1fb442a8097016102060038b75030e13340c38b7b000e2dd40408a39158102065bd805d030e) (ReplayFast.packedGroup 6 0x3fc9f38429213e441c0638c42842704342c18335068a36fc26b410d820a16d42ce85cf0e7e3f9c220827b04263cb4120810d05120b1c3a98e69052e44cc7b79089225a06142b4410d888209042e7827b042608cc08282cf07960cfc1a285b5021a0b1c277410d83da160c2c089950796043490892b7222e14d4137427b888208241a28335003609ec1448233059e0f2c08285b50482136c277c7531cd203fa26dc44103da160c2c082cf132a0d141048335003609ec1448019079604142e792b70dce08cc2da8581064a03fc21495611ec5110616785b50c790b3e082802d068a16d42e782cf01d6092c996971f11a240da167c6090f4a109c28282cf020a0cfc2da80672e3e14fc6c842cf8c1214d495b948a820b0d142c1858103da0414033833f068a40c2086c5830b0207b4167802d206204164ca832a80cf0f2c0708625079626dc1e580e10c121e941a38955075247549f197db00ce53d44b086d9177e1cc419f87532eb609240a0860903d60724086931881c30f2c08285cf04964f8c9c6844101c24b0a220c10504964a7c01289c6820b00941e5866309b6199c35986d50bf617d449884b510e2166c4d1834504aa019430d844119f613bc082807b1dc51b5633383cb0ca240d4b6446b38f4e16cc696802512621a5a333c663004a2dbc1b28345061d18fe153830e8aaf00b416744db8b1616442c18a912a1911f603a8eda88b7414c9234427a56e1c4a211c51528910f760ee8a05084e2ad21e8c0c303550f3e05587a887071d7c3b3865e86e30aa428e834881ab20d4b4d84db103d034606a80d10aa10dbe53c85ad14c90c9e1728be0801720bc43086710016201a185cf15052e342cab78ea285c31ec430086b30cce0c0431f427d84fa3c3a13fcdb9240d09ce3d78552825304a41e78ed882530f441ee90c8818f027c78b8129136e0fb4063927d013e096ca25827300b608ec043827f08461084bfa87370f5a2efa13fd4c9249e0b82139c0c7299209fc9278273075909fe4db83ed018e49f404f825b2896263c211824519fa5fd2139c129136e031c93e809f04b60f2ca64924f061605fc119827f1fce046c139430ba4fa5c8c93e8a5728f109fe927927d004a010497382850542355c9158273a49e03fa094c0c724fa0142063c09f01de3d9c06340ef813e0fb404440c7813e0224a6480ef125a493c04f8025018e164416b86d524da3c5c23e956108465efca25801f04b604a43d7855708b62a6c1b781ba818f532407780c7261a358407794c9042e24ecb8f40c7a99203bc496924f013e50a4063801f28960eac11d82732fea3c5c2114273a992027c34b924f1e2e1de408440c781de5324496924f013e09cc17f8f1706e2031c23e8c5720d109cea6480ef1ac2085cb8f42039ea2029487041298bfe0c0c36d8599059a0e0c3408bc081df25ac13985b3010e016402d8057025203bc385838281df0094bfa960704061f3c17f805106e20dbc077412992d6027c04483cb1e2e09cc2d9881d004a532413f97f514d253cc8a681290dae0c2a13fc96b010e015c02c809f1ece09cc40e870b0d6a1a944b7827f11a22a32094c129222d09ce193827312e60a144b594c9013e0224043877907960a84165833924563622193c273054e25ca139c93b12d625cc04f827304b6027c4ba80871ece3c5c02d82450f023bc445e85832b9509ce04f896b12ea25cc40e94c9055e0db41b58bd5064e50a4139906513cd0c9e19382af2b9a227c2c18ef092eb06e40d889e692e724ec4b5881d013e25bc4888ee892df304c60a896f15ad0dfe05f863706fd25be3cf8069010e036402c805b03c621141c18c0f17ba0b947a0496b92760b8604f808907960104a6482e112d629dc4b6c2f1269925ae04f812901110b867f390fb243a046c1704129a06a45341e58129003e425411995671f2a217c8f29563235120861c888208c9b19246af864d1285066e930896a819707840dc80c90196047c0cd48a783ae229c04b496b83a2142ca92494d8daa1a32007c00f0032082445e494b848e2ef24a3c9471612094c4a58cf0928f33c44a3894baae2322a4a3ccf104aa036467a493d8c6e1e7ca1a4939a7c616fa490d21d1ded244602080871a3a06d2484c1670e4622ea041c083287234744ad49018b563ada46dc4f511b329f4b6448d18b4a06d2450c22504463a3a440c51913211a2e3458f90860b1b6435a87af060a1c4a437c6d92c1521b615d8e390aed216e805900f1e6253fc7e5428993be0a54144464b839e02ac32542f985f217b421583610ed25f22354c233011e1aa428e484d8c4646a21b8c37100a120d661d8f0326c1208629393b0901714fc4c58de28fef1b6c35a830129151eee7488cf68f5314649f7959e8aff24742bf479d86923ae453f831120750416082832a84075fd4101477d954a3a343be8f208f1b077c0ee8afa8ee3103c22346b3804a1accbd7476b8f463a1a3b0c5351bc51d5e03b8a6f27c20f9a38dc2f70e351d561ca89fe8b0f1ce430d400d8b0e003206cc5ed01b10176265805c8ea316ac90b472d8f322e0a011c2f7127900460088022896b18044db44b18f4212c223cc6af09690a060458dc8807f00fc1404277804209da013c02708f1007600d801c8caf162c6b844edafe213b22b8c3850ae1194632886088cab195c32a471b83ae))) (q (ReplayFast.packedGroup 6 0x26e14982871fc502161508356810322844b140738f4a109a01fc7050ea61122009c03f03e9003e00780131445003e009800f0b6601cc4db9035018e113430192df00aa149c040832d0f6a1392039c00f0b660a04040807314c23b8c88b8013001e053c7f382ad25bd0206009800f021101ce009800f14c216cc276891c80ab0e44455402f8e5e5f12009c66504ae0094331867b002614dc2d9802f14c2019402a800f0cc2111c1fe83ed06f210a403483cb049609544dc8073050a02046c4891d139a39d4a14876b010a385c315408591820bcc5e44081805e01543ad844c80e74fa455c405580262984017806507da095c03480250cca198c33d8537001e16cc2ee80550422493c12582550c7a357488b8073246a500c040968d05c63dcc1318a5f06ba124c1a58f4b02923f9a039d11704ae01a434794f3137201cc35f8711097212fca2c86bd090a06bc14283430ada041a040d403090a12ea02ac013005e092c12a863d00aa357410b8d6080ab00bc0098a61049618f412a866504ae0094331867b0a6e2adc35f806507da3c5c034800f0d1e177488b971f00aa5a34039856f0362118c040842080e753cc0399451020a344c62e82df1789015633286630cf6003c2d9834706861af2017c01314c2359c247800f00262984125831304aa19942b3802f0162015454383911ab9015673a832b117e36ac35c8f37267d00be12b801314c209544dc824b005e1a9c35f8313127207dc1f783cb001e1a3c2ee91171dc622fc07d8bc913e636ac08280bd0ec65ce49599803086a4472017c00f0b660a02009c665001e29842d98607258619442e585cd091e09542b3801305020b32009c91d00aa2a82007ca61001e1804125870100261a9c4db96c880272984007824b004a16cc38387010cc617d433a843d0d6a0d7c09d400f805e0ce4530802500261c04383800f0136031c04280c903762adc0788495113a4632078c08514b60554b8540c9818e29842d988da813729842d9821314c2009438087070135021617882e517b9003e017800f06720ca4530833d04a60094009929f010a09bc1e580c9018e00547718eb914fe0bd4939807517b50326383870114c2026e0dd8ab7271d0216a6380250e021c1c53085b30852031c771809b0c0a19142e6808507ea2b9c75c82f5014a02ac12f8aea813706ec55b83c2805f004c0078a6104b6027c01783430982445c77181e12d420e9407887cd019200940a7811f1fcd00be3808a61291a003c12d809f013600bc1f4952901b6004c94f8a610d6a1304b8f8138805f1ad43808a61291a004c260809b001e096c1a48a61013e3b8caff80db0e021c1c35286e1004a26543068ab70c2e0c449b18a4b210644ac7b49111005e10d44b341118692043601287348137003c12d8013253e16cc3028fdd009e163c08885cd0e0216cc54c851d0d6a130404d83330219026e04f8a611dc6445c380851d0e0e0d24919809b029e3f9c246849309724ccc7348172822316cc30285cd0e022a6428e8707135a003c12d809f00264a7c53097b50d6a13047719117021a0ccc9198111148104e63ce82f482230e343f98a9c821b298404f8ee30d6a1c1c272834902fe25fc24a8eb914fe0bd47aa9272813729842d9801501360f0a042ca61222e0f54884401394c21c1c380800f002617e4b0a96090d02265435a8ab70b66021412d84310222027c086411197960d7c09c82d0821b585434095a10116582412d95ff2fde09dc2c38333059230a408693e324b61b840da8545149625dc00a8e3d078504360b582d0810b1c0453096150d02021416881af037e0ca415540858e022984194835e80271ad43808a610b6629f416881390b1a1c1c54c831e801f1c0453085b3010a004c0078a7d056a0b42009c8d504821652007c0850bf204445308701001e06cc063827b00260b3490880eb048247b40664013848e1c1c2d987010466023c2fc810d0222298434082a3132a235418f95a10b0e004c01096790692234c0cb86f684f7298404281b3018e125452341b3872217e422381118466023c380870714c216cc0d98ab70482164a042c233011e298413780850e6a09ea042ca61049208cc04785b302223c5c81a9735018e512c042827b8c9a1a5a088c5b30e0208cc047826f0bf20434383824702220904bc783310d2e19ec0d9801b1282120413d42cf9e3a3b14745427baf1e17e4aca80eb14c21ad426088d10692064424c93a907860052088c26f14c2091c2d987010466023c2fc810d0d6a250c32694c70f1e278c0df827b1aa20b3c08889370691044674c8110859f12241f9427b8e02298425e848d148d09be53085b3042726dc46c410d8d462354309410986724b7a082c6872a2e025a018c031151103fe2d58626805b18dc01640e7817e18dc8f4938880bf02fc073402d8f32197a00cc02d00be4cb400d8019253e0cfc1a283350b6a160c1a3830f036a17ec2ff8d0501fe3954084845c81ff00b41a2833f061e017c9968347036a006c2da929f066a3414669405f868a00b419f85830b02017c0f68995061d017e016805f0496090463b80670e5e00b430487a505861d4c19f85b5068e159c496844d1991017e1a2802d067e0c1a016c105005a0d1408680ff265a017c46840ff866a160c1a2810d1b7e0b3c2fe83cb020a1cfc10982330b6a) (q (ReplayFast.packedGroup 6 0x18e01882a70916010c53085b503da173c03188492586093c15d82c30e5618bc2e781ed054e03ac528866506ca1e0c2d2888b0641018e02180310c5e173c0f682a714c216d4075836500161694022810109222f942cd83488087010c49d8030808700c41538a4300624fec160803127f6010c4cd800b054e0d94012830f00c606642d280eb0ba65ebc0658d3880c70114153810106ca12548f08fc72c81010e01893fb06ca0a9c022823f00860b042d282490ce6125485e81ea808700c4153848b06ca0c243748d27092a12440218bcd0cde04ec0b282d91b29010e8da82271e2900c601884f50ef2100a018d0352d9203fc2da80310466092c46d884900c6445c07d804280c7088c14a94ea806340d4b64810901fe16d4007932d253e018c04784d72fda2e2c276860d0ca600c41118f0d1d123b4c3798964806340d4771911701f600c2047d32d00c6173c07585a50109010e1c8801480130124004804301860124004903501ed00260048233011e13d40078ee9021253ac11188ac811f0024024808f026a4fec1208233025d04d67518227201904be0b2813b27f604d40978f150b6e53ac142828d028e3b4a097c13b27f6089c8da85b7025e0a1414690df028f0aec1408e39155d04ee9b591b2826b0a5c097d2851b29023e00482330092003c04781392dd6266409782191e2a0a5ca75412fa0be0a5c9428f3a811f173c12085b50466023c12592bd14fa1624386869d0e6a04bc00785b5257a1ba48e58e2729ca04d4c1094e5026a472c4ae813a826b3f2c80792851e6104be15d88e52a7103e610190e10ea241d2004c049001240d407c80f79276100a004c049239600249f180f71d463f2c7fe8223044e01347f3900d0016003c8078f311fb6539480892e901262024406837b11c6401c241885a81ef04d407f800b01ed03fe27a800f01fd03de09a93e3239604ec00780f7051a3b4c11390de81ef003c0b28d9527c60524408880d0fa2238c09780f7028d052697488832365051e049800f028e3c447898883029220220b2d097044e3b0a0a4c093001e051c7888eff06ee16f4739867909123c2a0a3c227299a45e209dd1cb236e3c5484c917d1f3a438ca72809306ee0134a6e92e8826b472c14b85af026a291c1b288f510122044407880d105e1f4447f88e3025e0a441588873061904be870820320ea3d443a882650ca604ba09ac00b148d00463318665063d002e1b2829b1a99002602491cb27f65b2400796eb0272004409d81471d663b0c78a80091d1253ac30880930cb207d40fc81fb1012002c8f281351da5051e09c814f2d9904ee09c93fb001e051a09cc1391d45004600893fb001e04ec0a3c29718bd04eeb6493fb2d9a1ba4b75800f2396053c7618f151d121844049865903ea099c4d588091da63c2c8f2813585360bbc118412f81b634e2008c0492d924fec2da8011025d01fe10c905480234fec33286532fd65b24b7583650b6a003c8e580250a8e0c3c142832d05360d1400896cd026a2cf43068a89040604ec7598ea31d863c5477f8e8901ee19641bb85c7012601fa09dc14f027308647de41358b6a0d9418786e30cc65fac3c18ce3128206bc0df85790ade118c2f197e5083d00462da85cb0bee51f427284dd073e06fc008412f86ca34e430196a1061a172c67141099b3e447207fcf150446447a07cc0430187016c0434049a116454c07c8ef3018601247ba94c323ca20249748285122103e67ba80c30092530c8f28809044e086497491512086088c142800f0b9e43ec2cb810305761dfc10783650aed030e7f980c31de6053c8a640c392763fcc01d80490b5643ec14981f510124794a618f7480933dd40249155001e4544061822521f5030e024836500a23bcc8aa800f044e4542024c31101863fcc02490b101f20a74a1582bb06ca014461640f9809242c40618ff3006e16ac87d829503ea203447194ff229e43ec08182a10332256c1118ef28093030c7f98093006e0c4430885ab051e0c5433881f5250a20244068813046620bc47194ff229e03fc87d80f917a2452c402837b051609ac2dd8049042a410a07fc1990b5607d440788ff1c320a9c1b28349229a1cfc4cf80ff0d3218e43cc85d481f30a3c0618ff3006e16ac0fa880d11c653fc243914e81870c4414b92850466024c09a81090306060447a880f11fe204401b8e19022a04e406194b112ba15d42bd947f0f860f4442540c3821216ac308803701260a5c9428181030603e447a880f11fe1a3c1888e19018603fc261869f0c721e64858866d0cd648b414d86f11135030e1888297250a08cc09a8139021204540c1818111ea20443e88809105e00dc70c87430e8204bc05e80c3046a03b4bf390430c460ddc89b83c72f62257a09cc147028a43ec0288ef2825f1f240d5883f109652044308899046e51a207cc8f5101e23fc40488951026204414b8e1917a2452c33780f9240a374c40287c32da61c843c886c30c7604bc06188ba826b23d4404882f06ca0db41b5833f067243ec09c914b026a453209cc297245a42c407b886105620acc82184f718e90426188829711ea00dc40887e52416452c084922d1bca42c2084c1130fc6453407b8a77053642c2083c09302ca558a082cbfb28664bb207dcee3063a44642488a4081e3155c16640c98a321aea058c43b2821) (ReplayFast.packedGroup 6 0xbc9688cd902cb02fc100413b805e147c0f4975502a5027e6798c8700ea3e02017c13919da00bc643809f19ea04ec19e8b6c8277294c515832918e5027e017833f190d00be676802f19ea27940c18ccc805f0d1c6768025267e14149208b6d142233340178eb508f211241cc839b0822027a09cc031160903565b681cd0a2205a43cb8c3b0062216458287dd017e27b49238145088501ae0188b0503ae1e5c1b188590fba2db443d88cb287e33b44408ccd027203a403580f9014e1fec22792d119d24d8406a85110c3e04541aa4139817e02f466c8bbb25a2118448d8ce881f32db40eb879706c621640188b05110233345a180f9017e336207cc1d70f2e1cfc1ad836310b21fec5b68bc325a233b428b93bb0a4e4d94639408987223b9203fc1310d96152433b82b68067024c21d85a900660012032c1dd27ee491a01cc521283d00de0188088803f002c21d8000802300040058037003e092c329838500224fec09d93e3087629d401c40118022019403f401180fe00441c2801f0496002c07c843b2b3a0b9c9f1813881f33aac9f196ea80ff003c1c2801f0496002c78a81ab2d064f8c6294011803e002c008807f001e3c544fc81aa80ff0e1403f4011870a004403fc01f0016271401b8653027610ec01cc6290c220592008c3850022180403f4011870a007c0058065002210ec6aa4011a43a0e14347803900ca03e41e5950d051e06cc00882192059004614280112add06ce142801f1a160c2c008c103057e004207cc01f04964f8c4aa4065807216c40058037003e092c329806507164d34431828f11c606cc94f82bb01f106ceb7592171331019601c8385003e002c21d92592dd624b4214824b1272266c1d5878280730e14032801f84ae06cc01c9035001e007c4bd89b6803f00e481a84f30092194c00f911d2e3e18a4308907e803f00e481a80490496007c0dd8295269a085c69041bb8072092c00f800f042e417a01cc93b04ae00e40d9c3cb011100e6005803900020e14bfd82252e3d00e6329800b036600e400041b3800216c41c5886311c606cc90b91b3044a44720d9d097044a41fa0d5c653236e3c54721909880ff092c25a804900fe01941b281ab249e0c1c142921c835712d403f806506ca009438287830cc61eac30c8871060e0a9c58a407f8bf61eac2fa84b5001e49c401286db038a0b5418183010cc6268c3c18db11282341403f817f290e06ac1a989390c3221c455586831c3e35e40df8fc483570124012800b078225540d585f3119a023421480048357493c2238d86832b003c1f8400b8016065417e8f64832f1354a5e4195927606545308d94832b24ec7448001032a0f6c7ca419580161ba40478f9d00022894798400b9f2a002c7ce81951eca298449d8d94832b055474481511e62002c7ce800f0ef23e6410f8f3a8017002c7b2815102aa3cc474487791515002e49d8e8900f600040de82191ea2002c79d418382d63ad20c0c40b16961b1c222848b0aa105ce0b88907284206bcab4416d81564faa0a9d69703d2054c2b58cf482a733a43d9815325622db20a9ccf30e3e0ce460340e38c6a4aba06dc1cf03b62d42068c0d123d9032e5718add0a122b6a061cabf15da2c2441a8b02816316bc48040af832a403204fd63908ea282203ec2f715d9016e07181a519fd011610b8eba806300c4282804500b601a403e85dd0492094c1d280af2d925ec41ce81e70162088c04f40b180020e1403482232b4502be00083850062141412b804500b601a403e86090bba092412982d52bfe027c1ed89552f625b3204fc0b1013e18e45d4892f1771027e04f80af02fa3212058c2572d9e030a057c09f190a054c9c1409f83ae20c2018c07d0bba016c1248253008a00041c2892d089a01ec018407d80b6089c0b596e10092016c03480db2eda4974bd88eef1f32051c84b405b800201f40578385008a560456282490852027c492840300b6496c52e93c6815f01f404f8385008a2b1420196e12f6229d44b680db1eca051c83f407d81b602c2022c16b00fa09240228049079602bc9f1813927f628940078c5e815f01f41f94045879605ac02497a300fa05ac02284f30092092412996a1074a0f2c12b816d047a05cc1c588690fa65b249fd830f0e1a1c141f980cb02060c7c22c80af0eb105ce03e804924920864690416d8f9a06d20b5c385000105261c292710b52168c00791b2828f00e46ea40b19d123c4c76180930161005e6848016826b11cc1ed81fe825f066422b412b9732046c594410988f22d62031c063182504066b1890f1d0503feb51865a81f7595c66140f78d6a1d3a061c25700f6321a042d027193d018e08d8006808b49c400796e0808742fc36d800f291500c612b8bb718fa333431c8452801301dc1ee4001809200240188043206a16d453082a70916018c62f802506ca023c38280850002032c06182a7011e01fc38280451a721e2c01084dd1485032e18396a105a501fe38283651b62268c1a440018062010c81a8063011e021438296cd2dd60a9c2458a610b6a01140cc818d03264e04521889705a605b4b5080c30f160d1c6ac86010bea0dbc000827d0e8a01fc32290591c2a070c86e40c394c21dec331868d11aa34e2042c7050e1a0a9c81a8045020604ac008831f1a72090c04285a5057a290a047c2a71231))))) (q (q (q (ReplayFast.packedGroup 6 0x28e45fc410785862fe408380ab17de0e845fb879f07de078c0d98bf1017e18dcaac85170a1605120d9c12b17da078c2318bf717f204ac5f683b317e61e7c5fe943f119223cc09684c702562fb41d98bf307422fdc5fc83ef02664ffa096c7690d9a1b2432e865f0b3e18740d98000820f04ac5f683a117ee2fe416183ef06462fc41d98bf305da078c0968bfd0a2e041c7d5412d97ee0b0c19a8be702ce4d2c285812c86471ab493f42ed898a1b149ff81a7097504ae5fb841d17f101ce5fb80731c2e0b0a039c2c30f361e540f1803f17f9016e1258b3306262fe402d82ed034a06a4039812a85db1e7cabd943f21d6078c0a2cbfd025b11e45fa405b97f21e7c161883d17de016c5fc879f06260cd45f3812d2af628140f1846317d9016e2ac831317fa145c9da812d00b62f9a083c075058501ce16180bf17e2069c46487db17f21e7c0398f4127322fccbb18bec80e70b0c2ac8b1b01ca2fbc0398107069101ce16a853f00e60caa096c8c90fb6230c1a6816705861e140a280e882572fe43cf82c3025602f4a23814f028a158c1a888ce80b70b0c5fe851717f24bb4462925f0f2a041c03a805a820f0b0c5fe851717f24bb446188892c8e02ac5f7812d17ea041ca32412d8586149c9b2936318122fc2083cbf917fa0b0c28b92ed118622bc08a81192c8e2fd49b082c325da23243ed807527ea491c25140678a2e4bb446288eb24be230c42388cf0f2a0d34a50948102ce4eec391923101421d2c338812d06a21e1405d810680c701e40bb822a807f0d1c01f834505da0c8c2768063280a0d1c276832305da00fc1a2853500c7002c0558c931a22018c38d403f86460f2c35787a51436019c736853f0032480c12d803f11fa1d72033ce6d00ce0ec63c7825a85db0d1c1a2832309da01dc18986af0f4a5ddc5c68b5b167e1e845d2935f05da2e0442a976f0fda069c05e83b102ae2cb45c3811328961e3c4e7926729c90c8e1a280e10d5e1e94191871489db0f2c2688077006e3c32272c07504a9027e287809e82db073c0b642fb85f6229a1cbc601072d036e0ed80da89bb004412d43798b020de226dd34104610fc62c183f084e3040c138419f839a067a0ffc4f103fd1016202950c898701d410a43798b220de220cc5b3083112fe3188a6d016e12f60fb82448977235cc0141ed824e07b225cc24109f104d61ca81350ea9082e105825a84a30944bb44499834a51221c9c393008d0aae33e8739055503be00790350022031c0778499050a539425ac6dd1a49126681a80490022380c063435186a202f42a640878082021a24ac07504f5106e223841b1b8505ce31b958a8197090412d40318062032a061c03101850096012817281a30094068407d806201f202fc03100bd124601286fe891f0094326448180621912139c02504e50b8601282e088e700c469c436780620d9a237c0310f19020e018808288c70094405445d806217921cbc025072d00ae012802a86f300941bc4419804a106222cc0310a45115e0128552871300941c4444980623562222c02508dd110e012868a888300c4344443d8062280a1fac03107e910c60188c60884f00c44dc442580623682210c0311649107e0188b6687e3009432b411f804a047a1f7c03117110fa60128da287bb009468743d1804a176a1e1c03114d50f060128be4875700c44fe43a580622c1a1cfc03113990e7601890a2873300944d2438d80623d9a1bdc03115610dde0128a4486eb0094509435f804a26521abc02513150d56018894e86a700944a14179804a05e218ec025126d0c5e0128934862b0094438431380625a32185c0312cfd0c26018968485e7009442042ef80624fc2173c0250da50b8e012942085bf0094309425b8062096a0f5c03103d50b660188944859b00c456842c980622b8a161c03115a50afe0188ad4856f00c456742b580622b62159c03115b90ab60188ae88557009418b429d80622b22148c03115950a2e0188af0850300c458e427d80622bb213dc031161109de0188b0284df00c457f426b80622c5a133c031160109960188af884c700c4588425f80622b7a12bc031159909560188ad684a700c455d424f80622b92124c0311579090e0188ac6847b00c4590423780622c3a11ac03115e508c60188af6842f00c457d421580622bba109c03115f908460188b12841f00c456d41fb80622bd20f6c39b008d07a6113913083cf0a5c88341e1876651620e2c7130387003c38b401994fa003c00c41018b520402022c229001e41040228eec80e71abc039406b80d6359204dc09b156506ee008860883670dd497a8d62835744cc14790aa82a701d409d4129825242e485683d71d9d04ee212957a827302dc0d3950481f3251c67b40db83ba036c4eb8c8480d7003c4f7402f81f22db4017806b19da0cfc194833919ea31cc3fa8c0681f30cf4017c06b19da00bc674813919ea142407c413980d633b4643802f068e5ca499f40f9a67e321a06ac0ab001501ae0d980d5190e275c017806b19d103560a9802f19d2521c5b6975b0a0a14cc29a8ccd19ea027c93e8c86813f0744c0b8835086a207a035c0d500d63362017c02f036600bc21c8ce1027203e4a43809f067a321a04fc35b013d03e60d58ccd02722db409d80ab01f2321a0d5c02f035606cebbb8cf4835704e409d8c870f2e) (q (ReplayFast.packedGroup 6 0x9140fb814514de069c0a6822b10361fbc0cf87f70011053616a806a828b17bc3ec887710320f8c11582f1243904ee092821518fa00ac37280150f6204eca1483a1028a32343e297991b2602fc180982914de1f5444493a3063d05160a093190f62190cbd287e70d060c5430c89ba8277005410a802b0dca05040928c7d192e04ec64697a519c60f1c2df413b8be21354b9180bf14de11643ab87d9122a1fb437d959d02b904960158015240e119ca1483a1028632340908007042a10e4bbb8c9119325a6c45a888f24fe3254a01824b090a120c4bd97ee819f005406782148243275c00a40cf8c16128c63e8143191900ae6228015042a10e464884c32456075409880cf005604945d5813b0fb21f5441f8145193232440908006828b521c95889cb192e1dcc0dc84bd1f1d04ee9158215188a04c400a8439098607546488125175608545549247191904961a780bd13ae001c0b487c70f9220a441f81fc824305a4622834f042a22bc3c29361017e0ff45538c8c805704c410a81d5069e044c0ab87e9104e20ec0fe802b1755033ebbb8014805708540ea811302ae1fa445780150872324464c813b001204940938121000e34a4067816913ee5a6c9b0878518ca119c1fe80bf306600ac646413b8fd6497c00a8439192225441d6412d87420fe201ac1770571005610a8c9303ba130c00a8145192e5c8c09d40158986085464981dd002a323492387db119255ec64b80352d5a04b464a941b06fe00041d085dd08d904b610a957b192e1b640ee8585074e0e5c35a8c99060e51eca098c90806b085464981dd1c0a157464c850500e5005610a8c930796130c0ee8011192a1e7c00a83a10766323cb5681331e824ffcade908111920d143ed88f3193204b40724015992608540088c9501b2325c0958bab0796130c0ee8a1d029a56f412888c71192069c05d80b90fda1f6c0af815901ca0b548408015006a031c7354035806a3c7477a8d630b52217c00281150f6d053610a8011192a036464b84c32d5a211436c97052fa604fc2339459192213a43c78c992f1e5cf20a2c4c3042a324c0ee8c7d09a200fc64c87950c82385c4648c8d0fb603a405e8bab049631f46498c95083a512a095c23309b9017e10a8c950c1601d40958c9706fe1bbc01f86af192631f429a805e825704ac10a84c32ec23252095c981029a08da083d0810b92105202fc3572ec9005e327825a8013017c28282c3002e2ccc004844f00222fe405f810717de06cc055851f17ee1e7ca24410780be141416180171666073c004801117f202fc2998bf70f3e1584051c8c90fb64fd202fc05f0146041c1c8812b17fa610c0518bf70012041c0958bfd00e6078c0088bf905860ff4269893c8257017c051810707222fdc00b8b3300120b0c0088bf90a2e4d3c082410797ee0b0c00b8b33039e00445fc80090c6e02fc5f6812b17fa145cb408d7b07ae255a051c05f014614e45fe40a380be0154004801117f20b0c00b8b33039e1e4c5168bec80bf0b0c00b8b33039e0024227801117f22fbc0d980ab00be05140b98bfc80bf005c59982c317de02ac004801117f202fc5fb879f0845005e0088bf900be2ff40518017290e2fdc0838bef0c46144c8d74107802e521c5fb80a300be0b0c004801117f2041c0e3802517e643cc2638bed127a047e1fe93a8820f005ca438bf701460b0c004801117f228fc082401781460024227801103c6005c083853b0365041e0518017001200445fc82c325621dbcb48955307fa0c8c4528bfa8147002422780110a8214ac0d94017858600445fc800917ee55ec46388a309a6005c5f6893d07fa113c9d481b302e20c8c27e405f85860754004801117f214f42a18bf702561e7c03981e309a624f4518805f07fa10d49d48bee80e70d5c6f14017801201cc161400997e2004425d80092eb60bb44f8800989ba0fbc5fb800900222fe432780d7020e2ccc00b977328960074bdd846117e60e84207840d0266131cade88c7114612b4233811f0a820d4c24d401797de041c1c083ef17ee144c0088bf90c46005c34782c32d5216842ee898d11921f6c46388a30fda252431a86330ed21e7c00489bd00ea478c9fa80a30152069c05d849917e61c54b8283068933131c0ac92e1095d041e3748011020e512a03bc51500b702ac24c892880132fb40088bf90bde0b0c5f6807700222fe401f8bfd0f26133c43c88f3249a2e642628bf709a200249a482510cb60f9c02d80b90c42188c0bf82dc898b0b0c03b84c4899f0b0c5f6807700222fe401f8bfd0f262324ad48bf7098b27c45f7801117f20b0c01f8bfd0c460474a438b3289770cac0f1801117f20b0c25d80d917ed12ee5f881e3097600445fc82c3028628e45f942ed8a3e0bb225dc1e300222fe41618bed094717ac3cc84d508b223e448a97852b1511663ef87f114de069ca21432388ce11d4a378bf280e701dc03942edaeee06cc5f78bf917ea2ff428686230f260b0ca1e88ef124618e443d888116662e6419987bf0ec906ce5f782c317f22fd45f883ff111223b40d9826117f906ce1618bf517f22fbc5f883ff1112230c7bc8bf711261f7c29e816d1665056e05f815a82e702fc586412b97da0b0c5fb803f03c6133c46e88c911e62fe40b98bf10bd61164095944a828b1cbc0a2876103c50516161843917e6) (ReplayFast.packedGroup 6 0x50fc46288eb1186211c28b879f0466005429380d518da1fd491887890e462a4c18c95630c4224ac3a540d58112330c01c8cbb01e62d7c28b8217069e4d949b18ca307fa041200ac217007203cc5af80d5002903ce0448cc3007232ec1a780f3002a03ec289852b235d03ce29780f30302328a079c52f02e200e465d8217069e03cc27e8475195a43cc09540f3869e14bc0b88217007232ec1fe8413127a22fc1bb93c2811300e465d8217069e02240798b5f23b24e742988ca307fa24f423a88be81e70d140798009069e00e465d879f023604c4656832b067504c60bd8c6d069a058c044852d0e5e00e465d846f042e0d3c23a84fb07fa102c65180bf0c6e38fc0989207189d04ae9d48c8881e702241a780391976085c23f982726ee0ff4651893d08ea03ca044c039197600541a38b5f066a0d3c3cf8217122e31b201cc9d716be00e4636834f042e022464b864b2eee330a073c9d716bd022601c8c6d0a42039c044816302ce13fc5af852509161132044c21703aa00e4636834f25a2328c31b80bf069a04ac71f8133011104ae073852107fa14040d6956481cf1dbc3304089887232b201cc335011205ec39d852100721402044c217192e0ccc06a8b5e80730ff41a78cc30f26085c96884111946039c968873b00720224056409ba852572a049c09300fe08948d3409380fe0894806815100ff01fc1e581c31eda3f9c00094bd10d2204c42f91e511ea4f9c84391b7050a026c04982db06220ca4095822c80ff0f2c00094bd10d2204c0e18fe700fe23d49f3828504f63dac8988feb210a1ee418882db871a53f213dc1c301dd01fe1e58001297a218c471807f04f61d4483f427b80020e14b8f407f80020e14b8f821b00d200041e594bd10d21f4c42f91e520fe01fc00541fdaac60ce409541c5a7ce00020e1c3cb00025e8c4884049a69a01220d1c6ed1ff104e600885f10979004600881c31a81004613d802f0386322c10288590fba215440c81d5092a491c66d813919ee5ffc0fb80108273125409c81c50602302c07c8cf10f5a09ec01781c31916081442c87fb25625d6c5b885050dea068ca2041c584f600bc0e18c8b040a21643ee81d5092a491c66d8851104e215441f8c59026207f45548bbc838703e493e8cf0827300dc24a8ee281f31254017879f04f60b6c70b825119b6069c9cb827b017a2ef432782d503ba00bcade88c7114603e422587af038633940e286bf0271070e36c81c285b703e422587af0b5a1b6418284c305aa0b6c4e7871711ce0504b3e8cef0831130e01b8ee3005e09ec22580f906063164551894a8387070c4e7444b9a82322c0c2c0f9006e12540c28ee281f3156407c43bd885248821cdc7670706221432e418589861ccc017879f04f6075416a892f25d61ddcbb780650a0a21540d380bd19b61fb45de8157022606145b8950f108a241c1de83bf19d6141c668839b0942112c20683528737193c1cd83dc898700bc3cf82d519ca12547a043b1848a1372008c0110761032e00880ca84170044105401980220062017c011005d031e00880c6897b00443dd44b1802212c225dc0111afd11ae008846a8893004422444af80221622220c011088110c60088430895b004477840ad802202b224dc0111ca10da600883688933004453e418b8022062a242c01120cd013e008804e89070044850447380223f7a16bc01105ad11b60088be2886b0044bfa4423802226c2185c01106151076008965c882b0044ac444098022180a1f7c0110f690f5e0088b40878f00445f543ad802231ea1d4c01117610e9e0088ca084cb0044132425f8022097a1cbc01116b90d460088c26869f004465f4323802230d218fc01119710c560088cb285db00445eb423d802208f2170c01118790b0e0088d348573004469f425b8022274a126c0111955092e0088b928477004460a42378022330210ac011185d073660583911831071e318875281bf358c43188e310d21f4c42f91e50876169c70381472986531431680df283106ce0088472831f004461c8623186905ce561871482bf320464d415d80f23c6a0a6d2411995051669b88dc827707ac30a4129817603a2092c075059104860f5818e820f00dc77140e1852e3f9a06ec4350811033eab1824d104501feab180ed11c202f406e81cf2621017e11d84f880570a1c0944017802a5ddc0158c8f042a005400b805f192e28e491a8c9480bf521c00a4017802a041c0038215002e323403a81d5248e038464c8215002e323405f802b191e04cc03a81d5002a28743ec87d50fba1fb441f888911ee287cabb819f022a325c00482e10fee3254377805f188a18dc5fd977b0bc2179c1a786d100fe508c30789092a25005e0088017002a08540158c8f01c2004464a8a39192e521c003975b026601d40ea89bb07fa041c067851f193232440b49361116622e43f68351033e2eac00487f71551038610a81d50056323c63e805d191a038464b803f002232543779759175604841d4878e824308540158c8f18fa017464681d5002232540708c97007e1bbcbac944b1755038610a802b191e017464680150be228e48fe8c950f225e940708c98819f14d4039402b827632540158c972e46033a015c2150242001c0e6812518fa04ec03c8c95002a00aca1483a12836323401f86ef2eb22eac06b864f0bde))) (q (ReplayFast.packedGroup 6 0x12659d8143167100c60ed836110aa243445187ed099a04ccabb977905f651bc37c804d00e2177c1d787e12415008e01481db001a5ddc018802305c200bc11d879700920bdc10081a5079e521c1eb4049805201e4006977705c2076c0f18e2b13a206944eb83cf07ad008e0188029001a5ddc0ed835b0046078c2428e2b012e10ac58588550c6212ec40c80792ffe27440fb80b70761008e014800d2eee0124102885711e612043bb8023015601940258b4480cb521c0064023890200a4024820510b21f74428882710ae23cc098803106b62e742208bff02ee008a025c029104a188cb958b3480930b54006835b00861302018c2f7001a27c41ad830f0902041a014c00d013e00a40068049001203540048e2b03c6097c2f68029001a5ddc16480310e8a2c2a024c50527b900a6014803da4fa0032018c00904be0034bbb82c90f260be2014c0250012094c0f18309061e00a415f84d5222d00a60069777059200a442c87fb01f6445c0a784cd0c3e0ad421c820e804b275c006c00d006200941294031806200340c0804903a600f40048247053a18e4025833f0592145ca1f8949207e4e9446186210bba17bc4139823056e07e411c81470001012e0c0800d007a0024123829d0c7201240e981e30e5a17b447696bb270603d420f850b056e504c107403d809208b4006804918620b2423c80c1041d00c6025800d00920094129803d18620b24018933f14224904282850b04aa107c107852902a24ada025c00d030200c40f1803d0092009412981d3053a18e4215403d801a002401e833f059100f601881e3009200340128253030250fc46488f3048e1cb414e403180920034012825300620b2454982cd00920ca4618800880630034012825300920cfc23c8009041e066c6b54025807a009419e8008804b00341a382c900924cfc4f2924100620954012839c807b078c024804b048e00f2025d571001100f60c0800d053a18e40f18049067a00240ef842a801b00f426e833d0096003402481dd03021e7c19f8b45133a30649d9975925da0734acb404b807a003419f8ba6801b00f402481dd0302012c4c9800d03c617b419e8b270a2e50fc9a288c3118a1da492f88eb01c60192006c1810092012c01e833d164e50fc46487db118e1fb428b87af1326077403a93f5248e069c5cf800d02b20454033806586522e5a006c4d1098e2e6c5d0800d2ee5012e19e807f017a060431c804903ba1e7cbac8065166a20ac47b891f2496012c32f8221043e2cc40f1830301f501fe02481dd03021e7c9d9943e80cb060402488cb11224bb4a1f850500fe01944c4403d848e00f203fc33f1849019603293a9166901961fe840b010500f600481190a0a012412d803d0a16019408c80490a1606046188c3302fe30943cf936f02ca3082032c479007e01cc601403d84b60464282803d007e04a201ec00903020464024879f007a019428482f7040a4f2442c88cb020a30840bd807e80cb0464004825b0302012417b8205279221640828c1d0c9e29c426396552ee6308a01ec009023200f46128049087a0bdc032936f167100f6004825b0302046402481dd0f3e00f41348205279221543f6827b2ede069c2828049098e055c089950f120e303c2898c2a84f7049428984e484d30bdc004403d8012096c0128269030201240ee924126be134442c9031112200f2134c181009208149e4885909a2224401e848104d2300201ec1190a0a0604024936f27520ff45fd803c84b70024024822daae2078a0e1d299001e5d0a08cc049048e4be40044067a5da231492f81dd00ce046496540e3908e1e7c9dd87232902528440092310d264a5c33880e2831f14fc4744129868e01cc59a406d80da04a20c0c0490302002419f82e104b6097c194833d078e28ac1eb41818092060424192408303070c0f1835b0092060423c941305c211b44b883d7004a281c11d41818386078c024835b042a063c11d85070301070eab88048831f08541ad8049031e0f5c618850b05c2126c16a8a1a831f08541ad8049068e0b84284818185ee126a0bdc0491856134c07581e282a31aa435b84448257118400083fd081e10341c298110a0a4bba082c0490f3e077446587dd1122158c2b0924724fe2fec28289eb07aa0ff49d496548107094c1eb8bfb167101fe50280f88093012474a832900920cac19f8c39064e1b6c159833d167e041416a8be90e46059c03f80bd010501fe03f93f4820b0acc0e7833d167d01fe3ff87d480930c8c159812b00fe054400481db00924dac585404980020e1408283cb001610ec024415186460acc1238150826318e442e8a0d0442247a095c07f06460acc095813102a32e8c05e8aa327ea2f843ee830311ee1cb40f14131848e04ae028807e820b301419185ef05660414095800909ba1e840ed976f097e20c2095c36500fd04166028079056501fe03f8ee300ea0aca041c247174501fe03f8083020a01fc2389116820b445c446807f000230141ec8105086644bc0c7921c820b03bc44640fb80fe3b8a079cee300fe00da04fd77724fa5d6ca4389f10592002428f8253013e0952075d77324ae003600682f2813f027c10740d593ae1172044c1bf01d60b4200ac0891986085c1a78039197603cc5af943f0f3e11bc00a93b3176500560448cc3069e00e465d80f316be) (q (ReplayFast.packedGroup 6 0x8c45ad803700ea3b8c1a18e948073003418f8b5b068e32f43c9823103aa01d401c8c85006e28b4bac8c9f175e00ec1788054807717bc03a845910fa5df41f24039801a08c403a8b5b0686002474a80fb00a20c1c01c84dd01ae1e3c16082bb0b4a3a941468ed6807308c40ea831f193e491ca0d87d907421fb4a14929d19510056006803b002a00e405a842709a603640b7828a816b08c43058c9e8073005401d8039001a02d41188e7500ea28e407d8ca92e0a0c3205ac015001a109c01d80390bda0bf406c821d016a093cb828234802b0034213803b007232ec10b80750182005c0708ca3002a1372070c217017e491c4ab87d50a0a222408f8bfa802b003401c803b084e085c03a80c1002e005465a8cbb0f3e4de42308a2719860ff458c8b5e8183005465a8cbb0f3e085c7bc850711864ecc4ab88af1766069405f8ca308c20ff493c939119860cd463640ad92a6005a04bc46109b901761968c6a807700341a7831f04ca077417e81528073003414f803904ca0c7c017834f05fa051201cc00d006e0a7c05681bb0072085c0ae8c888073003401c82311cea128c6424039801a10742138037053e02b40dd85632d76231c3b4890d0dfa36cc03d8f1a801b00e4006807b00ea09f201cc03913e200e402e800d2eee005c01d85dd0bde09f400880db0f26188c22d8c7f290e2d440558b1b0ff214643eb87dd1752221c47588f7087e19741fe87670c8e34bc3a3403b801a017400b80392eee00ec13e801100fe521c5a8403b801a017400b80012eee00ec060807f023a2c6c21b842d0faa1f7401b88af11ee0e0c4828cb70a3e10e404b8f188183000406097770426005c02e8623018e3c4a01dc0390002017401d80c7290e005c1c2977716c2188c6aa403b8182000201cc05d001a5ddc056803b1986085c01c801700fe039a01cc03b0072039a06ac0371e2100e6006803b007232d4bbb8cc3015a06ec2888533235901fe311811c807701fc01d40c1870a5db400b403b80760bf431f8ee28077003405681bb1d4e0bf4771830f1e460a142d5803b03ea20444338f1b032e000204fc4dd0196082c62d82ab06e1025e2658cae80ff003401b4071a50a423a02ec05d002e01c418a800d005e5ddc11b851f0872093403f834f037602b426489d7072e14648de407f80e20c5421c824d0a3e017400b8265001a00bc03c9777046e521c01b8397099607ba02ec071062a0034017826525a20e9c21c805d049901c6132800d005e01e4bbb8237006e01c4a4383970a2201fc265824d13e2521c1cb9777046e099400b8b1b0faa22bcb4d84672c3501fea43839704ca3c64299801701563a2a038c265001a00dc0178079069e06ec056898480ab137411982ce804b4cbc0cf402183f6327403a941a801b003402a8016801b275c010807f2eee027c0608025001a330c65a821700e2328a006c5ed001a188c5ca88f710f6025c145893f03f503061328397046e0e9c18a893f116a1f6c0b6409f804201fcbbb8143085234a404f80c1073e085c1098235061607ec2f686230e425de4485874c8183002c0558b5714722d7a04fc265072e0934239834f00ea02ac266911700a23a2a010c16b290e027c3d6807f08520304a3c924f03621374bdd8aa90c9e1b6c3fb8c41156e00843f983531a2d030604f87ad00fe030445b80d4804b0e5c5b08b55004a2d6206ac429249e54ac1be80c707e50306214924f06fa065204fc07f08521b643d68143178e027cbd58a15249d027e21486d90f5a050c5e3806b09ba027c257924e813f29842fc85ff0db21eb4a1488452fa61a6c18381bf13c60d7cafd86ab073101fe21c807e81073974113877c801b084c0068ca480ff16e44eb83132eee005428f808300fe09942398237049a01d44894083802a01fc1328473072e08dc12680750a321a5426680fb1e32002417f857e80ff01fc31185ed010608d45ab809780ea0472041c623147213341248519237d01fe1098a39195d01c6390815a80cb0e4475a405386860022012c02504c10136231801680970a34769404987be335a01ec395035500c66c280e1226500b61578289001100a644088f712464d62012c05311ed008e2a08171272a0b8a006c16d25423d0a004c00d007a0022006c023001a00a402a80248053012c3d0804c804b012c012802900ca078c0168007034200c2016c8590fba01240328e2b03c6215c47988910052012c011835b104a01c4606844124fe00b4034812c80e300340118065009600a442c87dd0092209471581e310aa243442887a10696050c6078d1f07461b14bbc8655235101260069777004a00a45a28c19024a2c6a018ce2b03c6012c3d08029004a008c1e5800d00620122032c85900520094006977700ca2d1460c85d71321019600687ad0052012c01281db00ca001c31193350d75019600687ad0dd2214c475885910f6214402587a100520d2c41289c300ca30443908511065e50f4b4d922307d619bc6e98ec11b5223ea032c5b90019012e0128029001a5ddc17083d700ca215442c804b11461fec11d8519293a26d40b18169078e085439d851f087213fc1a8846728de5d6c0f14065801a5ddc1708797009b5d4c014404b8046003401283d72eee0b8442a88a300960854290975b03c61984ab284390ede06b41a8960d09fd012e42c887b093d) (ReplayFast.packedGroup 6 0x108cb238d4b0abe230c444927f00fe3294bb180f880ff01e486a405384260994012800d0072009c6a58053002e151431191be80a7009c0fd803904920094211800d2c8e352c2af88c3115e084c0569360807300e40bf8027004a108c006807f042607ec212855b118622bc0298095015b0ff4050d5f9000102562148721079649e40ce803a80a70094211800d004e01fc212855b118a23ac10981fb015a014a03fc053004e0094bb488c3111222bc03f8029196e025400b8a3b07fe329406b864f0a9e4e441998c6e812b289c01c407f80a60094bb488c911e6013401c83cb02fe01fc214809101720004002800a8123028cbb4407f83ba005c4a486230ece311a029c039079605fc01380250846099411b8315031607743908053004a09948f18017004a0774a3d88c90fb601b41e580a900020176a3d88c3115e1c84217843b09be49e43b6953d0e3100e60138025084600e402e8017147600042ad88c3119222bc3ed88f300fe099411b831503ba01e402a80e9085e069493c407fae56188c21d80550425017601c800d02fe009c012842900ba062c21297690bde01e446388c904a221dc3ed88f301720f9c02a88432e550176214803902fe009c01284230ab6231c46488770fb623cc02e8315196e07ec2f7804d00f2015412883e701720b7202ec02503b210a401c817f0006002a02ac07901c9000e01284230ab623243ed88c710ee000c132823700f21c8492380e9074e02dc0d280bd017260441d483fd0c9e11941d083e507c217a416e4003804a108c2ad88c911e6230c45785ef1b8a5cacb5d863700aa0b64109800305220a2c02687cb23ce36a420384df08ce11a411a83250f1d01562f796bb0c6618dc2ad88c911e60e0c463887700f209441f381a5017260449e2887f29e100e6006817f004e0094211827d01b603e40ba8c830e4200e4029c429007501362f386210cb500ee000800b029200140488095302100e601d802e804f002c01384dc8053108c11b8213176a2c7cbb440278052009c026936f002e01d401c8248809b00a40138075004e0094132824907860a2c31b8227274900a601384d9004a108c006817f00ea109c16c826504260ccc156834d0e4600a4214936f00060a2c3e585630c6e28c443591e711865aec2a486210c3a037444485e1100e0dcc22840298e4609943428016804f009421180270052077470b84dd009a015411b83a726de005caf388c711921fb43ed80e9034e014a02ac025004e00a426e804d2ed2094446381a70fda014e76d8052809b108c70b839716aa2d849b7803b909a005a014c0270426092426e8265004a0034014803b0a5e2e149b78427051618dc51896bb0bba00540268f190e8a3c7c1c88ae107120d4c1fb85d90489013602880fb05e2014a01dc02506660ab43918265002e188c623402984ca09f42f78029002e188c28991cc80530994213803b2d75009e012817f004e099410983c3150623244798039002e00a413e85ef1b8a4e94148803b8c6e4dbc14540398426099491b802480530f2c012802704262a0c46488f302fe0f0c13282d9001a0d5421484dd26de0a2c31b8a311382188430e85e10722149c014838710be3e84403871d0d225f62014c3910a4e456a013c0250846306c0c18016804b00540068231063e00e41aa8025190a17bc01f8079197a01fc3c98017145a5d6464f8baf004e512c9b78461074232c41fe83e526c222c443a4027801a08c40128c85063e00e41aa8015007e32f43c99759175e28b464f85ef00f201fc00b8a2f004e0024000936f08c20524658972d07fa05a49b09309116a22e405380a10fb61ff490c806d022e4cda013c00d00720d541188025190a0c7c00a803f197a1e4c5168c9f2eb22ebc2f7807900fe005c01b80fd03da1b64013864f28960efc1ee4025801a00e41188015004a327c05f8029197a01cc19a850518d6059c61f80ab009900a60148009001a0c7c3c98015007200941188c9f017e18dc1aa807527ea506c22d87dd0742188c47b80170cbe177435a839102e60fda014c029050a003474a823100ea03ea014c2d5050a00341188025193e02fc01c8355063e01d408d93f5060e506c3ec83a10fda50a40ab81331951009601c800d063e08c401d80091d2a01d407d8307004a32f401480172e0a32a4099819f0fd6497c4a888211961009601d800d1d2a08c403a80fb060e00e40048015066a31acb8280731952136c099802480531e4c3118519005100ee006823100ea003402a80fb1bd65c1401d4055801a00e40bf81eb068a32f418f823100a2015400b864b00b9015600a86b5072207b43b883f3076e137477080d717bd00ee00a86b5001a0d1465e8039063e08c416a83751cd6177403f8017072200743b883d11a4a00b201cc00d16b60d0c006803b046201d474a80fb060e00e45ad8347197a07541998c6b00aa02d464f4055801a00ec11880751d2a03ec183805100122d6c1a38cbd063e015426e40b5863e1e4c1188637248e506c3ea83a1100250a42548ca880ab035c3c782c10576169451380170c4639241468ea8807700e4006831f16b60d1c65e87930462075403a8c85080217bc5169759193e2ebc01d82d506860c1ca149413074232c4199878f18d607dc115881b102e206442787dd108e23c41f180e513aa3d54b95403b801a)))) (q (q (ReplayFast.packedGroup 6 0x1d416a87a30eee5dbc05c82dd0001000e01f8017007200340018c170076009403a84c7194e093428492ed12ae230c0d280bf115e49e40148084802f00fc012803b0072000c0108027089e009401d81dd007228ec2118561119223cc3ed88c3115e231c41f8017000601d426891e301d206940d380bd00a6119c0288cb719060c545d69705129231243b482e50069014e01d802503ba00e451d84230ac223243ed801500ea03a405e800309a20c94437878f1751014698184e309c20e6c11b402783ba28ec211856111921f6c036801700a200041e5807523c6491c0548c9d00ba3292010c0210a0a009c012803b03ba00e4211856111921f6c46188af007e01d492380e9193a32940d280ad24f101460ee8075248e134463f4027804200ec03a8015007603ac01281dd0a0a00e4211856111921f6c07480bd034a00fc00184d101f2320c5d487210255008600a803f004a00ec01c8003001a0084075803700ea01447874021807e00ec01c800d004200dc03a80011e1e0e14aef83b48043003401f803b0072009400a8053076a009c04c8075007200940c5803b03ba03ec18394290742506c01085091949014e0ee84230ac2230c46488af0fb601d492380e9193a32940d2811f24f1009e1da8099004d01462688174807f005401f852700a6014436c9413152e0c1c0e14051804a000c01f800d08022084813839100a6002401d81dd00ea131c178824d01f6506c1bf80512925014e01f8003002a003435a805300ca1002029c5270db25164ac38a97095e3f1a01fc0250076077401c8003002a003400b803f00a608dc60b86d928b201d426883a101f2506c1d98ca480a7077433f88c90fb601d426884c71636491c1a18b5516a22d5c36c81e0807f009400b803b03ba014c33f88c90fb6231447588c70fda144c00a8039007e14ac004800300ea131c17880e9034e287c08983332a1e241c126969518cd014e004803b0072000c012800d182e0bc4a09807509a20c1c07d80f8807f005c2118cdd00b60774723839716c2188c4a48767270d00ee00180250076131c11a403b802a0094001803b03f6134413e80390426003436c826528b20ecc1dc8427051618dc4a480170722561c53383528077000c012803b09a209f201dc03b0492289c01c8213004a003400b872104ca109c342403b80060094268827d004a00e4109800d06aa51ec462925f11862224390842312b20ff413292f308ce232c2848003002a025c1458637274a177426e8ae1007608d43999319064a04fc47e89511dc20024093845f1d3100ee25284a708aa06a42a54039804a00541a3803904920d14004847903f609943cf811b0b8900e600a8347004a00e401d8479062900ee084879f007e00ec03b801680771abc3d289db08c6320a01cc015068e0094006803f2c8e0d1419a800900720e5c01781690a16118c00b80ab00ea4c2201cc03f0d5e1e7c01c8b5118c6171435087290226005c0c792f280731e7c039846306ae141400b92ed11864ecc423888907fe1a845a68b2916aa50b43278cc5168d000e0068003002a0d1cb2380250072099412495bd068a2314004925f08f20d040fd4039801a000c00a83472c8e00ec012803900a6019c28580170a7e4692033c017007e0242029c50700a500ee01c84d9000600341a396470e7e00940d281a700ce005c531803a80cf00540018347007e019c048c46316a1019e00a8003007e00941a38039017202ec05e81a5001a591c285855d2b9e230c46280a7108e22bc92f80250a1600341a39647068a0cd4004811700ce285c63187c3272222a44ea406788c6005201cc00d000600541a39647004a00e403380910629019e357872f2eca1414029c55d11921f6c9f94039802a000c00683472c8e00940d381a50d5e1e9439f803913b61cbc00b97650a0a00ee2ae88c7118a1fb492f949d08fa0e0201cc3150f3e0d1403a9397004f0bc40044003804a003421180270072591c6a5855f118e1fb40298003062a2d6465b8a290076069c03a89a102b2002408a8067065a31a201dc4231a96028c2af4003804a108c00680392c8e009c6a5855f11921f6c029800300760e9c05f93f28077000c11b80250846003401c9647004e352c2af88c3115e0e5c9b0802987fa025a001c053004a108c00680392c8e009c6a5855f11862224001893d07fe0ff40508016800700ec0148053004a108c00680392c8e009c6a5855f119223cc3ed88c3115e231c43b809500aa5cac2f7807907ce10ec493800310be38049b04095804a108c00680392c8e009c6a5855f11921f6c029806d012a21ac42f80012352188ca994095875e237c2e0817c80771374012800d0072591c029807f0846009c6a5855f1186222493f8029115e00ec5aa936107fa46940508544807700a43908025004e00e46a5800d2c8e108c23083fd12b246a4311803a8053014c0128423001a00e4b2380271a96157c46488f31186222451e8b610052025465780b524fe12ac652846908c20ff44ac8001234a46a41c18727029215142f083bc816b0094014803916c2108c0069647004e352c2af88c90fb6014c03688f3074202d45168e171af603e403483f8816b0e842118ca523de0ff44ac83830e4a1c9c2f385e10bde200a04ac0530072009c0128423001a02541d09429141e240c62840958052) (q (ReplayFast.packedGroup 6 0xa6200ac02b07f600ac01082a100660024001871505d6005477184dd080608fc12082c5058e1694028833500221a541d24051a45a0d243a98496806700240158c4b052a5b0a010c03300420a8c521803300420aec530804180564fea019c021001e00ac15186812b42022c347803306d609b41238045219e337a019c021001e00ac151800900060bac040801709ce3b8c1ed802b06960bac7718fe7044e44bc0199084805300ac714927312d100860208029053600241b280510796014c2ee84dd000608cc1a58021043221b402a405180520d94020829b0012014402985dd09ba000c01082330696086402a81c10931015602a8d151e4e3f0c0678fb480ab0a5c7a2906f006640a2029c05100520d94020829b00120084113821900a600ac0af8a251f81008626e823300410146014836500820a6c00484dd046601ec010c02b004234f4493885f23ca558c74b82971d9501060148365053600240208227043213740d1886d00a1014e087849c80a3413c14b8fba808300ac74e82971df900c640491e5007d00a60158041030e36147f38031052e079c7b78e1100520f6c11380332111010600492710672429c26e8809102208cc8f288670082014403d94bc80a300ac924921c808300ac020804d9d0a3becab18ebe80833f94b5f403f807e088c7af910503fa41ea01fc02b1d0a3bec0fe8ebe802f00ac00b403b950a3faa01acf49006a086c12c4039a2d201c47bd4037801a4f9a01ad01d043641da016c22b2e2620da015c02d006e01a401a8779010e24ec15080f300560b2c19c891c806b24ec01b80ef012500b6488800900d200b4149893b01e500b6004838d00d224ec079822505d60a1c6c28003001e0db4367805f1fc100ae0028e6a804f188c0e880c8803b0ce426e4005800a003c015801d0686357c199833d03260664baa844902d60c7424b8245245a00e2002c00f005600741a18d5f00120ccc0c68193089205fc0b59271079610a418e81232726091454f922d011a1b04002870e803b003c015801d09ba0ce43d78599001209c426b401d82d600d41f9803b001e357c01585f9048e00744e786d92ec60eec3d2802d0b22009c0698089028228cc0f581c8804f091c0e1833107a6091401381b907a25902016c00f003a357c2fc85ff06be09fc1988245037e11da00ec035048e05ac1f9803b001e357c0e1802b0bf217fc1e592691aa21184554801d0db63314016835f007e1134207848707a207ac4a690af0ee900fe01f95d707e21b7c13c403f82d624b424b95fb08f603c45258395124205547d0402d8b2235d4016403b806a070c00785ff02d649f43d6804300d6137422b83f3155224ca01cc16b0056003c2fc80090d821c3c01c978f2b2a234201cc0030db603c484083591d2900b620b8e6e805700e40158035001e05ac1a2802d06720d0c02383f3007601ac141403b82d600d41f984dd001e357c2fc92691aa247b41228aa9003a010c0904039801e00ac01a833909ba0e4c1a18d5f005a17e42ff816b07e6111c01c806b0db20eec24881eb292a027401387752f1d00e69348d51088609d41f4402b801e00aa01ac00f02d60fb40638035007212d40164039944e2ab201ac035008217fc00783ed018e00e40b58779010e016402b80f713e20ce426e81eb0276278c20d403986f2512c13984dc806b0e34007802d018e0fb40b58d25134e026a015cee9001100a66c29116804f23f426e40259a8e1692011c02b0a0500560f48ee2801b01ec0068339002900360118015050a0f2c01b800d2eee000c25881d705ee3b8c1b0885910a2214c3fd884711d600942f78139047a2e44047832d0496472c1d6872313ba26d49d789fb12ba1d22012c3cb006e008c001800d05ee3b8c18682b1002a075cbbb84b109ba08cc14281bb14da3c8c0fb86e305ee075c1b088550fda0cdc13582c303ae0bdc536845300de1ddc2e192e9102a081a011c3cb037617c41e580d4802b01ec1e5803706562464771400d801a17c403d83cb03760352006c3cb001a06ec01b807b082a17bc788400d801a137400a85ef00460094014833f0842073c0138bd3199e350a014c0150bde00a49d281d30aba1d9c31886390aaa230c4648257115e1f6c03c807f163609441d08bc5016e11943de83fd120a2f3a014c0150bde0f2c0dd82ef050201e40e780e90fb221dc1f383e5070a0e8453a40278a2e5aec31c833f17b100961218b2f241a2e3a011c00d0891005615c82ed047a02f403c81dd01d21f6c464833f08d5003600a82b9048e003200ac0230466005412380031c560bac41685ef001a0a045c7832d18f24d7407f8ec110b21d9c3ee93bd250a0152011c247000611bc0ed8280802b17bc01182470029008e3d083612792260442a82811a4620640314021a36e0a5c75440179ce212ca006d2410005000600084d1005d0006000800d09a2131c133400d8002000c0ef84d100fa0d1cc24818510b2232c4c6826f002e51ec13b40018006000400682d5125e14143d180752ede02dc1a18307028250a49038c4d061e002401b85a50666491491694f52f3217640b0870906a62adc068400d806e0d0c03a800c802f15040118171035e4f0a006cee3066659f42604001800600dc000834300120bac03a8ee280031564001834706de0b54503820510ae23cc026800302fe) (ReplayFast.packedGroup 6 0x137411981f103e60054015816b000e36bc24983070e06008400980250582271402f40139b5e1c0c38486af002d001e0b5828500020d9400182d5000a00540478307217a3f1cae886db084e0f241ae88590ff6001c0978020800f044c1b284dd0466001400a8041058200941a49641000e34cc0b18a4b03110006000816b14c2004a000c16b0052000400a82e9051a080a000c17f06ca0a14183802b008e13741198005003608fc10482c1062e06440f289c507f6000c6658001029900a602b8daf0e061c243578285002f0d9418386b1002d00860158082803707c400a802b20d60c6c1178034802f0d9426e80150692027cb07928b0555004e00a94e714160d9480884dd051e08cc0298058800b004c01083cb085200fc00d8005009e4d3400b401b805600fca94801300420f2c214801b050a4d3400b800f24e200c40fa401b8026012c01f8021079610a400a802b001200ec089801b005208cc1958043001e00f4360870f00aa1f0408040298096002401d802b0892356c0da932c803700ac022828f052a00a2009c04900ca10c41198301085200841e58285269a00ac15382a9007e49c4009880923ca013401982190bf2018c90f83310482006a030c02b00c10196214802107960124142934d00560a9c1548343065a0d140d991cb072608cc01f927103ea20248f2804d0a8e00cc10c806304120b5c21a89c9047e0d941b4837b0a3605e439e40638056042c82695631e710186524906b2ac60c6a024c03f12320024010842906ca06cc119804914c21c1438685ff0bf2016452180610c5e08fc1208c5b0b4a0b7c0884061948610a4004803f036608cc0248a6100b2005448c80210bf217fc38283650dd207c40f983cb00b60b4c1c581b7035e06fc09e886910ca0f0412287d311fe23543348061033205fc0f88429002a00ac173808d01661e1c51a8e4114a90186231834880bf00ac52496f320d615cc18d405d802a41d4147909880b700540158c37051e2c8a02cc01529ce3fec0a58a0b20220a3c0678f288093008401f804380560fea020c02b14925bcc83580cf063500fe1c8802180420a14024842900560ce426e8233004605ac007952924e207d440491e5243a00fa011c02b0102010c0208ee2804300ac0b58009009210a400a80230042013c007839503fe00f4360870f020221a43e9805500ea03b202ac015072a42241479070809f012c0f9802b2a52005c040826d0716000c26e885f05d608cc8f2805480430024025803b03e600aca9481bb002e020402784e70716217c8f28059048e12dc19e802080b306ec26e89970466015602a912e804705ac0048049002a00ac00681350d1e003c02280230ba24752025c02b044a13aa024c2d506ca000c024816b14c2012c02c8343054e0d142508d03093a149c09b405986ca012402581bb0dd229840b581b3046610a4004805d00b210a40d98233009205ac53081bb0dd2012c004805d06ca000c16a802f1d92215c4798859112221ec3d087050bba0054017844d0332016c0e3865e80bb0054a738ffb0296282c80880cf037a3ca2025c16b14c249c40159529036608cc214804b050a0a9c0fa807b101220448f288670ae20132025ca6102d606cc1b28015005600246be804b00b301844be95f48097005401583cc809306cc11984290056012c14282a70552472c05881f5101247940b58049269a00ca024c285036608cc015800d1dde0124ae4830123aa4a14524404b8366012c030891900b20d9400182d500ba00bc764885311d6216443d8015089a111c28283fd2bbe261c008802f0f420d2469980c325f2017ca3c97ab035a1a3c1c7964080bf2dac9b08ce680bb06cc02580610056271402cca43240e122c2448058809706cc1b282d5005605ac77789191cda000c0178ec910b2224443d8009002a113402d8199015e089c025405b869234cc008802f088e512c1fe80c317f62d949b08cd480b3002402bc01500560584113901880ab558c8424053814a3ca201dc0150512003c01d4051a0f6558c882404f802a0e54854404b802a00ac0258ea2808700ac11282231d8e4a14791401582d60052020c02b0102089c8979285210900e612085cf2f1e0cc400dc01b19a500ce015804d044e00e2010c02b036a08a46ad93e32c9a083200ac021054200545218015057a0d9426e802100660054010808f0082005401082a106ca137415d878f02061dfc015870d0fce06d432480430bfe3cf40664043802a0d9426e802102061dfc020870d0fce18c415d82a1036a177416a8003106e215c479878f078a1b7402180c5005d010e01586ea8083005415d804080670c742d2401580420a84081802b002a0db41948247067a0a946df88330b16160c25681b524b608a200ac021002a473c1e9858b0b0600cc02180050811010e01589e9045100ce015840509e9005626e800300420a8401580090206044c12e801500660f2c00282d705d636fcad08ee3106e0cd442a8839053200a411f824109721dd41f78565115639a403a82630d2a0842014c02b1dc654a401482f51d72037c53f4033802a137401082a1009e06ec6df95a10086123c199857d047e07ac3ba401580560fec01082a1002a123490386812b4200ac347800909ba000c089825d00c23bbc01787a1080608fc120877503960d8c42a883905e2))) (q (ReplayFast.packedGroup 3 0x1372002c001001a0712001c36509ba08cc0008009054e00ac8e582a9016207d440491e500c205ac01980030602475477793e68007002415382a90056472c05881f5101247941b284dd046600dc0194001850a00541b284dd0002001c0b58a61011e0c1c3828003004a0b040054003800e0004047870d0e0a0a141b283070bba137400182d5000a005400997770692005c0fb8c5b005a043403d83ab005e004401383f4802f0b4c0d7947880271c34382828506ca0c1c530816b09ba0d9c005862f047e032c0098c5a801700ac005801f2dd5004e19083570031002e119802b00b6002c02e80cf2dd5001e142800106ca) (q (ReplayFast.packedGroup 2 0x1d40a34003800605ac0078009003a08cc015952924e207d440491e5000e0004015804d044601447af40038002002400e8233004500060008009054e00ac8e582a902d649c40fa880923ca0d9426e823300060014003d3e700f653aa002c02b009a0864031400380060014000800906020a9c0b583650072) (ReplayFast.packedGroup 1 0x6000400a802b000e05ac0078135007a1c3c93881ff0d82015421d8004800f000401584f4800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38383 : (runProg 6 (evenMask 217) (s38383,get4 s38383 0) p38383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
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
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h20 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s38383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R Z7143 u118 118),(R u1 Z3 1)⟩,⟨(R u20 Z927 20),Z4478,(R u20 Z927 20),(R u20 Z927 20)⟩,⟨Z1875,Z5545,Z1875,Z1875⟩,⟨Z2690,Z6464,Z2690,Z2690⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3665,(R (R Z7429 u85 85) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1286,Z4636,Z1286,Z1286⟩,⟨Z2135,Z5711,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R Z6718 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,Z7648,(R u65 Z437 65)⟩,⟨Z1424,Z4862,Z1424,Z1424⟩,⟨Z2345,Z5803,Z2345,Z2345⟩,⟨Z3099,(R Z6851 u108 108),Z3099,Z3099⟩⟩,⟨⟨Z676,Z4172,(R Z7788 u108 108),Z676⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5168,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2526 113),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R Z7001 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3522,(R Z7297 u85 85),(R u65 Z28 65)⟩,⟨(R u20 Z980 20),Z4522,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1919,Z5565,Z1919,Z1919⟩,⟨Z2764,Z6548,Z2764,Z2764⟩⟩,⟨⟨Z249,Z3716,Z7569,Z249⟩,⟨(R u94 Z1320 94),Z4704,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5729,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R Z2991 u42 42),Z6740,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z495 106),Z3876,(R Z7678 u108 108),(R u106 Z495 106)⟩,⟨(R u94 Z1483 94),Z4901,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2376,Z5826,Z2376,Z2376⟩,⟨(R u63 Z3127 63),(R Z6879 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4334,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u15 Z728 15)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u49 Z2543 49),Z6148,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R Z7025 u70 70) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3577,Z7342,(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),Z4556,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1955,Z5589,Z1955,Z1955⟩,⟨(R u127 Z2837 127),Z6628,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3756,(R (R Z7598 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1375,Z4759,Z1375,Z1375⟩,⟨Z2241,Z5751,Z2241,Z2241⟩,⟨(R u63 Z3019 63),(R Z6784 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,Z7742,(R u79 Z557 79)⟩,⟨(R u94 Z1542 94),Z5112,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u106 Z2392 106),Z5870,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3182,(R Z6929 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z752 79),Z4386,(R (R Z7846 u108 108) u118 118),(R u79 Z752 79)⟩,⟨Z1812,Z5475,Z1812,Z1812⟩,⟨(R u49 Z2606 49),(R Z6288 u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3324,Z7065,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,Z7387,(R u65 Z127 65)⟩,⟨Z1239,Z4598,Z1239,Z1239⟩,⟨(R Z2027 u104 104),Z5647,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6651 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z374 u24 24)⟩,⟨(R u12 Z1400 12),Z4824,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2317,Z5776,Z2317,Z2317⟩,⟨(R u127 Z3061 127),Z6820,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z591 12),Z4042,(R Z7762 u108 108),(R u12 Z591 12)⟩,⟨(R Z1629 u30 30),Z5147,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2478 u40 40),(R (R Z6002 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),(R Z6973 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4426,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1840 u40 40),Z5517,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u20 Z2654 20),Z6412,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3413,Z7104,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u1 Z12 1)⟩,⟨Z960,Z4492,Z960,Z960⟩,⟨Z1896,Z5549,Z1896,Z1896⟩,⟨(R Z2698 u84 84),(R Z6474 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3680,(R Z7433 u85 85),(R (R Z192 u76 76) u84 84)⟩,⟨Z1291,Z4674,Z1291,Z1291⟩,⟨(R u106 Z2170 106),Z5715,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2956 113),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3858,(R (R Z7653 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R Z1442 u84 84),Z4867,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2351,Z5807,Z2351,Z2351⟩,⟨Z3110,(R Z6861 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R Z694 u30 30),Z4182,(R Z7794 u118 118),(R Z694 u30 30)⟩,⟨(R Z1734 u42 42),Z5183,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2530 113),(R (R Z6084 u70 70) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R Z7008 u70 70),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R Z7306 u85 85),(R u65 Z32 65)⟩,⟨(R u20 Z990 20),Z4535,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1924,Z5575,Z1924,Z1924⟩,⟨(R Z2776 u22 22),Z6568,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z260,Z3729,Z7575,Z260⟩,⟨(R u94 Z1327 94),Z4714,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2197,Z5739,Z2197,Z2197⟩,⟨(R u106 Z2997 106),(R Z6746 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z506 u76 76),Z3881,Z7682,(R Z506 u76 76)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5091,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u106 Z2380 106),Z5837,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3140 63),(R Z6888 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4348,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u15 Z738 15)⟩,⟨Z1782,Z5454,Z1782,Z1782⟩,⟨(R u49 Z2547 49),(R Z6164 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z7031 u70 70),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7358,Z88⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4572,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5603,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3761,Z7602,(R u79 Z328 79)⟩,⟨Z1387,Z4799,Z1387,Z1387⟩,⟨Z2250,Z5756,Z2250,Z2250⟩,⟨(R u63 Z3030 63),(R (R Z6791 u85 85) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u12 Z569 12),Z4010,(R Z7746 u118 118),(R u12 Z569 12)⟩,⟨(R u94 Z1549 94),Z5118,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5890,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3199 u30 30),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z757 79),Z4398,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,Z5495,Z1817,Z1817⟩,⟨(R u113 Z2621 113),(R Z6312 u85 85),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3345,(R Z7070 u85 85),Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7394,Z141⟩,⟨Z1248,Z4606,Z1248,Z1248⟩,⟨Z2095,Z5658,Z2095,Z2095⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3817,(R Z7621 u118 118),(R (R Z378 u24 24) u40 40)⟩,⟨(R u12 Z1404 12),Z4838,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2327,Z5780,Z2327,Z2327⟩,⟨Z3071,Z6826,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),Z4138,(R Z7766 u118 118),(R u15 Z622 15)⟩,⟨(R u94 Z1645 94),Z5152,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6012 u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R Z6978 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4434,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1847,Z5528,Z1847,Z1847⟩,⟨(R u20 Z2663 20),(R (R Z6424 u40 40) u104 104),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3432,(R Z7113 u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R (R Z7157 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z4508,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,Z5554,Z1905,Z1905⟩,⟨(R u49 Z2707 49),Z6489,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3686,(R Z7452 u85 85),(R u1 Z199 1)⟩,⟨Z1298,Z4682,Z1298,Z1298⟩,⟨(R u106 Z2180 106),Z5720,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2972,(R (R Z6729 u70 70) u118 118),Z2972,Z2972⟩⟩,⟨⟨Z455,Z3862,Z7663,Z455⟩,⟨Z1447,Z4874,Z1447,Z1447⟩,⟨Z2358,Z5811,Z2358,Z2358⟩,⟨Z3119,(R (R Z6866 u40 40) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u94 Z707 94),Z4314,(R (R (R Z7801 u40 40) u104 104) u118 118),(R u94 Z707 94)⟩,⟨(R u106 Z1749 106),Z5189,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2534 113),Z6108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R Z7014 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3559,(R Z7327 u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4540,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1932,Z5579,Z1932,Z1932⟩,⟨Z2806,(R Z6584 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z271 u22 22),Z3735,(R (R Z7590 u40 40) u104 104),(R Z271 u22 22)⟩,⟨Z1341,Z4722,Z1341,Z1341⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨(R u106 Z3005 106),Z6769,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3886,Z7686,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u94 Z1533 94),Z5102,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2384,Z5858,Z2384,Z2384⟩,⟨(R u127 Z3154 127),(R (R (R Z6894 u40 40) u70 70) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4358,(R (R Z7829 u40 40) u104 104),(R u79 Z744 79)⟩,⟨Z1789,Z5461,Z1789,Z1789⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6255,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3298 127),(R Z7035 u70 70),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R (R Z7363 u40 40) u104 104),(R u1 Z101 1)⟩,⟨(R u88 Z1218 88),Z4578,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z1998 u40 40),Z5607,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R (R Z6640 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3765,(R Z7607 u108 108),(R u79 Z341 79)⟩,⟨Z1392,Z4814,Z1392,Z1392⟩,⟨(R u12 Z2260 12),Z5760,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3037 63),Z6809,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u12 Z581 12),Z4018,(R (R Z7751 u40 40) u104 104),(R u12 Z581 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5138,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5959,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3210 94),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z761 15),Z4408,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,Z5503,Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R (R (R Z6323 u40 40) u85 85) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3378,(R Z7081 u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3647,(R Z7411 u85 85),(R u12 Z152 12)⟩,⟨Z1264,Z4614,Z1264,Z1264⟩,⟨(R Z2107 u42 42),Z5668,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6696 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3828,(R Z7630 u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z4851,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2331,Z5785,Z2331,Z2331⟩,⟨Z3086,Z6840,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z648 79),Z4152,Z7775,(R u79 Z648 79)⟩,⟨(R u88 Z1650 88),Z5156,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2509 49),Z6028,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6992 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u20 (R u18 Z878 18) 20),Z4456,(R u20 (R u18 Z878 18) 20),(R u20 (R u18 Z878 18) 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5534,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u20 Z2667 20),Z6436,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3439,Z7128,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,Z7171,(R u65 Z24 65)⟩,⟨(R u20 (R u18 Z973 18) 20),Z4516,(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1912,Z5558,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3701,(R (R (R Z7473 u40 40) u85 85) u104 104),(R u1 Z213 1)⟩,⟨(R Z1311 u30 30),Z4692,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R u106 Z2184 106) u108 108),Z5724,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2987,Z6735,Z2987,Z2987⟩⟩,⟨⟨(R u12 Z470 12),Z3868,(R (R Z7669 u40 40) u104 104),(R u12 Z470 12)⟩,⟨(R Z1470 u30 30),Z4894,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2368,Z5815,Z2368,Z2368⟩,⟨(R Z3123 u108 108),(R Z6874 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u94 Z716 94),Z4322,(R Z7811 u108 108),(R u94 Z716 94)⟩,⟨(R u106 Z1755 106),Z5420,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2539 113),Z6140,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7333,(R u1 Z42 1)⟩,⟨(R Z1151 u24 24),Z4548,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1942,Z5583,Z1942,Z1942⟩,⟨(R u63 Z2815 63),(R (R Z6602 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3741,Z7594,(R u15 Z302 15)⟩,⟨Z1366,Z4732,Z1366,Z1366⟩,⟨(R Z2236 u108 108),Z5747,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3010 106),(R Z6777 u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3990,(R Z7736 u108 108),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5107,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2388,Z5864,Z2388,Z2388⟩,⟨(R u127 Z3165 127),(R Z6922 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4370,(R (R Z7835 u108 108) u118 118),(R u79 Z748 79)⟩,⟨Z1799,Z5469,Z1799,Z1799⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6268 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R (R Z7379 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u88 Z1228 88),Z4584,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2015,Z5616,Z2015,Z2015⟩,⟨(R Z2881 u24 24),(R (R (R Z6646 u40 40) u104 104) u118 118),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z349,Z3773,(R (R Z7612 u40 40) u104 104),Z349⟩,⟨(R u20 Z1396 20),Z4820,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2295,Z5765,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6815,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u12 Z587 12),Z4034,(R Z7757 u118 118),(R u12 Z587 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5143,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z5982,Z2454,Z2454⟩,⟨(R u94 Z3219 94),(R Z6968 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4416,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1832,Z5508,Z1832,Z1832⟩,⟨(R u113 Z2636 113),(R Z6346 u85 85),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3394,Z7099,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3656,(R Z7422 u85 85),(R u20 Z160 20)⟩,⟨Z1274,Z4626,Z1274,Z1274⟩,⟨(R u106 Z2113 106),Z5703,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2932 49),(R Z6710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3832,Z7644,(R u1 Z415 1)⟩,⟨(R u20 Z1412 20),Z4856,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2341,Z5790,Z2341,Z2341⟩,⟨Z3094,Z6845,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),Z4158,(R (R Z7779 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5161,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6052 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3253 127),(R Z6997 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u20 Z922 20),Z4466,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5539,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2681,Z6448,Z2681,Z2681⟩,⟨Z3455,Z7134,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R Z7147 u108 108),(R u1 Z4 1)⟩,⟨Z936,Z4480,Z936,Z936⟩,⟨Z1885,Z5546,Z1885,Z1885⟩,⟨(R Z2695 u84 84),(R (R Z6466 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z189 u76 76),Z3666,(R Z7430 u85 85),(R Z189 u76 76)⟩,⟨Z1287,Z4638,Z1287,Z1287⟩,⟨(R u106 Z2167 106),Z5712,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2952 113),(R Z6719 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,Z7649,(R u65 Z440 65)⟩,⟨Z1427,Z4863,Z1427,Z1427⟩,⟨Z2347,Z5804,Z2347,Z2347⟩,⟨Z3101,(R Z6854 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z682,Z4174,(R (R Z7789 u108 108) u118 118),Z682⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2527 113),(R (R (R Z6075 u40 40) u70 70) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3524,(R (R (R Z7300 u40 40) u85 85) u104 104),(R u65 Z29 65)⟩,⟨(R u20 (R u18 Z984 18) 20),Z4524,(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1920,Z5572,Z1920,Z1920⟩,⟨Z2767,(R Z6552 u108 108),Z2767,Z2767⟩⟩,⟨⟨Z251,Z3719,Z7570,Z251⟩,⟨(R u94 Z1321 94),Z4708,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z2992,(R (R Z6741 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z503 106),Z3878,(R Z7679 u108 108),(R u106 Z503 106)⟩,⟨Z1492,Z4902,Z1492,Z1492⟩,⟨Z2377,Z5833,Z2377,Z2377⟩,⟨(R u63 Z3128 63),(R Z6881 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4336,(R (R Z7822 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1770,Z5427,Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z6152 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R (R Z7028 u70 70) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R (R Z7355 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u88 Z1165 88),Z4560,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5598,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3758,Z7599,(R u15 Z317 15)⟩,⟨Z1376,Z4764,Z1376,Z1376⟩,⟨Z2247,Z5752,Z2247,Z2247⟩,⟨(R u63 Z3023 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4006,(R Z7743 u108 108),(R Z562 u76 76)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5113,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u106 Z2393 106),Z5871,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3188,(R (R Z6930 u70 70) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z753 79),Z4387,(R (R Z7848 u108 108) u118 118),(R u79 Z753 79)⟩,⟨Z1813,Z5477,Z1813,Z1813⟩,⟨(R u49 Z2607 49),Z6292,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3325,(R Z7066 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7389 u108 108),(R u65 Z128 65)⟩,⟨Z1241,Z4600,Z1241,Z1241⟩,⟨(R Z2028 u104 104),Z5653,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u88 Z2892 88),(R (R Z6652 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3813,(R (R Z7617 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1401,Z4825,Z1401,Z1401⟩,⟨Z2318,Z5777,Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R (R Z6822 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,Z4046,Z7763,Z618⟩,⟨(R (R Z1630 u24 24) u30 30),Z5148,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2479 u40 40),(R (R Z6004 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6974 u70 70),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4428,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1841 u40 40),Z5518,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u20 Z2656 20),Z6416,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3417,(R Z7105 u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3489,(R (R Z7154 u40 40) u104 104),(R u1 Z16 1)⟩,⟨Z961,Z4498,Z961,Z961⟩,⟨Z1899,Z5550,Z1899,Z1899⟩,⟨(R Z2699 u84 84),(R Z6476 u108 108),(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3682,(R (R (R Z7446 u40 40) u85 85) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1292,Z4676,Z1292,Z1292⟩,⟨(R u106 Z2171 106),Z5716,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2958 113),(R (R Z6726 u70 70) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3859,Z7657,(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z4870,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2352,Z5808,Z2352,Z2352⟩,⟨Z3112,(R (R Z6863 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z695 u30 30),Z4184,(R Z7796 u118 118),(R Z695 u30 30)⟩,⟨Z1735,Z5186,Z1735,Z1735⟩,⟨(R u113 Z2531 113),(R Z6090 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,Z7322,(R u65 Z34 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4536,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1929,Z5576,Z1929,Z1929⟩,⟨(R Z2777 u22 22),(R (R Z6574 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z262,Z3730,(R Z7576 u118 118),Z262⟩,⟨Z1330,Z4716,Z1330,Z1330⟩,⟨Z2210,Z5740,Z2210,Z2210⟩,⟨(R u106 Z3001 106),Z6747,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z512,Z3882,(R Z7683 u118 118),Z512⟩,⟨(R u94 Z1529 94),Z5093,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u106 Z2381 106),Z5853,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3151 127),(R Z6889 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4350,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u15 Z741 15)⟩,⟨Z1785,Z5455,Z1785,Z1785⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6168,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3295 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3595,Z7359,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4574,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5604,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2849 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3762,Z7604,(R u79 Z331 79)⟩,⟨Z1388,Z4802,Z1388,Z1388⟩,⟨(R u12 Z2251 12),Z5757,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3031 63),(R Z6792 u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u12 Z578 12),Z4012,(R (R Z7748 u40 40) u104 104),(R u12 Z578 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5123,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5902,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u30 30),(R Z6959 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z758,Z4400,Z758,Z758⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u113 Z2622 113),(R Z6316 u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R (R Z7075 u40 40) u85 85) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3642,(R Z7395 u118 118),(R u12 Z146 12)⟩,⟨(R Z1259 u17 17),Z4608,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2096,Z5659,Z2096,Z2096⟩,⟨(R u49 Z2914 49),(R Z6676 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3823,Z7622,(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),Z4839,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2328,Z5782,Z2328,Z2328⟩,⟨Z3074,(R Z6827 u118 118),Z3074,Z3074⟩⟩,⟨⟨(R u15 Z634 15),Z4140,Z7767,(R u15 Z634 15)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5153,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2503 u108 108),Z6016,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),(R Z6979 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4436,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1848,Z5529,Z1848,Z1848⟩,⟨Z2664,Z6428,Z2664,Z2664⟩,⟨Z3433,Z7115,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R (R Z7165 u108 108) u118 118),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z4510,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1906,Z5555,Z1906,Z1906⟩,⟨(R u49 Z2718 49),Z6492,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,(R (R (R Z7461 u40 40) u85 85) u104 104),(R u1 Z200 1)⟩,⟨(R u18 Z1302 18),Z4684,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u106 Z2181 106),Z5721,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2976,(R Z6730 u70 70),Z2976,Z2976⟩⟩,⟨⟨Z459,Z3863,(R Z7665 u118 118),Z459⟩,⟨Z1464,Z4875,Z1464,Z1464⟩,⟨Z2362,Z5812,Z2362,Z2362⟩,⟨(R Z3120 u108 108),(R (R (R Z6867 u40 40) u104 104) u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u94 Z709 94),Z4315,(R Z7806 u118 118),(R u94 Z709 94)⟩,⟨Z1751,Z5190,Z1751,Z1751⟩,⟨(R u113 Z2536 113),Z6118,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,Z7328,(R u1 Z39 1)⟩,⟨Z1129,Z4542,Z1129,Z1129⟩,⟨Z1933,Z5580,Z1933,Z1933⟩,⟨(R u63 Z2808 63),Z6588,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3737,Z7591,(R Z272 u22 22)⟩,⟨Z1343,Z4724,Z1343,Z1343⟩,⟨Z2229,Z5744,Z2229,Z2229⟩,⟨Z3006,(R (R Z6772 u40 40) u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3915,(R Z7687 u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5104,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u106 Z2385 106),Z5859,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3162 127),(R (R Z6896 u70 70) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4362,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u79 Z745 79)⟩,⟨Z1796,Z5462,Z1796,Z1796⟩,⟨(R u113 Z2569 113),Z6256,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),(R (R Z7036 u70 70) u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7376,(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4579,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2001 u40 40),Z5608,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z6642 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3767,Z7608,(R u79 Z343 79)⟩,⟨Z1393,Z4815,Z1393,Z1393⟩,⟨(R u12 Z2261 12),Z5762,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3042,(R (R Z6811 u40 40) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z583 12),Z4026,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u12 Z583 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5139,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5960,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6965 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z762 15),Z4411,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1826,Z5504,Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3380,Z7095,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3649,(R Z7413 u85 85),(R u20 Z153 20)⟩,⟨Z1265,Z4616,Z1265,Z1265⟩,⟨(R Z2108 u42 42),Z5669,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),Z6700,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3829,Z7631,Z406⟩,⟨(R u20 Z1409 20),Z4853,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2338,Z5786,Z2338,Z2338⟩,⟨Z3087,(R (R Z6841 u40 40) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z656 79),Z4154,(R (R Z7776 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1659,Z5157,Z1659,Z1659⟩,⟨(R u49 Z2510 49),(R Z6030 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R Z6993 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u20 (R u18 Z879 18) 20),Z4458,(R u20 (R u18 Z879 18) 20),(R u20 (R u18 Z879 18) 20)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5536,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2668,Z6438,Z2668,Z2668⟩,⟨Z3451,(R (R Z7130 u40 40) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R Z7172 u118 118),(R u65 Z25 65)⟩,⟨(R u20 (R u18 Z974 18) 20),Z4518,(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨Z1913,Z5560,Z1913,Z1913⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6542 u40 40) u104 104),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z3703,(R (R Z7480 u85 85) u108 108),(R u65 Z233 65)⟩,⟨(R u94 Z1315 94),Z4694,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5726,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z2988 u42 42),Z6736,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u12 Z471 12),Z3873,(R (R Z7670 u40 40) u104 104),(R u12 Z471 12)⟩,⟨(R Z1471 u30 30),Z4895,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2369 u42 42),Z5816,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3124,(R Z6875 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z719 u70 70),Z4326,(R Z7813 u118 118),(R Z719 u70 70)⟩,⟨(R u106 Z1756 106),Z5421,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2540 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3572,(R (R Z7336 u40 40) u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1153 u24 24),Z4550,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1943,Z5584,Z1943,Z1943⟩,⟨(R u63 Z2824 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3742,(R Z7595 u118 118),(R u15 Z305 15)⟩,⟨Z1369,Z4754,Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z5748,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3011 106),Z6778,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z551 79),Z3994,(R Z7739 u118 118),(R u79 Z551 79)⟩,⟨(R u94 Z1539 94),Z5109,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2389,Z5865,Z2389,Z2389⟩,⟨(R u127 Z3166 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4378,(R Z7842 u118 118),(R u79 Z749 79)⟩,⟨Z1800,Z5470,Z1800,Z1800⟩,⟨Z2594,Z6272,Z2594,Z2594⟩,⟨Z3320,Z7058,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,(R (R Z7380 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4588,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2019,Z5621,Z2019,Z2019⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z353,Z3774,(R (R (R Z7613 u40 40) u104 104) u108 108),Z353⟩,⟨(R u12 Z1397 12),Z4821,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2300,Z5767,Z2300,Z2300⟩,⟨(R u127 Z3051 127),(R Z6816 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z588 12),Z4036,(R Z7759 u108 108),(R u12 Z588 12)⟩,⟨Z1606,Z5144,Z1606,Z1606⟩,⟨(R Z2475 u40 40),Z5984,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u94 Z3222 94),(R (R Z6969 u70 70) u118 118),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z766 15),Z4418,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1833,Z5510,Z1833,Z1833⟩,⟨Z2645,(R Z6348 u85 85),Z2645,Z2645⟩,⟨Z3395,(R (R Z7100 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3658,(R Z7424 u85 85),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1282,Z4628,Z1282,Z1282⟩,⟨(R u106 Z2115 106),Z5705,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2940 113),(R Z6712 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,(R (R Z7645 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R u12 Z1413 12),Z4857,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2342,Z5792,Z2342,Z2342⟩,⟨Z3095,(R Z6846 u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),Z4166,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5162,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2521 49),(R Z6056 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3254 127),(R Z6998 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u20 Z924 20),Z4468,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5540,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2684,Z6456,Z2684,Z2684⟩,⟨Z3456,Z7136,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R Z7150 u118 118),(R u1 Z5 1)⟩,⟨Z937,Z4482,Z937,Z937⟩,⟨Z1886,Z5547,Z1886,Z1886⟩,⟨(R Z2696 u84 84),(R (R Z6468 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R Z190 u84 84),Z3668,(R Z7431 u85 85),(R Z190 u84 84)⟩,⟨Z1288,Z4644,Z1288,Z1288⟩,⟨(R u106 Z2168 106),Z5713,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2953 113),(R Z6721 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3854,(R Z7650 u118 118),(R u65 Z441 65)⟩,⟨Z1433,Z4865,Z1433,Z1433⟩,⟨Z2348,Z5805,Z2348,Z2348⟩,⟨Z3106,Z6855,Z3106,Z3106⟩⟩,⟨⟨Z689,Z4176,(R Z7790 u108 108),Z689⟩,⟨Z1712,Z5178,Z1712,Z1712⟩,⟨(R u113 Z2528 113),(R (R (R Z6076 u40 40) u70 70) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R Z7006 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7303 u85 85),(R u65 Z30 65)⟩,⟨(R u20 (R u18 Z985 18) 20),Z4530,(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1922,Z5573,Z1922,Z1922⟩,⟨Z2774,Z6556,Z2774,Z2774⟩⟩,⟨⟨Z256,Z3721,(R (R Z7571 u40 40) u104 104),Z256⟩,⟨Z1324,Z4710,Z1324,Z1324⟩,⟨Z2191,Z5731,Z2191,Z2191⟩,⟨(R u106 Z2994 106),(R Z6743 u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3879,(R (R Z7680 u108 108) u118 118),(R u106 Z504 106)⟩,⟨(R Z1499 u85 85),Z4903,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2378,Z5834,Z2378,Z2378⟩,⟨(R u63 Z3136 63),Z6882,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4338,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u15 Z732 15)⟩,⟨Z1771,Z5429,Z1771,Z1771⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6156,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7356,(R u65 Z70 65)⟩,⟨(R Z1181 u85 85),Z4566,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5599,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3759,(R Z7600 u108 108),(R u15 Z318 15)⟩,⟨Z1381,Z4765,Z1381,Z1381⟩,⟨Z2248,Z5753,Z2248,Z2248⟩,⟨(R u63 Z3024 63),(R (R Z6788 u85 85) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4007,Z7744,(R u12 Z567 12)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5114,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨Z2398,Z5872,Z2398,Z2398⟩,⟨Z3194,(R Z6931 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z754 79),Z4388,(R Z7849 u118 118),(R u79 Z754 79)⟩,⟨Z1814,Z5479,Z1814,Z1814⟩,⟨(R u49 Z2608 49),(R Z6300 u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3326,Z7067,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7390 u108 108) u118 118),(R u65 Z129 65)⟩,⟨Z1242,Z4602,Z1242,Z1242⟩,⟨Z2029,Z5654,Z2029,Z2029⟩,⟨(R u88 Z2903 88),Z6660,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3814,(R Z7618 u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 (R u12 Z1402 12) 20),Z4827,(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2319,Z5778,Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z6824 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4130,(R Z7764 u118 118),(R u15 Z619 15)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5149,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2496,Z6008,Z2496,Z2496⟩,⟨(R u63 Z3237 63),(R (R (R Z6975 u40 40) u70 70) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4430,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1843 u40 40),Z5519,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2658,(R (R Z6422 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3418,Z7108,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3491,(R (R Z7155 u40 40) u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R Z964 u84 84),Z4500,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1900,Z5551,Z1900,Z1900⟩,⟨Z2700,Z6482,Z2700,Z2700⟩⟩,⟨⟨Z194,Z3683,(R Z7447 u85 85),Z194⟩,⟨(R u18 Z1296 18),Z4678,(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u106 Z2172 106),Z5717,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2961,(R Z6727 u70 70),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R (R Z7660 u40 40) u104 104),(R u65 Z450 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z4872,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2356,Z5809,Z2356,Z2356⟩,⟨Z3115,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u94 Z703 94),Z4186,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u94 Z703 94)⟩,⟨(R Z1736 u42 42),Z5187,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2532 113),(R Z6098 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R Z7010 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R (R Z7325 u40 40) u104 104),Z35⟩,⟨(R (R Z1044 u17 17) u22 22),Z4538,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1930,Z5577,Z1930,Z1930⟩,⟨(R Z2778 u22 22),(R (R Z6576 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z269,Z3732,Z7588,Z269⟩,⟨(R u94 Z1333 94),Z4718,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2211,Z5741,Z2211,Z2211⟩,⟨Z3002,(R Z6764 u85 85),Z3002,Z3002⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z3884,Z7684,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5098,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2382,Z5855,Z2382,Z2382⟩,⟨(R u127 Z3152 127),(R Z6891 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4354,(R (R Z7827 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1786,Z5459,Z1786,Z1786⟩,⟨(R u49 Z2549 49),Z6244,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),(R Z7033 u70 70),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R Z7360 u118 118),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z4575,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5605,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3763,(R (R Z7605 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1389,Z4811,Z1389,Z1389⟩,⟨(R u12 Z2252 12),Z5758,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3035 63),Z6806,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4014,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u12 Z579 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5127,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5957,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u30 30),(R Z6961 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4404,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨(R u113 Z2623 113),(R Z6320 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,(R (R Z7077 u85 85) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3644,Z7396,(R u20 Z147 20)⟩,⟨(R Z1260 u17 17),Z4610,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2104 u42 42),Z5661,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2917 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3826,(R (R Z7625 u108 108) u118 118),(R u88 Z385 88)⟩,⟨(R u12 Z1406 12),Z4849,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2329,Z5783,Z2329,Z2329⟩,⟨Z3079,Z6828,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z645 79),Z4146,(R Z7768 u118 118),(R u79 Z645 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5154,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2504 u104 104),Z6018,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4452,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1854,Z5532,Z1854,Z1854⟩,⟨(R u20 Z2665 20),(R Z6432 u108 108),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3434,(R Z7116 u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z7166 u108 108),(R u65 Z22 65)⟩,⟨Z969,Z4514,Z969,Z969⟩,⟨Z1907,Z5556,Z1907,Z1907⟩,⟨(R u49 Z2719 49),Z6536,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3697,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R u1 Z201 1)⟩,⟨(R u18 Z1303 18),Z4688,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u106 Z2182 106),Z5722,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2978,Z6732,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z460 12),Z3864,(R (R Z7667 u40 40) u104 104),(R u12 Z460 12)⟩,⟨Z1465,Z4890,Z1465,Z1465⟩,⟨Z2363,Z5813,Z2363,Z2363⟩,⟨(R Z3121 u108 108),(R (R Z6868 u40 40) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z710,Z4318,Z7807,Z710⟩,⟨(R u106 Z1752 106),Z5192,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2537 113),Z6120,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R Z7330 u118 118),(R u1 Z40 1)⟩,⟨Z1141,Z4544,Z1141,Z1141⟩,⟨Z1934,Z5581,Z1934,Z1934⟩,⟨(R u63 Z2811 63),(R Z6596 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3738,(R Z7592 u108 108),(R Z273 u22 22)⟩,⟨Z1363,Z4726,Z1363,Z1363⟩,⟨Z2230,Z5745,Z2230,Z2230⟩,⟨(R u106 Z3007 106),(R Z6774 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3923,Z7733,(R u15 Z530 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5105,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u106 Z2386 106),Z5860,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3163 127),(R Z6919 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4364,(R (R Z7831 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1797,Z5463,Z1797,Z1797⟩,⟨(R u113 Z2570 113),Z6260,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3316,(R Z7053 u85 85),Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z113,Z3616,(R (R Z7377 u40 40) u104 104),Z113⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4580,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2002 u40 40),Z5611,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z6643 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z344 79),Z3769,Z7609,(R u79 Z344 79)⟩,⟨Z1394,Z4816,Z1394,Z1394⟩,⟨(R u12 Z2262 12),Z5763,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3045 127),Z6812,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u12 Z585 12),Z4028,(R (R Z7753 u40 40) u104 104),(R u12 Z585 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5140,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5968,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R (R Z6966 u70 70) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4414,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1827,Z5505,Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R Z6336 u85 85),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3392,Z7097,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3653,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1271,Z4618,Z1271,Z1271⟩,⟨(R u106 Z2110 106),Z5676,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2929 49),(R Z6702 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,(R Z7632 u118 118),(R u1 Z408 1)⟩,⟨(R u12 Z1410 12),Z4854,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2339,Z5787,Z2339,Z2339⟩,⟨Z3091,(R Z6843 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4155,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5159,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2511 49),(R Z6040 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z4460,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1867 u104 104),Z5537,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2678,(R Z6442 u118 118),Z2678,Z2678⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7294 u85 85),(R u65 Z26 65)⟩,⟨(R u20 Z978 20),Z4519,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1917,Z5561,Z1917,Z1917⟩,⟨Z2755,(R (R Z6543 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3704,(R (R Z7482 u85 85) u108 108),(R u65 Z238 65)⟩,⟨Z1317,Z4696,Z1317,Z1317⟩,⟨(R (R u106 Z2186 106) u108 108),Z5727,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R Z2989 u42 42),Z6738,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z3874,(R (R (R Z7671 u40 40) u104 104) u118 118),(R Z484 u42 42)⟩,⟨(R u94 Z1479 94),Z4899,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2370 u42 42),Z5824,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3125 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4330,(R (R Z7819 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R u106 Z1758 106),Z5422,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2541,(R (R Z6143 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R Z7338 u108 108),(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),Z4551,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1944,Z5585,Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6616,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3745,Z7596,(R u15 Z308 15)⟩,⟨Z1370,Z4757,Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z5749,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3013,(R Z6781 u85 85),Z3013,Z3013⟩⟩,⟨⟨(R u79 Z555 79),Z3998,Z7740,(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5110,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2390,Z5866,Z2390,Z2390⟩,⟨Z3175,(R (R Z6927 u70 70) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z750 79),Z4379,(R Z7843 u108 108),(R u79 Z750 79)⟩,⟨Z1808,Z5472,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6276 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3321,(R (R Z7061 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z118 65)⟩,⟨Z1235,Z4590,Z1235,Z1235⟩,⟨(R Z2024 u104 104),Z5623,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z354,Z3793,(R (R Z7614 u40 40) u104 104),Z354⟩,⟨Z1398,Z4822,Z1398,Z1398⟩,⟨Z2312,Z5774,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z589 12),Z4038,(R Z7760 u108 108),(R u12 Z589 12)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5145,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2476 u40 40),Z5992,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3224 u118 118),(R Z6970 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),Z4420,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,Z5512,Z1834,Z1834⟩,⟨Z2647,Z6402,Z2647,Z2647⟩,⟨Z3397,Z7101,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z174,Z3660,(R Z7425 u85 85),Z174⟩,⟨Z1283,Z4630,Z1283,Z1283⟩,⟨(R u106 Z2116 106),Z5708,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2943 113),(R Z6713 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3845,Z7646,(R u1 Z426 1)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z4858,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2343,Z5794,Z2343,Z2343⟩,⟨Z3096,Z6847,Z3096,Z3096⟩⟩,⟨⟨Z669,Z4168,(R (R Z7781 u40 40) u104 104),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5163,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6064 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3255 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u20 Z925 20),Z4470,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1871,Z5541,Z1871,Z1871⟩,⟨Z2685,Z6458,Z2685,Z2685⟩,⟨Z3458,(R (R Z7138 u40 40) u104 104),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R (R Z7152 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z943 u17 17),Z4490,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1894,Z5548,Z1894,Z1894⟩,⟨(R Z2697 u84 84),Z6472,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3672,(R (R Z7432 u85 85) u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R u18 Z1290 18),Z4646,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u106 Z2169 106),Z5714,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2955 113),(R Z6723 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3855,Z7651,(R u65 Z446 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z4866,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2350,Z5806,Z2350,Z2350⟩,⟨Z3108,(R Z6858 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z692 u30 30),Z4178,Z7793,(R Z692 u30 30)⟩,⟨(R Z1733 u42 42),Z5179,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2529 113),(R Z6080 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3536,(R Z7304 u85 85),(R u65 Z31 65)⟩,⟨(R u20 (R u18 Z986 18) 20),Z4534,(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1923,Z5574,Z1923,Z1923⟩,⟨(R Z2775 u22 22),(R Z6564 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z258,Z3722,(R Z7573 u108 108),Z258⟩,⟨(R u94 Z1326 94),Z4712,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2192,Z5738,Z2192,Z2192⟩,⟨Z2995,Z6745,Z2995,Z2995⟩⟩,⟨⟨(R u106 Z505 106),Z3880,(R Z7681 u108 108),(R u106 Z505 106)⟩,⟨(R u94 Z1527 94),Z5088,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u106 Z2379 106),Z5835,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3138 63),(R Z6885 u70 70),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4346,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u15 Z735 15)⟩,⟨Z1773,Z5430,Z1773,Z1773⟩,⟨(R u49 Z2546 49),Z6158,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3589,(R Z7357 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4568,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5602,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3760,Z7601,(R u15 Z320 15)⟩,⟨Z1382,Z4766,Z1382,Z1382⟩,⟨(R u12 Z2249 12),Z5755,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3025 63),(R Z6790 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u12 Z568 12),Z4008,Z7745,(R u12 Z568 12)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5116,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨Z2401,Z5874,Z2401,Z2401⟩,⟨Z3198,(R (R Z6934 u70 70) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z755 79),Z4390,(R Z7852 u118 118),(R u79 Z755 79)⟩,⟨Z1815,Z5486,Z1815,Z1815⟩,⟨(R u49 Z2610 49),(R Z6302 u85 85),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,(R Z7069 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7391 u108 108),(R u65 Z130 65)⟩,⟨Z1247,Z4604,Z1247,Z1247⟩,⟨Z2083,Z5657,Z2083,Z2083⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6668 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3816,Z7620,(R (R Z377 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),Z4828,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2326,Z5779,Z2326,Z2326⟩,⟨Z3068,Z6825,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),Z4136,Z7765,(R u15 Z621 15)⟩,⟨(R u94 Z1644 94),Z5151,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6009 u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4432,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1844 u40 40),Z5521,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u20 Z2660 20),(R (R Z6423 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3420,(R (R Z7111 u40 40) u104 104),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R (R (R Z7156 u40 40) u104 104) u118 118),(R u65 Z19 65)⟩,⟨(R Z965 u84 84),Z4506,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1901,Z5553,Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R Z6486 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,(R Z7450 u85 85),(R u1 Z195 1)⟩,⟨(R u18 Z1297 18),Z4680,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u106 Z2179 106),Z5719,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2965,(R Z6728 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R Z7662 u108 108),(R u65 Z452 65)⟩,⟨(R (R Z1446 u76 76) u84 84),Z4873,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2357,Z5810,Z2357,Z2357⟩,⟨(R Z3118 u108 108),(R (R Z6865 u40 40) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z704,Z4188,(R (R Z7800 u40 40) u104 104),Z704⟩,⟨(R Z1737 u42 42),Z5188,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2533 113),(R Z6100 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R Z7012 u70 70),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,Z7326,(R u1 Z36 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4539,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1931,Z5578,Z1931,Z1931⟩,⟨(R Z2779 u22 22),Z6580,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3733,Z7589,(R Z270 u22 22)⟩,⟨(R Z1338 u82 82),Z4720,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨(R u106 Z3003 106),Z6767,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z3885,(R Z7685 u118 118),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u94 Z1532 94),Z5100,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2383,Z5857,Z2383,Z2383⟩,⟨(R u127 Z3153 127),(R Z6893 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4356,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z743 79)⟩,⟨Z1788,Z5460,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6248,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3297 127),(R (R Z7034 u70 70) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7361,(R u1 Z100 1)⟩,⟨(R u88 Z1217 88),Z4576,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z1977,Z5606,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3764,Z7606,(R u79 Z340 79)⟩,⟨Z1390,Z4813,Z1390,Z1390⟩,⟨Z2259,Z5759,Z2259,Z2259⟩,⟨(R u63 Z3036 63),Z6808,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u12 Z580 12),Z4016,(R (R Z7750 u40 40) u104 104),(R u12 Z580 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5129,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5958,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u30 30),(R Z6962 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z760 15),Z4406,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨(R u113 Z2624 113),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3376,(R Z7079 u85 85),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z148,Z3645,(R Z7397 u118 118),Z148⟩,⟨(R Z1261 u17 17),Z4612,(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2105 u42 42),Z5662,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6688 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),Z3827,(R Z7626 u108 108),(R u88 Z396 88)⟩,⟨Z1407,Z4850,Z1407,Z1407⟩,⟨Z2330,Z5784,Z2330,Z2330⟩,⟨Z3085,Z6839,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4148,(R Z7774 u118 118),(R u79 Z646 79)⟩,⟨(R u88 Z1649 88),Z5155,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6024 u118 118),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3248 127),(R Z6981 u70 70),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4454,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,Z5533,Z1860,Z1860⟩,⟨(R u20 Z2666 20),Z6434,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3437,Z7117,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R Z7170 u118 118),(R u65 Z23 65)⟩,⟨(R u20 (R u18 Z972 18) 20),Z4515,(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1911,Z5557,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6540,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3699,(R (R (R Z7471 u40 40) u85 85) u104 104),(R u1 Z206 1)⟩,⟨(R u18 Z1308 18),Z4690,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5723,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z2986 u42 42),(R Z6733 u85 85),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z465,Z3866,(R (R (R Z7668 u40 40) u104 104) u108 108),Z465⟩,⟨(R Z1468 u30 30),Z4892,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2364,Z5814,Z2364,Z2364⟩,⟨(R Z3122 u108 108),(R Z6869 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u94 Z713 94),Z4320,(R (R Z7810 u108 108) u118 118),(R u94 Z713 94)⟩,⟨(R u106 Z1753 106),Z5419,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3564,Z7331,(R u18 (R u1 Z41 1) 18)⟩,⟨Z1142,Z4546,Z1142,Z1142⟩,⟨Z1941,Z5582,Z1941,Z1941⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z300,Z3739,Z7593,Z300⟩,⟨Z1364,Z4730,Z1364,Z1364⟩,⟨Z2231,Z5746,Z2231,Z2231⟩,⟨(R u106 Z3008 106),Z6776,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),Z3978,(R (R Z7734 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u94 Z1536 94),Z5106,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u106 Z2387 106),Z5863,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3164 127),(R Z6920 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4366,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u79 Z747 79)⟩,⟨Z1798,Z5464,Z1798,Z1798⟩,⟨(R u113 Z2575 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,Z7055,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4582,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2003,Z5613,Z2003,Z2003⟩,⟨Z2870,(R (R Z6644 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z346 79),Z3771,Z7611,(R u79 Z346 79)⟩,⟨Z1395,Z4817,Z1395,Z1395⟩,⟨(R Z2263 u42 42),Z5764,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3049 127),(R Z6813 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4030,(R Z7754 u108 108),(R u12 Z586 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5142,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5980,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3216 94),(R Z6967 u70 70),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4415,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1828,Z5506,Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3393,Z7098,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3654,(R Z7420 u85 85),(R u12 Z159 12)⟩,⟨Z1273,Z4620,Z1273,Z1273⟩,⟨(R u106 Z2112 106),Z5678,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2930 49),Z6706,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3831,Z7643,(R u1 Z414 1)⟩,⟨(R u20 (R u12 Z1411 12) 20),Z4855,(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2340,Z5788,Z2340,Z2340⟩,⟨Z3093,Z6844,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),Z4156,(R (R Z7778 u40 40) u104 104),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),(R Z6050 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3252 127),(R Z6995 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z917,Z4464,Z917,Z917⟩,⟨(R Z1868 u108 108),Z5538,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2679,(R Z6444 u118 118),Z2679,Z2679⟩,⟨Z3454,(R Z7132 u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z7295 u85 85),(R u65 Z27 65)⟩,⟨(R u20 Z979 20),Z4520,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1918,Z5564,Z1918,Z1918⟩,⟨Z2761,(R (R Z6544 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3706,Z7568,(R (R Z244 u70 70) u85 85)⟩,⟨Z1318,Z4698,Z1318,Z1318⟩,⟨(R u106 Z2187 106),Z5728,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2990 u42 42),Z6739,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),Z3875,(R (R Z7672 u40 40) u104 104),(R u106 Z492 106)⟩,⟨(R u94 Z1480 94),Z4900,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u106 Z2375 106),Z5825,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3126 63),(R Z6877 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4332,(R (R Z7820 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1761,Z5423,Z1761,Z1761⟩,⟨(R u49 Z2542 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z7024 u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3575,(R Z7341 u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u88 Z1161 88),Z4552,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1948 u40 40),Z5586,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6624 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3746,Z7597,(R u15 Z309 15)⟩,⟨Z1371,Z4758,Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z5750,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,(R Z6783 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4000,(R (R Z7741 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5111,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u106 Z2391 106),Z5869,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3177,(R Z6928 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z751 79),Z4384,(R (R Z7844 u108 108) u118 118),(R u79 Z751 79)⟩,⟨Z1809,Z5473,Z1809,Z1809⟩,⟨(R u49 Z2598 49),Z6280,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7382 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1236,Z4592,Z1236,Z1236⟩,⟨(R Z2025 u104 104),Z5639,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6650 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z364,Z3794,(R (R Z7615 u40 40) u104 104),Z364⟩,⟨(R u20 Z1399 20),Z4823,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2316,Z5775,Z2316,Z2316⟩,⟨(R u127 Z3057 127),Z6819,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z590 12),Z4039,(R (R Z7761 u108 108) u118 118),(R u12 Z590 12)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5146,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2477,Z5996,Z2477,Z2477⟩,⟨(R u63 Z3232 63),(R Z6972 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4422,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1838,Z5515,Z1838,Z1838⟩,⟨Z2652,Z6404,Z2652,Z2652⟩,⟨Z3399,(R Z7102 u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z180,Z3661,(R (R (R Z7427 u40 40) u85 85) u104 104),Z180⟩,⟨Z1285,Z4634,Z1285,Z1285⟩,⟨Z2128,Z5709,Z2128,Z2128⟩,⟨(R u113 Z2946 113),(R Z6715 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R Z7647 u108 108),(R u65 Z434 65)⟩,⟨Z1421,Z4859,Z1421,Z1421⟩,⟨Z2344,Z5802,Z2344,Z2344⟩,⟨Z3097,(R (R Z6849 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4170,(R Z7785 u118 118),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5164,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2525 113),(R Z6068 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R Z7000 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u20 Z926 20),Z4476,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1873,Z5542,Z1873,Z1873⟩,⟨Z2687,Z6460,Z2687,Z2687⟩,⟨Z3460,Z7139,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38383 ok38383)
