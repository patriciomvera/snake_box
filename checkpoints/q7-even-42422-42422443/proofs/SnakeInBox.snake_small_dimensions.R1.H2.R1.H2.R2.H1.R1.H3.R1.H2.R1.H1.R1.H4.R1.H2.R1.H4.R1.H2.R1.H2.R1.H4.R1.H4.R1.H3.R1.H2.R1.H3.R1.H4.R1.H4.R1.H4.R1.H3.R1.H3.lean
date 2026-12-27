import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s25318 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1134996726765027356) (lf 90117) (lf 90117)) (node (lf 10994736874783047434250) (lf 7379535384781250838556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104575551798932480008470554) (lf 105015306240036) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445859000902036996286) (lf 118758664650788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13624500363) (lf 117660831105088) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 1008923970718318638) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 909824987639660594) (lf 942187) (lf 942187)) (node (lf 3359023) (lf 846774590507515954) (lf 3359023) (lf 3359023))) (node (node (lf 10268893319) (lf 981870486713761808) (lf 10268893319) (lf 10268893319)) (node (lf 47834058006599) (lf 1008916274136809536) (lf 47834058006599) (lf 47834058006599)) (node (lf 1639378441600868458) (lf 118760813355082) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408215) (lf 990910678565617734) (lf 3408215) (lf 3408215))) (node (node (lf 8117414157133615939724) (lf 900803493190025240) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13893198023) (lf 122604942049292) (lf 13893198023) (lf 13893198023)) (node (lf 17249018073) (lf 8707745985290935238668) (lf 17249018073) (lf 17249018073)) (lf 123158389325859))) (node (node (node (lf 1597575) (lf 113262784528430) (lf 1597575) (lf 1597575)) (node (lf 61026049810471) (lf 9150485866255372320796) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 120959097602084) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 129749620293668) (lf 3187075) (lf 3187075))) (node (node (lf 1140973575) (lf 109964249923656) (lf 1140973575) (lf 1140973575)) (node (lf 9224227824150620029098) (lf 837769593765707830) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 120959097602104) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 990899676335603768) (lf 3359035) (lf 3359035))) (node (node (lf 10268893333) (lf 100059853537296) (lf 10268893333) (lf 10268893333)) (node (lf 1646665) (lf 7896134315027861192776) (lf 1646665) (lf 1646665)) (node (lf 1657395039200723052) (lf 115461539561554) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539297)) (node (node (lf 1319063) (lf 9150404799263056248856) (lf 1319063) (lf 1319063)) (node (lf 7718199315) (lf 118760074739724) (lf 7718199315) (lf 7718199315)) (node (lf 16846315707) (lf 990873288056274964) (lf 16846315707) (lf 16846315707)) (lf 113260637044752))) (node (node (node (lf 1613957) (lf 138551552344110) (lf 1613957) (lf 1613957)) (node (lf 16308986035) (lf 100059853537326) (lf 16308986035) (lf 16308986035)) (node (lf 14832853149) (lf 122608700391462) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 990900775847247908) (lf 3457297) (lf 3457297))) (node (node (lf 5570207763) (lf 1135024764781297750) (lf 5570207763) (lf 5570207763)) (node (lf 12685107357) (lf 9150512902146787754038) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 1062952873400983612) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 7748515319844572790844) (lf 3195205) (lf 3195205))) (node (node (lf 12550627475) (lf 119852807749648) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 9298276015816687157320) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 1062970465587028060) (lf 16309182643) (lf 16309182643)) (lf 3457393)) (node (node (lf 6509830173) (lf 7896134288639582126104) (lf 6509830173) (lf 6509830173)) (node (lf 65426780905495) (lf 1004396185324437524) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980598973) (lf 7231970434992514236436) (lf 16980598973) (lf 16980598973)) (lf 89620398735384))) (node (node (node (lf 1646725) (lf 900827140340645946) (lf 1646725) (lf 1646725)) (node (lf 65424633258007) (lf 113254932676654) (lf 65424633258007) (lf 65424633258007)) (node (lf 1585337444088922204) (lf 882810541734133802) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490079) (lf 990895278289027110) (lf 3490079) (lf 3490079))) (node (node (lf 1946361877) (lf 83565970915344) (lf 1946361877) (lf 1946361877)) (node (lf 11806492703664705601568) (lf 102262098100282) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 107764958167108) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 891820485338775620) (lf 3244363) (lf 3244363))) (node (node (lf 85837127663781805736280076) (lf 1117015860944044048) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611403) (lf 1117015860944175200) (lf 15906611403) (lf 15906611403)) (node (lf 16712130743) (lf 891789696731217932) (lf 16712130743) (lf 16712130743)) (lf 3441021)) (node (node (lf 1400995) (lf 837755296490569756) (lf 1400995) (lf 1400995)) (node (lf 136904298930391) (lf 118757188427796) (lf 136904298930391) (lf 136904298930391)) (node (lf 974943) (lf 972892978165727252) (lf 974943) (lf 974943)) (lf 89620667170844)))) (node (node (node (node (lf 155655) (lf 107214597963822) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 9150422815860589019164) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 107764957872164) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 909824986230177828) (lf 8658067553) (lf 8658067553))) (node (node (lf 1206973497100812292) (lf 123158389325888) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 67624059232299) (lf 1008926169741606958) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925349) (lf 105015306682418) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 972885283597484082) (lf 3162419) (lf 3162419))) (node (node (lf 14429642899) (lf 1134992876326060048) (lf 14429642899) (lf 14429642899)) (node (lf 98531217821735768226848834) (lf 1008919572671742016) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941739) (lf 1004423676739420234) (lf 1941739) (lf 1941739)) (node (lf 3391835) (lf 8707809069770579001418) (lf 3391835) (lf 3391835))) (node (node (lf 270359) (lf 1008889885857529880) (lf 270359) (lf 270359)) (node (lf 13893165199) (lf 860290892316508172) (lf 13893165199) (lf 13893165199)) (node (lf 8389615707) (lf 8117513225325939146764) (lf 8389615707) (lf 8389615707)) (lf 89620666875920))) (node (node (node (lf 1335443) (lf 119859854393390) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 9298086840443081441308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389369947) (lf 6980100132) (lf 8389369947) (lf 8389369947)) (node (lf 3285391) (lf 118759872757796) (lf 3285391) (lf 3285391))) (node (node (lf 5301723147) (lf 981897981551394894) (lf 5301723147) (lf 5301723147)) (node (lf 1548349) (lf 927841584031465526) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 882810542942093372) (lf 7315693637) (lf 7315693637)) (node (lf 3522875) (lf 118760543928376) (lf 3522875) (lf 3522875))) (node (node (lf 119307817394325) (lf 100063074762768) (lf 119307817394325) (lf 119307817394325)) (node (lf 13490512069) (lf 8265105225299742343240) (lf 13490512069) (lf 13490512069)) (node (lf 7986896947) (lf 1062972121699680338) (lf 7986896947) (lf 7986896947)) (lf 3342691)) (node (node (lf 1269911) (lf 9297996766251510611992) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 990868890211549196) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 6936741465019331723284) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 119859854393360))) (node (node (node (lf 1105927) (lf 107214598045750) (lf 1105927) (lf 1105927)) (node (lf 1466517) (lf 100063074762798) (lf 1466517) (lf 1466517)) (node (lf 139103322218653) (lf 122609103093798) (lf 139103322218653) (lf 139103322218653)) (node (lf 3293461) (lf 990907372917112868) (lf 3293461) (lf 3293461))) (node (node (lf 10403094675) (lf 119859854573658) (lf 10403094675) (lf 10403094675)) (node (lf 2072765) (lf 8265123229802647207990) (lf 2072765) (lf 2072765)) (node (lf 62129454243913) (lf 909834889686761540) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 972886383780216892) (lf 3162439) (lf 3162439))) (node (node (lf 14698373275) (lf 138546787123216) (lf 14698373275) (lf 14698373275)) (node (lf 15772278987) (lf 8265123242996786741326) (lf 15772278987) (lf 15772278987)) (node (lf 2040037) (lf 129757338239080) (lf 2040037) (lf 2040037)) (lf 3252619)) (node (node (lf 4362346513) (lf 9150512885654113337368) (lf 4362346513) (lf 4362346513)) (node (lf 119311441748167) (lf 1004406080929234964) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249050813) (lf 972880883537641492) (lf 17249050813) (lf 17249050813)) (lf 963859940656201752))) (node (node (node (lf 1006739467) (lf 981891933633462330) (lf 1006739467) (lf 1006739467)) (node (lf 135801968418967) (lf 7516717102) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 118760074985514) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3227941) (lf 118760409694246) (lf 3227941) (lf 3227941))) (node (node (lf 10268876947) (lf 900803493189845008) (lf 10268876947) (lf 10268876947)) (node (lf 581699) (lf 900822187572265018) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 1062957271447494724) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 8117513256112264724548) (lf 3359055) (lf 3359055))) (node (node (lf 103914386186389) (lf 1135043453861691408) (lf 103914386186389) (lf 103914386186389)) (node (lf 1941725) (lf 12818571300) (lf 1941725) (lf 1941725)) (node (lf 16577781943) (lf 882782497342423052) (lf 16577781943) (lf 16577781943)) (lf 3383707)) (node (node (lf 1315106069256880132) (lf 963856087935991836) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136903762043033) (lf 990896931314827284) (lf 136903762043033) (lf 136903762043033)) (node (lf 2105591) (lf 1062968269248233492) (lf 2105591) (lf 2105591)) (lf 927848736091652124)))) (node (node (node (node (lf 1106053) (lf 107214866432046) (lf 1106053) (lf 1106053)) (node (lf 1941675) (lf 1008892084880932892) (lf 1941675) (lf 1941675)) (node (lf 138003407855819) (lf 111063492804644) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034753) (lf 97863514603556) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537246859) (lf 136352529055808) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665754) (lf 123152819290158) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 107756703440952) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 118759202029618) (lf 3326259) (lf 3326259))) (node (node (lf 7896026202252887867526) (lf 109955994992656) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023060679) (lf 1008926169741606976) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211023) (lf 1062960575552520266) (lf 7584211023) (lf 7584211023)) (node (lf 3293533) (lf 1062968273408983122) (lf 3293533) (lf 3293533))) (node (node (lf 221199) (lf 6863008534118911098904) (lf 221199) (lf 221199)) (node (lf 1843407) (lf 891817738975625228) (lf 1843407) (lf 1843407)) (node (lf 8255266907) (lf 1062926485121990668) (lf 8255266907) (lf 8255266907)) (lf 13086605328))) (node (node (node (lf 1409392645) (lf 123158389325870) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357227327522) (lf 981870488190664732) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 6510321693) (lf 129757338239012) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 909834881834975268) (lf 3350935) (lf 3350935))) (node (node (lf 13892706439) (lf 113262784806990) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311901) (lf 1116992771199598646) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 909830485197799484) (lf 15906676933) (lf 15906676933)) (node (lf 3375425) (lf 118761349333048) (lf 3375425) (lf 3375425))) (node (node (lf 1269787) (lf 900822184887795728) (lf 1269787) (lf 1269787)) (node (lf 14564270279) (lf 981894677446475848) (lf 14564270279) (lf 14564270279)) (node (lf 2023667) (lf 14496366687) (lf 2023667) (lf 2023667)) (lf 3178861)) (node (node (lf 1237135) (lf 1008889885857677336) (lf 1237135) (lf 1237135)) (node (lf 6241804357) (lf 122604942589964) (lf 6241804357) (lf 6241804357)) (node (lf 14020102025499227553884) (lf 882786895388934164) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 13087146000))) (node (node (node (lf 1171591) (lf 981891933365026870) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 900822184887795758) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 14967046182) (lf 778331) (lf 778331)) (node (lf 3375389) (lf 129749620686884) (lf 3375389) (lf 3375389))) (node (node (lf 14161207443) (lf 123158389456992) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 9298167919530025418806) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 945863680263340100) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 8117513251714218213436) (lf 3342663) (lf 3342663))) (node (node (lf 18143888187405) (lf 1135017065582231568) (lf 18143888187405) (lf 18143888187405)) (node (lf 129207314800843) (lf 9298167932724164952142) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)) (lf 3449251)) (node (node (lf 15100813469) (lf 9150548914451132366872) (lf 15100813469) (lf 15100813469)) (node (lf 135804116164807) (lf 891817739512496148) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513899808129212) (lf 7453367392674450538516) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 107212585173016))) (node (node (node (lf 9597722763) (lf 107214866874426) (lf 9597722763) (lf 9597722763)) (node (lf 135252682399894) (lf 109958679560238) (lf 135252682399894) (lf 135252682399894)) (node (lf 17248821465) (lf 122606955855914) (lf 17248821465) (lf 17248821465)) (node (lf 3162407) (lf 14496366630) (lf 3162407) (lf 3162407))) (node (node (lf 10268876933) (lf 1008889885857349648) (lf 10268876933) (lf 10268876933)) (node (lf 1630403) (lf 8265069188806141919290) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 990900782491205702) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 1062968272469459012) (lf 3227987) (lf 3227987))) (node (node (lf 103914654638229) (lf 702645109048705048) (lf 103914654638229) (lf 103914654638229)) (node (lf 14832672909) (lf 12818645087) (lf 14832672909) (lf 14832672909)) (node (lf 66528440295481) (lf 76972793724940) (lf 66528440295481) (lf 66528440295481)) (lf 3506559)) (node (node (lf 56628540203047) (lf 1116978477548290076) (lf 56628540203047) (lf 56628540203047)) (node (lf 1117015867454570696) (lf 81370840555540) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2056439) (lf 103358119854116) (lf 2056439) (lf 2056439)) (lf 981891931620196380)))) (node (node (node (node (lf 1597573) (lf 109962102112302) (lf 1597573) (lf 1597573)) (node (lf 1941693) (lf 7600959364060951412764) (lf 1941693) (lf 1941693)) (node (lf 8191345281055680184474) (lf 122609640030244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249050849) (lf 115454224302116) (lf 17249050849) (lf 17249050849))) (node (node (lf 1155205) (lf 963880284506996808) (lf 1155205) (lf 1155205)) (node (lf 102816351084699) (lf 138546787516462) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 111063492804664) (lf 1925315) (lf 1925315)) (node (lf 3211577) (lf 1062952873400696888) (lf 3211577) (lf 3211577))) (node (node (lf 1261025489527685140) (lf 123151745138704) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 7896134315035445444742) (lf 1135030259721961536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911055) (lf 122610043732050) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 778263) (lf 7896026202248525037592) (lf 778263) (lf 778263)) (node (lf 6107619411) (lf 909804096918732812) (lf 6107619411) (lf 6107619411)) (node (lf 16980599019) (lf 882786895388770324) (lf 16980599019) (lf 16980599019)) (lf 107214866432016))) (node (node (node (lf 4630683653) (lf 136352529055790) (lf 4630683653) (lf 4630683653)) (node (lf 12550856883) (lf 9150593952646429409308) (lf 12550856883) (lf 12550856883)) (node (lf 15101305051) (lf 12818251814) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 107759119400996) (lf 3326221) (lf 3326221))) (node (node (lf 149535729000462) (lf 1008923975214694486) (lf 149535729000462) (lf 149535729000462)) (node (lf 1423205656265465884) (lf 900819988549009462) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7047274567) (lf 990896933999181884) (lf 7047274567) (lf 7047274567)) (node (lf 3506497) (lf 14496366648) (lf 3506497) (lf 3506497))) (node (node (lf 10537361555) (lf 1135009369000722448) (lf 10537361555) (lf 10537361555)) (node (lf 1777865) (lf 9150593976835685220424) (lf 1777865) (lf 1777865)) (node (lf 16577880275) (lf 129757339123820) (lf 16577880275) (lf 16577880275)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 8265042148516679974936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 186923151409220) (lf 122605478903828) (lf 186923151409220) (lf 186923151409220)) (node (lf 14020088513050138345532) (lf 118757188370452) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 89620398587928))) (node (node (node (lf 13355901063) (lf 1116999922186387510) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508519) (lf 102262098051118) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827035) (lf 129755190755366) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 103358120001574) (lf 3522845) (lf 3522845))) (node (node (lf 7748434236364146507923) (lf 136352529055856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564859) (lf 900822184887844922) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 122610043617348) (lf 8255283307) (lf 8255283307)) (node (lf 3490121) (lf 990895279094595644) (lf 3490121) (lf 3490121))) (node (node (lf 51131384569869) (lf 1135024762163740688) (lf 51131384569869) (lf 51131384569869)) (node (lf 1941707) (lf 9150593986731289870426) (lf 1941707) (lf 1941707)) (node (lf 7986667575) (lf 801717702841630732) (lf 7986667575) (lf 7986667575)) (lf 3219847)) (node (node (lf 303139) (lf 9298167903037351002136) (lf 303139) (lf 303139)) (node (lf 9076798002144061571222) (lf 1004413777510744084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007735) (lf 972886381095862292) (lf 1007735) (lf 1007735)) (lf 819744752848519196))) (node (node (node (lf 11476787339) (lf 109964249595968) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023577) (lf 1008919572671741998) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 3162411) (lf 118758664765482) (lf 3162411) (lf 3162411))) (node (node (lf 3691192343) (lf 85764994203664) (lf 3691192343) (lf 3691192343)) (node (lf 6778593349) (lf 9298276008120105762874) (lf 6778593349) (lf 6778593349)) (node (lf 68727060930667) (lf 1062958376529264710) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391829) (lf 972888583474593862) (lf 3391829) (lf 3391829))) (node (node (lf 121506572181645) (lf 9297861658262689251352) (lf 121506572181645) (lf 121506572181645)) (node (lf 1695823) (lf 105012755988492) (lf 1695823) (lf 1695823)) (node (lf 1693419988264484920) (lf 7748515293456293724172) (lf 1693419988264484920) (lf 1693419988264484920)) (lf 13086605347)) (node (node (lf 1400875) (lf 7379517370382741323804) (lf 1400875) (lf 1400875)) (node (lf 9150593986187843141784) (lf 1062972117538930708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023663) (lf 120952453382180) (lf 2023663) (lf 2023663)) (lf 89620667564060))))) (node (node (node (node (node (lf 155653) (lf 100059182383139) (lf 155653) (lf 155653)) (node (lf 10994736881380117200906) (lf 7600896313666168111132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 12818251812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 846774590507466788) (lf 2105473) (lf 2105473))) (node (node (lf 7453250302387237781643) (lf 119857706909760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 117655261069358) (lf 33539064487979) (lf 33539064487979)) (node (lf 942147) (lf 118760075051058) (lf 942147) (lf 942147)) (node (lf 3457327) (lf 882803388063350834) (lf 3457327) (lf 3457327))) (node (node (lf 12282175639) (lf 1008892084880637968) (lf 12282175639) (lf 12282175639)) (node (lf 56630151028807) (lf 109958679560256) (lf 56630151028807) (lf 56630151028807)) (node (lf 1639378441399517284) (lf 118760812568650) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424599) (lf 1062968272603676742) (lf 3424599) (lf 3424599))) (node (node (lf 8117414155484147122316) (lf 927825091356901400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16040714443) (lf 860280996711710732) (lf 16040714443) (lf 16040714443)) (node (lf 140754200477912) (lf 972886380558991372) (lf 140754200477912) (lf 140754200477912)) (lf 83565232717840))) (node (node (node (lf 1204363) (lf 117658683621422) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 9298059818845317169180) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510321755) (lf 120952655151140) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 882808885621522468) (lf 3195139) (lf 3195139))) (node (node (lf 3154255887) (lf 1117002671837872200) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 9150422830154240180278) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 12818645048) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 107759119401016) (lf 3391803) (lf 3391803))) (node (node (lf 119307280507029) (lf 900819985864507408) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259987013) (lf 8043708267617806041160) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723048) (lf 122609640210514) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162467)) (node (node (lf 1319055) (lf 9297978751853001097240) (lf 1319055) (lf 1319055)) (node (lf 102158438020456222074355730) (lf 118756651819020) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 846758097832951828) (lf 16846250203) (lf 16846250203)) (lf 113262784528400))) (node (node (node (lf 10000375941) (lf 837769597188259894) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273685835922) (lf 900819985864507438) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 139103053766813) (lf 108864469516326) (lf 139103053766813) (lf 139103053766813)) (node (lf 3490065) (lf 1062958370958917668) (lf 3490065) (lf 3490065))) (node (node (lf 3422740499) (lf 1135024766928781398) (lf 3422740499) (lf 3422740499)) (node (lf 16980091067) (lf 8043744286519220420662) (lf 16980091067) (lf 16980091067)) (node (lf 16577781959) (lf 891820491177246788) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 972885284268572732) (lf 3227973) (lf 3227973))) (node (node (lf 14698111123) (lf 123151745286160) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 8043744299713359953998) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2040051) (lf 1062972122370768988) (lf 2040051) (lf 2040051)) (lf 3482023)) (node (node (lf 2214797329) (lf 8043708241229526974488) (lf 2214797329) (lf 2214797329)) (node (lf 12618104422856248672326) (lf 105013293023252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067049149) (lf 7305757411287486660628) (lf 139105067049149) (lf 139105067049149)) (lf 107212584779800))) (node (node (node (lf 1646745) (lf 927843788759089210) (lf 1646745) (lf 1646745)) (node (lf 65424633159703) (lf 117653516058670) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457348640) (lf 1004410480452206634) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522847) (lf 1062952873400696870) (lf 3522847) (lf 3522847))) (node (node (lf 1677893637) (lf 819738698689216528) (lf 1677893637) (lf 1677893637)) (node (lf 11806492703664705568800) (lf 1116994970222854202) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 107759119622212) (lf 16040960235) (lf 16040960235)) (node (lf 3260747) (lf 972888583340376132) (lf 3260747) (lf 3260747))) (node (node (lf 85837127663780156267462668) (lf 1135030259721961488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1810629) (lf 1135030259722092640) (lf 1810629) (lf 1810629)) (node (lf 16577880279) (lf 118756651335692) (lf 16577880279) (lf 16577880279)) (lf 3506557)) (node (node (lf 1466531) (lf 85766202310684) (lf 1466531) (lf 1466531)) (node (lf 123709622509721) (lf 118760074805268) (lf 123709622509721) (lf 123709622509721)) (node (lf 909407) (lf 945837292588253204) (lf 909407) (lf 909407)) (lf 107212853215260)))) (node (node (node (node (lf 548871) (lf 102258474074147) (lf 548871) (lf 548871)) (node (lf 1053944578863022218) (lf 900805692213428252) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 138003542139091) (lf 107758515421220) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 945853783786012708) (lf 8658067521) (lf 8658067521))) (node (node (lf 1206980094371930122) (lf 10939662400) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 32439015923739) (lf 119854284357678) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1062954527366152242) (lf 1990885) (lf 1990885)) (node (lf 3195187) (lf 7748524321546269409330) (lf 3195187) (lf 3195187))) (node (node (lf 12282159239) (lf 100059182383120) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 1117005965339246656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 111063493050442) (lf 1941733) (lf 1941733)) (node (lf 3473755) (lf 118760812642378) (lf 3473755) (lf 3473755))) (node (node (lf 270351) (lf 83570400280600) (lf 270351) (lf 270351)) (node (lf 16040714383) (lf 882810539720867852) (lf 16040714383) (lf 16040714383)) (node (lf 8389615675) (lf 990910674673303564) (lf 8389615675) (lf 8389615675)) (lf 107212852920336))) (node (node (node (lf 1597587) (lf 123151745138723) (lf 1597587) (lf 1597587)) (node (lf 91277957943849737030778894) (lf 8043744272225569259548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869853) (lf 14966128676) (lf 6241869853) (lf 6241869853)) (node (lf 3293443) (lf 990895278289027108) (lf 3293443) (lf 3293443))) (node (node (lf 3154239495) (lf 1008919577168183374) (lf 3154239495) (lf 3154239495)) (node (lf 35738222026781) (lf 981884780365217846) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 882808887433527356) (lf 7315693605) (lf 7315693605)) (node (lf 3178813) (lf 990900775847247928) (lf 3178813) (lf 3178813))) (node (node (lf 14563877013) (lf 1116992771199516688) (lf 14563877013) (lf 14563877013)) (node (lf 13490512069) (lf 963880278936961096) (lf 13490512069) (lf 13490512069)) (node (lf 8255332435) (lf 120960776134748) (lf 8255332435) (lf 8255332435)) (lf 3211625)) (node (node (lf 1269903) (lf 900803493190172696) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 1004423672578670604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 7231889370199221420052) (lf 2072701) (lf 2072701)) (lf 123156241842192))) (node (node (node (lf 2617368583) (lf 900827140072210486) (lf 2617368583) (lf 2617368583)) (node (lf 1548437) (lf 1116992771199516718) (lf 1548437) (lf 1548437)) (node (lf 16980353181) (lf 115461539381286) (lf 16980353181) (lf 16980353181)) (node (lf 3375385) (lf 120960775323684) (lf 3375385) (lf 3375385))) (node (node (lf 12013707411) (lf 1117012567442522202) (lf 12013707411) (lf 12013707411)) (node (lf 16980091037) (lf 9150566945342316298294) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642341) (lf 909834883244310596) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 8117459208518689669180) (lf 3211591) (lf 3211591))) (node (node (lf 8043618171440365453450) (lf 1008916274136809488) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893197963) (lf 9298140911126400680014) (lf 13893197963) (lf 13893197963)) (node (lf 2072805) (lf 666609713080860684) (lf 2072805) (lf 2072805)) (lf 3375481)) (node (node (lf 6509830161) (lf 8043744270026546003992) (lf 6509830161) (lf 6509830161)) (node (lf 135804250415315) (lf 882810540257738772) (lf 135804250415315) (lf 135804250415315)) (node (lf 141304224522429) (lf 8117414150532183326740) (lf 141304224522429) (lf 141304224522429)) (lf 963877532842246168))) (node (node (node (lf 2885787659) (lf 1008908582051905594) (lf 2885787659) (lf 2885787659)) (node (lf 104465887019158) (lf 136347495432238) (lf 104465887019158) (lf 104465887019158)) (node (lf 15101305049) (lf 118758665084970) (lf 15101305049) (lf 15101305049)) (node (lf 3260709) (lf 118760543928358) (lf 3260709) (lf 3260709))) (node (node (lf 10537312403) (lf 927825091356721168) (lf 10537312403) (lf 10537312403)) (node (lf 614467) (lf 9150485882748046737466) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 909835989198389318) (lf 16040943819) (lf 16040943819)) (node (lf 3440975) (lf 945863680867319876) (lf 3440975) (lf 3440975))) (node (node (lf 121506572230805) (lf 702645107840745496) (lf 121506572230805) (lf 121506572230805)) (node (lf 1810573) (lf 12818571302) (lf 1810573) (lf 1810573)) (node (lf 16577650871) (lf 891789696731381772) (lf 16577650871) (lf 16577650871)) (lf 3408255)) (node (node (lf 1315106069256880132) (lf 981870486713909276) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136904298930377) (lf 990873288258060308) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105583) (lf 990873288862040084) (lf 2105583) (lf 2105583)) (lf 963859940924637212)))) (node (node (node (node (lf 1138821) (lf 4295344163) (lf 1138821) (lf 1138821)) (node (lf 15906349227) (lf 85769423683612) (lf 15906349227) (lf 15906349227)) (node (lf 120410684874907) (lf 111057050353700) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 103358120001572) (lf 8657969249) (lf 8657969249))) (node (node (lf 1155211) (lf 138549404860480) (lf 1155211) (lf 1155211)) (node (lf 94905178124558541550600218) (lf 1117015860944044078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 107764957872184) (lf 1990887) (lf 1990887)) (node (lf 3359031) (lf 882808885621522488) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 113254932529168) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 1117012562409111616) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 1062960569982378058) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 990907373722501202) (lf 3318163) (lf 3318163))) (node (node (lf 516123) (lf 819738699360550936) (lf 516123) (lf 516123)) (node (lf 1843401) (lf 891789698409218060) (lf 1843401) (lf 1843401)) (node (lf 8255266875) (lf 801722100888141844) (lf 8255266875) (lf 8255266875)) (lf 100066497314832))) (node (node (node (lf 2483134469) (lf 10939662382) (lf 2483134469) (lf 2483134469)) (node (lf 11289920813158002606098) (lf 9150566931048665137180) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 105014769303590) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178765) (lf 945863679390810148) (lf 3178765) (lf 3178765))) (node (node (lf 113259295359110) (lf 1117005970372755534) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423172670715281436) (lf 1135007169977516086) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876165) (lf 945860937725395004) (lf 1876165) (lf 1876165)) (node (lf 3408193) (lf 990907372917112888) (lf 3408193) (lf 3408193))) (node (node (lf 3959660571) (lf 1008908577555300368) (lf 3959660571) (lf 3959660571)) (node (lf 14564270277) (lf 9150566955237920948296) (lf 14564270277) (lf 14564270277)) (node (lf 2056435) (lf 14967046248) (lf 2056435) (lf 2056435)) (lf 3244397)) (node (node (lf 1564823) (lf 83570400428056) (lf 1564823) (lf 1564823)) (node (lf 6241804309) (lf 1062926485121916940) (lf 6241804309) (lf 6241804309)) (node (lf 14020102025499227553852) (lf 891794094777892884) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 136352529055760))) (node (node (node (lf 1237127) (lf 1008913531129298998) (lf 1237127) (lf 1237127)) (node (lf 31339772796951) (lf 927843783054671918) (lf 31339772796951) (lf 31339772796951)) (node (lf 778327) (lf 120959097602086) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 846770192460890150) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 1117015863829921888) (lf 12013756563) (lf 12013756563)) (node (lf 516155) (lf 1116992771199991862) (lf 516155) (lf 516155)) (node (lf 13282160193960349040712) (lf 1004418178778546244) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375433) (lf 945859282820808764) (lf 3375433) (lf 3375433))) (node (node (lf 33537050976269) (lf 981897974504865808) (lf 33537050976269) (lf 33537050976269)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479)) (lf 3506553)) (node (node (lf 15100813465) (lf 8265123213309972791320) (lf 15100813465) (lf 15100813465)) (node (lf 135804116066455) (lf 891794096455729172) (lf 135804116066455) (lf 135804116066455)) (node (lf 1056891) (lf 972885281584218132) (lf 1056891) (lf 1056891)) (lf 1116999920173121560))) (node (node (node (lf 10403029131) (lf 1116994973108994106) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 1117002666804314158) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272225) (lf 1062954526829281322) (lf 15101272225) (lf 15101272225)) (node (lf 3211559) (lf 6936777505910978658346) (lf 3211559) (lf 3211559))) (node (node (lf 10537312389) (lf 83570400100368) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 9298086856935755857978) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 990900776048754758) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 990899677141106756) (lf 3277139) (lf 3277139))) (node (node (lf 121506840682645) (lf 7379400274593406222360) (lf 121506840682645) (lf 121506840682645)) (node (lf 15906414733) (lf 860268902083624972) (lf 15906414733) (lf 15906414733)) (node (lf 70926621024313) (lf 972880883000770572) (lf 70926621024313) (lf 70926621024313)) (lf 3539327)) (node (node (lf 10847144912193109418018) (lf 1134992876326207516) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1008925627905540248) (lf 122605479460884) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2056431) (lf 107756703236132) (lf 2056431) (lf 2056431)) (lf 1008892084880695324)))) (node (node (node (node (lf 1138823) (lf 109964249595950) (lf 1138823) (lf 1138823)) (node (lf 1941645) (lf 8043681221830785957916) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675162) (lf 14497079332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 14495973412) (lf 17249018081) (lf 17249018081))) (node (node (lf 1286285) (lf 981894683016511560) (lf 1286285) (lf 1286285)) (node (lf 138001260109995) (lf 1135043453861691438) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 115461539381304) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 909834881834975288) (lf 3277113) (lf 3277113))) (node (node (lf 10330428900450345598996) (lf 7516569616) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486430125394151096454) (lf 136347495825472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407344877774) (lf 990907379560972370) (lf 131407344877774) (lf 131407344877774)) (lf 3473761)) (node (node (lf 778255) (lf 8043600154838469885976) (lf 778255) (lf 778255)) (node (lf 7718232147) (lf 945860934504169484) (lf 7718232147) (lf 7718232147)) (node (lf 16980599003) (lf 909808493555646484) (lf 16980599003) (lf 16980599003)) (lf 10939269136))) (node (node (node (lf 4630814725) (lf 138546786975779) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 9298167905236374257692) (lf 12282388627) (lf 12282388627)) (node (lf 139103322218715) (lf 105015977410598) (lf 139103322218715) (lf 139103322218715)) (node (lf 3375377) (lf 1062957271447273508) (lf 3375377) (lf 3375377))) (node (node (lf 149535729000460) (lf 1008923977362178134) (lf 149535729000460) (lf 149535729000460)) (node (lf 1548475) (lf 9150485880549023481910) (lf 1548475) (lf 1548475)) (node (lf 7047274535) (lf 990895278490615868) (lf 7047274535) (lf 7047274535)) (node (lf 3522881) (lf 129756868476984) (lf 3522881) (lf 3522881))) (node (node (lf 10537361547) (lf 109955995140112) (lf 10537361547) (lf 10537361547)) (node (lf 1663051) (lf 9298167929425630068808) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 120953259155548) (lf 16577880243) (lf 16577880243)) (lf 3375473)) (node (node (lf 2214830105) (lf 900803495874592792) (lf 2214830105) (lf 2214830105)) (node (lf 186923151409172) (lf 105013292875796) (lf 186923151409172) (lf 186923151409172)) (node (lf 14020102025498287898684) (lf 990873288056438804) (lf 14020102025498287898684) (lf 14020102025498287898684)) (lf 878301993096364056))) (node (node (node (lf 1253511) (lf 1135007172595253302) (lf 1253511) (lf 1253511)) (node (lf 65424767508503) (lf 1116994970222805038) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827031) (lf 129757338239014) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 107756703383590) (lf 3359007) (lf 3359007))) (node (node (lf 1220629) (lf 138549404860528) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 927843783054721082) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 990899682979577924) (lf 7315742795) (lf 7315742795)) (node (lf 3539273) (lf 8707854098070271393852) (lf 3539273) (lf 3539273))) (node (node (lf 85835946946058649289785356) (lf 1008926169741606928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663117) (lf 9298167939321234718810) (lf 1663117) (lf 1663117)) (node (lf 16712130803) (lf 76969572335628) (lf 16712130803) (lf 16712130803)) (lf 3375485)) (node (node (lf 319523) (lf 1116976278525575192) (lf 319523) (lf 319523)) (node (lf 9076798002144061472918) (lf 945860935041040404) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007727) (lf 8117459186528457113620) (lf 1007727) (lf 1007727)) (lf 878301993364799516))) (node (node (node (lf 13624270987) (lf 113260637044800) (lf 13624270987) (lf 13624270987)) (node (lf 1405189058732695606) (lf 113257214492718) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 942181) (lf 882803389875388466) (lf 942181) (lf 942181)) (node (lf 3244331) (lf 846770195413827626) (lf 3244331) (lf 3244331))) (node (node (lf 5838675991) (lf 837755296490422288) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 927851479636181056) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 68727060930661) (lf 1062958370959122502) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424597) (lf 972892981521170502) (lf 3424597) (lf 3424597))) (node (node (lf 6936696433977169445004) (lf 819738698689396760) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 43435743043599) (lf 76972189581324) (lf 43435743043599) (lf 43435743043599)) (node (lf 13872528070710259417144) (lf 972885281047347212) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 107214866432035)) (node (node (lf 32438747488267) (lf 8264961085922410414108) (lf 32438747488267) (lf 32438747488267)) (node (lf 1117015867454455960) (lf 12818104356) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2023647) (lf 801734195516096548) (lf 2023647) (lf 2023647)) (lf 107212853608476))))) (node (node (node (node (node (lf 286725) (lf 100066497314862) (lf 286725) (lf 286725)) (node (lf 12550758539) (lf 8264979100320919928860) (lf 12550758539) (lf 12550758539)) (node (lf 104576584825608357357895706) (lf 105015977410596) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 882803388063301668) (lf 8658067577) (lf 8658067577))) (node (node (lf 1155085) (lf 119859854393408) (lf 1155085) (lf 1155085)) (node (lf 67624059232307) (lf 1117010363385823278) (lf 67624059232307) (lf 67624059232307)) (node (lf 106994141370981130044981282) (lf 118759201955890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506479) (lf 118759201636402) (lf 3506479) (lf 3506479))) (node (node (lf 14429659287) (lf 85769423388688) (lf 14429659287) (lf 14429659287)) (node (lf 43435608825863) (lf 1117002666804314176) (lf 43435608825863) (lf 43435608825863)) (node (lf 1639378441600868452) (lf 122610043666506) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490135) (lf 990900776652734534) (lf 3490135) (lf 3490135))) (node (node (lf 8117414157133615890572) (lf 963853888912736280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13893197967) (lf 860285394758287372) (lf 13893197967) (lf 13893197967)) (node (lf 2056315) (lf 8707754992490189996044) (lf 2056315) (lf 2056315)) (lf 89620398407696))) (node (node (node (lf 1335435) (lf 117660831105070) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852390) (lf 7896134290838605381660) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 68725987057755) (lf 122610311200804) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 891816085010481188) (lf 3219847) (lf 3219847))) (node (node (lf 5301739535) (lf 1135017070347386952) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 9297996782744185028662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 129755190755384) (lf 7047258181) (lf 7047258181)) (node (lf 3473723) (lf 1062957271447273528) (lf 3473723) (lf 3473723))) (node (node (lf 14563877015) (lf 927841584031383568) (lf 14563877015) (lf 14563877015)) (node (lf 180324806475844) (lf 8265069196502723313736) (lf 180324806475844) (lf 180324806475844)) (node (lf 1990771) (lf 1062964973599031378) (lf 1990771) (lf 1990771)) (lf 3228003)) (node (node (lf 1564833) (lf 837753097870065688) (lf 1564833) (lf 1564833)) (node (lf 120410953375891) (lf 122610043158540) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 891794094777745428) (lf 16846250171) (lf 16846250171)) (lf 117660831105040))) (node (node (node (lf 13221601413) (lf 878304194132918326) (lf 13221601413) (lf 13221601413)) (node (lf 12685041813) (lf 981884780365135918) (lf 12685041813) (lf 12685041813)) (node (lf 16980386013) (lf 122608834625574) (lf 16980386013) (lf 16980386013)) (node (lf 3522833) (lf 118760812396580) (lf 3522833) (lf 3522833))) (node (node (lf 5570453523) (lf 1008926176385433690) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 8265105215404137693238) (lf 139100906021021) (lf 139100906021021)) (node (lf 135255904018630) (lf 891820484734795844) (lf 135255904018630) (lf 135255904018630)) (node (lf 3293509) (lf 8117450201319434911804) (lf 3293509) (lf 3293509))) (node (node (lf 12550627467) (lf 7516717072) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385788735498) (lf 8265105228598277226574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2072819) (lf 129755190755432) (lf 2072819) (lf 2072819)) (lf 3506545)) (node (node (lf 4362346521) (lf 8265069170114444247064) (lf 4362346521) (lf 4362346521)) (node (lf 12618104422856248672278) (lf 860290892853379092) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050861) (lf 7453331363877431509012) (lf 17249050861) (lf 17249050861)) (lf 900827138058944536))) (node (node (node (lf 109961364422788) (lf 963877535123947578) (lf 109961364422788) (lf 109961364422788)) (node (lf 93696104730989123407855638) (lf 119852807749678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12987084341976450695200) (lf 891817740988891178) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178789) (lf 891820483057057830) (lf 3178789) (lf 3178789))) (node (node (lf 10182728842672787832836) (lf 837753097467133968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1597507) (lf 1135009369000771642) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 122608700686404) (lf 16846266603) (lf 16846266603)) (node (lf 3293515) (lf 8707773037675025088580) (lf 3293515) (lf 3293515))) (node (node (lf 85837127663781805736230924) (lf 136347495825424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1941701) (lf 9298276029010826690656) (lf 1941701) (lf 1941701)) (node (lf 16577880247) (lf 76972793561100) (lf 16577880247) (lf 16577880247)) (lf 3539325)) (node (node (lf 160531180961796) (lf 900805692213280796) (lf 160531180961796) (lf 160531180961796)) (node (lf 136903762043081) (lf 118757188689940) (lf 136903762043081) (lf 136903762043081)) (node (lf 115457138689183988937637950) (lf 990910675210174484) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 900827138327379996)))) (node (node (node (node (lf 155659) (lf 102265520603182) (lf 155659) (lf 155659)) (node (lf 1548459) (lf 927827290380304412) (lf 1548459) (lf 1548459)) (node (lf 121510733439131) (lf 122608700391460) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 118759201587236) (lf 8658034801) (lf 8658034801))) (node (node (lf 1206980094170578948) (lf 13087146048) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 67623924949035) (lf 1117012562409111598) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163)) (node (lf 3227955) (lf 972886383109128242) (lf 3227955) (lf 3227955))) (node (node (lf 14429642887) (lf 102258474074128) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 1135020364117164096) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2072813) (lf 111057654505546) (lf 2072813) (lf 2072813)) (node (lf 3490139) (lf 990910679370924114) (lf 3490139) (lf 3490139))) (node (node (lf 778273) (lf 1116976278525034520) (lf 778273) (lf 778273)) (node (lf 8781650092016033906830) (lf 882782499154460684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255332443) (lf 118756651892748) (lf 8255332443) (lf 8255332443)) (lf 10939121680))) (node (node (node (lf 7158066364012550996100) (lf 123156241842222) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 8265105201110486532124) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 129755190755364) (lf 68725718605853) (lf 68725718605853)) (node (lf 3318163) (lf 103361072824356) (lf 3318163) (lf 3318163))) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311931) (lf 1008906378532094006) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 891817742196850748) (lf 6778560549) (lf 6778560549)) (node (lf 3277117) (lf 118760812396600) (lf 3277117) (lf 3277117))) (node (node (lf 14563942553) (lf 1135007169977434128) (lf 14563942553) (lf 14563942553)) (node (lf 14564270279) (lf 9298122893429356281928) (lf 14564270279) (lf 14564270279)) (node (lf 8255332403) (lf 120960775348316) (lf 8255332403) (lf 8255332403)) (lf 3228009)) (node (node (lf 1564827) (lf 927825091357048856) (lf 1564827) (lf 1564827)) (node (lf 1089990970752647314) (lf 105012756545548) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 7305712375291212873748) (lf 68727732019261) (lf 68727732019261)) (lf 123158389325840))) (node (node (node (lf 2617434119) (lf 927848737836482614) (lf 2617434119) (lf 2617434119)) (node (lf 12617924756) (lf 1135007169977434158) (lf 12617924756) (lf 12617924756)) (node (lf 1135030266232520860) (lf 122609640030246) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3424537) (lf 14496366628) (lf 3424537) (lf 3424537))) (node (node (lf 14161191059) (lf 1135026963804553306) (lf 14161191059) (lf 14161191059)) (node (lf 16980091037) (lf 1008906379606097974) (lf 16980091037) (lf 16980091037)) (node (lf 62129454227529) (lf 1004413780731969604) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227975) (lf 909830485801779260) (lf 3227975) (lf 3227975))) (node (node (lf 1286173) (lf 109958679560208) (lf 1286173) (lf 1286173)) (node (lf 15772377291) (lf 1008919573745631310) (lf 15772377291) (lf 15772377291)) (node (lf 138555110080740) (lf 666609714423037964) (lf 138555110080740) (lf 138555110080740)) (lf 3408249)) (node (node (lf 6510092321) (lf 8265105198911463276568) (lf 6510092321) (lf 6510092321)) (node (lf 119311441748119) (lf 882786897200971796) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980484317) (lf 846758100785922068) (lf 16980484317) (lf 16980484317)) (lf 981891931351760920))) (node (node (node (lf 5033271307) (lf 1008913531397734458) (lf 5033271307) (lf 5033271307)) (node (lf 135252682399922) (lf 138546787123246) (lf 135252682399922) (lf 135252682399922)) (node (lf 17248821469) (lf 990896932791222314) (lf 17248821469) (lf 17248821469)) (node (lf 3309861) (lf 990900775847247910) (lf 3309861) (lf 3309861))) (node (node (lf 86321931657349) (lf 963853888912556048) (lf 86321931657349) (lf 86321931657349)) (node (lf 680003) (lf 9298059835337991585850) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 909835982755938374) (lf 16040943787) (lf 16040943787)) (node (lf 3457359) (lf 990910678431400004) (lf 3457359) (lf 3457359))) (node (node (lf 121508719730843) (lf 6715317487938654404632) (lf 121508719730843) (lf 121508719730843)) (node (lf 1941645) (lf 107764958093380) (lf 1941645) (lf 1941645)) (node (lf 9150697582724241866934) (lf 118756651499532) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3441023)) (node (node (lf 1315106069256880132) (lf 1008892084880785436) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136904298930329) (lf 1004423673115541524) (lf 136904298930329) (lf 136904298930329)) (node (lf 2105567) (lf 8707854076080038838292) (lf 2105567) (lf 2105567)) (lf 963877533110681628)))) (node (node (node (node (lf 1204357) (lf 10939269166) (lf 1204357) (lf 1204357)) (node (lf 15906201741) (lf 1116978477548437532) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855771) (lf 115461539381284) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969217) (lf 107756703383588) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537246853) (lf 138551552344128) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124557991190806554) (lf 1135030259721961518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892547) (lf 107758515421240) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 118759872757816) (lf 3424567) (lf 3424567))) (node (node (lf 31338296188949) (lf 117653515911184) (lf 31338296188949) (lf 31338296188949)) (node (lf 127008023109831) (lf 123152819290176) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 118761350226002) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 120960775422044) (lf 3375457) (lf 3375457))) (node (node (lf 778267) (lf 7379517368183718068248) (lf 778267) (lf 778267)) (node (lf 15034073288) (lf 1004411577950584844) (lf 15034073288) (lf 15034073288)) (node (lf 8255135803) (lf 81367618846740) (lf 8255135803) (lf 8255135803)) (lf 107214597963792))) (node (node (node (lf 4630618117) (lf 13087146030) (lf 4630618117) (lf 4630618117)) (node (lf 11289920815357025861650) (lf 9298140883638609985564) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389369885) (lf 105015306240038) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 118760409694244) (lf 3244301) (lf 3244301))) (node (node (lf 149534722342924) (lf 981902377450422358) (lf 149534722342924) (lf 149534722342924)) (node (lf 1423205656265465914) (lf 8043681236124437119030) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 118760075132988) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1062964968028782648) (lf 3440961) (lf 3440961))) (node (node (lf 6107144219) (lf 102262098051088) (lf 6107144219) (lf 6107144219)) (node (lf 1646789) (lf 9298140907827865796680) (lf 1646789) (lf 1646789)) (node (lf 1990867) (lf 129756869156972) (lf 1990867) (lf 1990867)) (lf 3309933)) (node (node (lf 1826967) (lf 1116976278525181976) (lf 1826967) (lf 1826967)) (node (lf 5570600981) (lf 105013292859412) (lf 5570600981) (lf 5570600981)) (node (lf 14020102025499227422780) (lf 909808493555810324) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 138549404860432))) (node (node (node (lf 1630343) (lf 100066497790006) (lf 1630343) (lf 1630343)) (node (lf 65424767508531) (lf 963872580610506798) (lf 65424767508531) (lf 65424767508531)) (node (lf 778319) (lf 12818645030) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 882798990016725030) (lf 3473693) (lf 3473693))) (node (node (lf 14161240211) (lf 1117015865977405536) (lf 14161240211) (lf 14161240211)) (node (lf 516151) (lf 1135007169977909302) (lf 516151) (lf 516151)) (node (lf 13282196222757368004680) (lf 118760410701892) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424585) (lf 990910677894529084) (lf 3424585) (lf 3424585))) (node (node (lf 51129237020685) (lf 1008919572671741968) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663173) (lf 9298140915524447191126) (lf 1663173) (lf 1663173)) (node (lf 8121147447) (lf 972858892767887372) (lf 8121147447) (lf 8121147447)) (lf 3539321)) (node (node (lf 123156108116120) (lf 1008889886931681304) (lf 123156108116120) (lf 123156108116120)) (node (lf 9076798002144061571270) (lf 1004411578487455764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1056887) (lf 8117450179329202356244) (lf 1056887) (lf 1056887)) (lf 1134996726496591896))) (node (node (node (lf 11476770955) (lf 1116999922454822970) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 1135017065582231598) (lf 66524816023607) (lf 66524816023607)) (node (lf 9445746397716005191840) (lf 105015306289202) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309863) (lf 846770192461004842) (lf 3309863) (lf 3309863))) (node (node (lf 702645114753925252) (lf 1116976278524854288) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 1004423676470984774) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293523) (lf 1062957271447568452) (lf 3293523) (lf 3293523))) (node (node (lf 121508719763613) (lf 8264843990133075312664) (lf 121508719763613) (lf 121508719763613)) (node (lf 15906611341) (lf 666609717040283660) (lf 15906611341) (lf 15906611341)) (node (lf 1693423836756623464) (lf 846753702739410956) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 10939293712)) (node (node (lf 10847144907794593103878) (lf 6863008536317934354460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1117015867454570648) (lf 1062954525352886292) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2056415) (lf 115454224154660) (lf 2056415) (lf 2056415)) (lf 1008895937198424092)))) (node (node (node (node (lf 1204359) (lf 113254932529187) (lf 1204359) (lf 1204359)) (node (lf 129754989936780) (lf 8265042150715703230492) (lf 129754989936780) (lf 129754989936780)) (node (lf 9224371956933029609626) (lf 14496292900) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304157634784) (lf 120952453529636) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 1171471) (lf 1008916278633300040) (lf 1171471) (lf 1171471)) (node (lf 138001260109979) (lf 837769590544482358) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 14497079352) (lf 1990819) (lf 1990819)) (node (lf 3309881) (lf 945863679390810168) (lf 3309881) (lf 3309881))) (node (node (lf 1261038684137005078) (lf 136347495284752) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8486466154191170060422) (lf 138546787516480) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129856946281) (lf 990907373118521426) (lf 62129856946281) (lf 62129856946281)) (lf 3490145)) (node (node (lf 86441664369572614215221262) (lf 8264961083723387158552) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7718264915) (lf 945832893937762316) (lf 7718264915) (lf 7718264915)) (node (lf 16980598971) (lf 945837291111481364) (lf 16980598971) (lf 16980598971)) (lf 13086752784))) (node (node (node (lf 1155205) (lf 138549404860462) (lf 1155205) (lf 1155205)) (node (lf 16308953267) (lf 1134992876326748188) (lf 16308953267) (lf 16308953267)) (node (lf 123709890977949) (lf 107764957872166) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408145) (lf 945864778902454308) (lf 3408145) (lf 3408145))) (node (node (lf 1204243) (lf 117660831318102) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 9298059833138968330294) (lf 12685107357) (lf 12685107357)) (node (lf 7986798631) (lf 105015977771068) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 120953259130936) (lf 3547567) (lf 3547567))) (node (node (lf 12550643867) (lf 113254932676624) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519692063694914) (lf 1117002666804641864) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 122610311299164) (lf 16846315731) (lf 16846315731)) (lf 3408241)) (node (node (lf 2214830097) (lf 9150485864056349065240) (lf 2214830097) (lf 2214830097)) (node (lf 186923151294484) (lf 122605478920212) (lf 186923151294484) (lf 186923151294484)) (node (lf 16980599021) (lf 81370840236052) (lf 16980599021) (lf 16980599021)) (lf 837759151089598488))) (node (node (node (lf 1646727) (lf 102265520652346) (lf 1646727) (lf 1646727)) (node (lf 30239992635415) (lf 1135009369000722478) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 860285396771553322) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 882808885621522470) (lf 3408159) (lf 3408159))) (node (node (lf 1677893651) (lf 1135043458626453624) (lf 1677893651) (lf 1677893651)) (node (lf 11806492703664705601592) (lf 981886979388473402) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 990899676537126980) (lf 7315742763) (lf 7315742763)) (node (lf 3162443) (lf 1062952873401057340) (lf 3162443) (lf 3162443))) (node (node (lf 85837127537679366701088780) (lf 1135026961187029008) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832722117) (lf 1135026961187209306) (lf 14832722117) (lf 14832722117)) (node (lf 16712130791) (lf 846753699786424332) (lf 16712130791) (lf 16712130791)) (lf 3391869)) (node (node (lf 352291) (lf 9298275989428408090648) (lf 352291) (lf 352291)) (node (lf 9076798001593970114710) (lf 945837291984273428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007711) (lf 972888580119150612) (lf 1007711) (lf 1007711)) (lf 837759151358033948))) (node (node (node (lf 11476885643) (lf 113262784528448) (lf 11476885643) (lf 11476885643)) (node (lf 1405189058262908952) (lf 1117005965339246638) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 876647) (lf 891817741525762098) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 972885283060613162) (lf 3309867) (lf 3309867))) (node (node (lf 5838921751) (lf 85766202163216) (lf 5838921751) (lf 5838921751)) (node (lf 1026930679425286276) (lf 963880277192015936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429788193594314408036) (lf 945866978798223434) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490133) (lf 8117513257211776352326) (lf 3490133) (lf 3490133))) (node (node (lf 8117288054694580748428) (lf 837753097467314200) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12322920488879339945998) (lf 122604942032908) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1693423836756508728) (lf 8117450174931155845132) (lf 1693423836756508728) (lf 1693423836756508728)) (lf 117660831105059)) (node (node (lf 58827831894059) (lf 819740901605031964) (lf 58827831894059) (lf 58827831894059)) (node (lf 1794139) (lf 14965588004) (lf 1794139) (lf 1794139)) (node (lf 2023615) (lf 93462246801444) (lf 2023615) (lf 2023615)) (lf 1116982328255512604))))) (node (node (node (node (node (lf 90119) (lf 100060054863918) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 837755300114546716) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825607806998102042) (lf 103360468844580) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067569) (lf 891810587452260388) (lf 8658067569) (lf 8658067569))) (node (node (lf 9887580933094851559428) (lf 123156241842240) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33539064422427) (lf 1135024762163740718) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892581) (lf 1004423675128807474) (lf 1892581) (lf 1892581)) (node (lf 3522863) (lf 8707709977384637136946) (lf 3522863) (lf 3522863))) (node (node (lf 12282159251) (lf 1116978477548142608) (lf 12282159251) (lf 12282159251)) (node (lf 47833655336967) (lf 1135017065582231616) (lf 47833655336967) (lf 47833655336967)) (node (lf 16980484331) (lf 990902975072010314) (lf 16980484331) (lf 16980484331)) (node (lf 3359067) (lf 972892981789605962) (lf 3359067) (lf 3359067))) (node (node (lf 270363) (lf 981868287690653720) (lf 270363) (lf 270363)) (node (lf 16040714439) (lf 105012756152332) (lf 16040714439) (lf 16040714439)) (node (lf 8389615731) (lf 972892977628856332) (lf 8389615731) (lf 8389615731)) (lf 83567380201488))) (node (node (node (lf 1597579) (lf 119857706909742) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53332555816989) (lf 12818645028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 945859281344233508) (lf 3227907) (lf 3227907))) (node (node (lf 3154239499) (lf 963883583041880142) (lf 3154239499) (lf 3154239499)) (node (lf 9224227823600260169882) (lf 900819985864589366) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 129757338239032) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 909835981346619448) (lf 3506491) (lf 3506491))) (node (node (lf 10805780629) (lf 1008906378532012048) (lf 10805780629) (lf 10805780629)) (node (lf 180326886875206) (lf 927851481917931592) (lf 180326886875206) (lf 180326886875206)) (node (lf 7986896979) (lf 1062964968028889170) (lf 7986896979) (lf 7986896979)) (lf 3309923)) (node (node (lf 1826977) (lf 9150422813661565763608) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 990896930777956364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 765693304271880212) (lf 16846119099) (lf 16846119099)) (lf 119857706909712))) (node (node (node (lf 13221666949) (lf 100066497396790) (lf 13221666949) (lf 13221666949)) (node (lf 1548467) (lf 1008906378532012078) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 111063492804646) (lf 15101304989) (lf 15101304989)) (node (lf 3277077) (lf 118761349333028) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 119857707090010) (lf 10134659219) (lf 10134659219)) (node (lf 1548445) (lf 963870383332311094) (lf 1548445) (lf 1548445)) (node (lf 66528037642343) (lf 1004411581708681284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 882808888037507132) (lf 3342661) (lf 3342661))) (node (node (lf 14698111115) (lf 136347495432208) (lf 14698111115) (lf 14698111115)) (node (lf 14698537163) (lf 9298122896727891165262) (lf 14698537163) (lf 14698537163)) (node (lf 2072825) (lf 129749620686943) (lf 2072825) (lf 2072825)) (lf 3539313)) (node (node (lf 6509830169) (lf 927825093638864920) (lf 6509830169) (lf 6509830169)) (node (lf 12618104422856248573974) (lf 846758100181942292) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050845) (lf 7748479269057321205780) (lf 17249050845) (lf 17249050845)) (lf 927848735823216664))) (node (node (node (lf 1138699) (lf 981886984287633466) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 123151745286190) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695200) (lf 909832139498405930) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 909834881834975270) (lf 3195173) (lf 3195173))) (node (node (lf 86321931657363) (lf 83567178874896) (lf 86321931657363) (lf 86321931657363)) (node (lf 565315) (lf 8265042167208377647162) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1062957277017636932) (lf 15906726091) (lf 15906726091)) (node (lf 3342667) (lf 972892981386952772) (lf 3342667) (lf 3342667))) (node (node (lf 86322065875085) (lf 138546787516432) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613965) (lf 1135043453861691504) (lf 1613965) (lf 1613965)) (node (lf 16577781975) (lf 846753699786588172) (lf 16577781975) (lf 16577781975)) (lf 3359103)) (node (node (lf 160535408844834) (lf 927827290380156956) (lf 160535408844834) (lf 160535408844834)) (node (lf 119311441666201) (lf 122610043224084) (lf 119311441666201) (lf 119311441666201)) (node (lf 2105595) (lf 118757188763668) (lf 2105595) (lf 2105595)) (lf 927831143905607708)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102259078152238) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400973) (lf 963856087936139292) (lf 1400973) (lf 1400973)) (node (lf 138003542139035) (lf 108864469516324) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658034785) (lf 990889780730806308) (lf 8658034785) (lf 8658034785))) (node (node (lf 1206980094371930116) (lf 136350381572160) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 67623924883483) (lf 1135026961187029038) (lf 67623924883483) (lf 67623924883483)) (node (lf 1876131) (lf 105015977410616) (lf 1876131) (lf 1876131)) (node (lf 3277107) (lf 972892980178993202) (lf 3277107) (lf 3277107))) (node (node (lf 14429905047) (lf 4295344144) (lf 14429905047) (lf 14429905047)) (node (lf 98531217821735768159698950) (lf 1008923970718318656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 122609103339594) (lf 1957999) (lf 1957999)) (node (lf 3277149) (lf 118761349513298) (lf 3277149) (lf 3277149))) (node (node (lf 221207) (lf 1134990677302951960) (lf 221207) (lf 221207)) (node (lf 1695945) (lf 1004410478438940684) (lf 1695945) (lf 1695945)) (node (lf 8255332411) (lf 8707854071681992327180) (lf 8255332411) (lf 8255332411)) (lf 4496670736))) (node (node (node (lf 1089541) (lf 123151745310766) (lf 1089541) (lf 1089541)) (node (lf 11289668611578869858322) (lf 8265123215508996046876) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8389402717) (lf 129749620613156) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 891820483057057828) (lf 3326211) (lf 3326211))) (node (node (lf 13892706443) (lf 113260637323342) (lf 13892706443) (lf 13892706443)) (node (lf 68723570860061) (lf 100063074844726) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 909832140706365500) (lf 1941733) (lf 1941733)) (node (lf 3350935) (lf 111057654333496) (lf 3350935) (lf 3350935))) (node (node (lf 972865490711134356) (lf 102258876825616) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1646791) (lf 8265123239698251857992) (lf 1646791) (lf 1646791)) (node (lf 7718199347) (lf 122610312216668) (lf 7718199347) (lf 7718199347)) (lf 3342697)) (node (node (lf 1826971) (lf 981868287690801176) (lf 1826971) (lf 1826971)) (node (lf 8929206034056095482002) (lf 76972794044428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68726792364093) (lf 846758097833099284) (lf 68726792364093) (lf 68726792364093)) (lf 10939662352))) (node (node (node (lf 4765048839) (lf 963877534855512118) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 102258876825646) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 14497079334) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 129756868476964) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 123156241973344) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 945863686705791044) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 972892980850081852) (lf 3293511) (lf 3293511))) (node (node (lf 15944730714125) (lf 1117002666804314128) (lf 15944730714125) (lf 15944730714125)) (node (lf 14698504331) (lf 9150593980134220103758) (lf 14698504331) (lf 14698504331)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543)) (lf 3424633)) (node (node (lf 10805813401) (lf 963853890657894424) (lf 10805813401) (lf 10805813401)) (node (lf 135804250415303) (lf 1004410478975811604) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980353213) (lf 8707709960891962720276) (lf 16980353213) (lf 16980353213)) (lf 1008913529116033048))) (node (node (node (lf 5033517067) (lf 102265521045562) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220161174) (lf 1008916274136809518) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101304993) (lf 105014769811498) (lf 15101304993) (lf 15101304993)) (node (lf 3326245) (lf 118761349333030) (lf 3326245) (lf 3326245))) (node (node (lf 10537345173) (lf 981868287690473488) (lf 10537345173) (lf 10537345173)) (node (lf 1614019) (lf 7896134307331279798330) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 1004418178912763974) (lf 16846250187) (lf 16846250187)) (node (lf 3490127) (lf 118760409989188) (lf 3490127) (lf 3490127))) (node (node (lf 88521223348365) (lf 6862891440528599253016) (lf 88521223348365) (lf 88521223348365)) (node (lf 15906611397) (lf 14497079391) (lf 15906611397) (lf 15906611397)) (node (lf 2039929) (lf 990868890009927692) (lf 2039929) (lf 2039929)) (lf 3473791)) (node (node (lf 30239724199943) (lf 85769423536156) (lf 30239724199943) (lf 30239724199943)) (node (lf 136903761928345) (lf 105013293416468) (lf 136903761928345) (lf 136903761928345)) (node (lf 2105535) (lf 3758407716) (lf 2105535) (lf 2105535)) (lf 981874339434151964)))) (node (node (node (node (lf 1335429) (lf 13086752814) (lf 1335429) (lf 1335429)) (node (lf 1548429) (lf 1134992876326354972) (lf 1548429) (lf 1548429)) (node (lf 9224371956933029675210) (lf 115455096930340) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 108856349229092) (lf 8657838145) (lf 8657838145))) (node (node (lf 10537246853) (lf 927851487487967304) (lf 10537246853) (lf 10537246853)) (node (lf 103916399648923) (lf 136347495825454) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990891) (lf 108864469516344) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 990895278289027128) (lf 3178809) (lf 3178809))) (node (node (lf 10330428900450345598996) (lf 119852807602192) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8486466157489772093634) (lf 1117015860944044096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943823) (lf 118761349439570) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 129756868477032) (lf 3408225) (lf 3408225))) (node (node (lf 188431) (lf 7600878297068635340824) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 909832137485139980) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 846758097832935444) (lf 16980599027) (lf 16980599027)) (lf 102265520603152))) (node (node (node (lf 2483200005) (lf 136350381572142) (lf 2483200005) (lf 2483200005)) (node (lf 92487031319406406267060242) (lf 1008892085954936860) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12839492374438441861148) (lf 122607492284454) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293453) (lf 990899676335603748) (lf 3293453) (lf 3293453))) (node (node (lf 1224996691971784716) (lf 981902379597906006) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1423205656064114716) (lf 8265042165009354391606) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7986815079) (lf 118759873044540) (lf 7986815079) (lf 7986815079)) (node (lf 3473729) (lf 120960775323704) (lf 3473729) (lf 3473729))) (node (node (lf 6107389979) (lf 1116994970222805008) (lf 6107389979) (lf 6107389979)) (node (lf 14564270277) (lf 1008916275210747976) (lf 14564270277) (lf 14564270277)) (node (lf 1990835) (lf 129756868477023) (lf 1990835) (lf 1990835)) (lf 3342701)) (node (node (lf 1564815) (lf 1134990677303099416) (lf 1564815) (lf 1564815)) (node (lf 6241689621) (lf 81370236092436) (lf 6241689621) (lf 6241689621)) (node (lf 114852675792889672121417788) (lf 945837291111645204) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 138551552344080))) (node (node (node (lf 13355835527) (lf 107214598438966) (lf 13355835527) (lf 13355835527)) (node (lf 31339772698647) (lf 1008908577555300398) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843423) (lf 6980100134) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 846774590507466790) (lf 3490077) (lf 3490077))) (node (node (lf 14161436819) (lf 1135030262339436640) (lf 14161436819) (lf 14161436819)) (node (lf 516143) (lf 9298276005921082507318) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 118760409915460) (lf 1925227) (lf 1925227)) (node (lf 3457353) (lf 118759873118268) (lf 3457353) (lf 3457353))) (node (node (lf 51131384569877) (lf 1135020364117164048) (lf 51131384569877) (lf 51131384569877)) (node (lf 1810635) (lf 1008926170815397978) (lf 1810635) (lf 1810635)) (node (lf 7986896951) (lf 8707529812508821061644) (lf 7986896951) (lf 7986896951)) (lf 3187075)) (node (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 8191327264458147414166) (lf 909808494965243924) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056863) (lf 882786897804951572) (lf 1056863) (lf 1056863)) (lf 89620667023388))) (node (node (node (lf 13624254603) (lf 1135009371618508858) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 981897974504865838) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 97862910672946) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 882798990016839722) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 1134990677302771728) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 1135009369001164858) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 108858631249990) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 7748542346939895201862) (lf 3342675) (lf 3342675))) (node (node (lf 103914386137229) (lf 9150287705672744402968) (lf 103914386137229) (lf 103914386137229)) (node (lf 1062970471896088716) (lf 1004384090159480844) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1693423836756623416) (lf 8707709956493916209164) (lf 1693423836756623416) (lf 1693423836756623416)) (lf 89620667195420)) (node (node (lf 10847144912192639614982) (lf 819740898383806492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1117012018962432152) (lf 1062930883168428052) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2056383) (lf 14495825956) (lf 2056383) (lf 2056383)) (lf 1008913529384468508)))) (node (node (node (node (lf 1335431) (lf 113254932701230) (lf 1335431) (lf 1335431)) (node (lf 25841409253391) (lf 900805694897848348) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 14967046180) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 6979780644) (lf 3162371) (lf 3162371))) (node (node (lf 1140973579) (lf 1008916280780783688) (lf 1140973579) (lf 1140973579)) (node (lf 7010609527555859234970) (lf 7379535399074901999670) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 14967046200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326265) (lf 118760409694264) (lf 3326265) (lf 3326265))) (node (node (lf 1261038684137005076) (lf 138546786975760) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8486466157489704943750) (lf 1135043453861691456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186217) (lf 1004423677276291154) (lf 70926084186217) (lf 70926084186217)) (lf 3514795)) (node (node (lf 1319067) (lf 819738702581776408) (lf 1319067) (lf 1319067)) (node (lf 6107586579) (lf 1004418175020449804) (lf 6107586579) (lf 6107586579)) (node (lf 16846315739) (lf 118757188206612) (lf 16846315739) (lf 16846315739)) (lf 109964249595920))) (node (node (node (lf 1220741) (lf 138546787147822) (lf 1220741) (lf 1220741)) (node (lf 12550824083) (lf 9298275991627431346204) (lf 12550824083) (lf 12550824083)) (node (lf 16980353243) (lf 107758515421222) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 118760543928356) (lf 3440913) (lf 3440913))) (node (node (lf 3422724115) (lf 1117010368419266646) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 8265069186607118663734) (lf 16980091067) (lf 16980091067)) (node (lf 6912794663) (lf 1062954528037240892) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 7305793462074738245692) (lf 3178821) (lf 3178821))) (node (node (lf 14698127515) (lf 117653516058640) (lf 14698127515) (lf 14698127515)) (node (lf 12175256455500754599946) (lf 1135017065582559304) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 1062970471157170268) (lf 16846315699) (lf 16846315699)) (lf 3441009)) (node (node (lf 4362346525) (lf 9298059816646293913624) (lf 4362346525) (lf 4362346525)) (node (lf 1761367) (lf 860280997248581652) (lf 1761367) (lf 1761367)) (node (lf 16980599005) (lf 1062930883168108564) (lf 16980599005) (lf 16980599005)) (lf 878304192119652376))) (node (node (node (lf 1253509) (lf 107214866481210) (lf 1253509) (lf 1253509)) (node (lf 65424633258023) (lf 109955995140142) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843297) (lf 105014769418282) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 909830483788398630) (lf 3473695) (lf 3473695))) (node (node (lf 1946329107) (lf 702645106632753168) (lf 1946329107) (lf 1946329107)) (node (lf 96718788228421268288241696) (lf 1008908577555349562) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 1004423676336767044) (lf 8255266891) (lf 8255266891)) (node (lf 3195211) (lf 972886384317087812) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663781805736280084) (lf 123152819290128) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624713357) (lf 9298276025712291807322) (lf 13624713357) (lf 13624713357)) (node (lf 16712130775) (lf 882782497342259212) (lf 16712130775) (lf 16712130775)) (lf 3416479)) (node (node (lf 417827) (lf 819740897712652316) (lf 417827) (lf 417827)) (node (lf 123709622509769) (lf 1004418175557320724) (lf 123709622509769) (lf 123709622509769)) (node (lf 974959) (lf 8707773011286746021908) (lf 974959) (lf 974959)) (lf 878304192388087836))) (node (node (node (lf 13624369291) (lf 117658683621440) (lf 13624369291) (lf 13624369291)) (node (lf 1405189058732695576) (lf 1135020364117164078) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 942183) (lf 909832140035276850) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 990910676686569514) (lf 3326251) (lf 3326251))) (node (node (lf 10268893331) (lf 900805692213133328) (lf 10268893331) (lf 10268893331)) (node (lf 1630279) (lf 981894675969933376) (lf 1630279) (lf 1630279)) (node (lf 1639371844329750628) (lf 1004418179181199434) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3359063) (lf 945864780378947654) (lf 3359063) (lf 3359063))) (node (node (lf 8117414157133615939732) (lf 83567179055128) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12322920488879339913230) (lf 105012756004876) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16712130777) (lf 882782499758440460) (lf 16712130777) (lf 16712130777)) (lf 119859854393379)) (node (node (lf 10994520702000933650442) (lf 9150404801462079504412) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 51133398278219) (lf 105014769303588) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 882798990016725028) (lf 1958079) (lf 1958079)) (lf 1116999920441557020))))))
set_option maxRecDepth 524288 in
private def p25318 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da437446a18ed21a82349c7690d251c3e39c870e8d5b1ce4356469b8e721a6a370c7490dc118d63a486348d331d6434c47238eae1c8a30fc7570c3d17963b785e48ed71dcc2f247678ed61792394c7710bc91c9e3b685e48e4b1d9c2f244858e4a1212391c7230909198e39484848cc31c9c242419d8cc2067232fc65f0339196e331819c8c5f196c0ce400f8c5e003a315c62b001d189e313800e8c47188c007461f8c3e003a14ac2d305290a46169829085270b4c149440788a2101a201c45108050f0e22983c2878b114c1e243c788a60f1a1bfc45506fd0cfe175833e86870bac1a1433d85d60cf27e4c44f08c91186227846088c7113c2314fbf839a3efa7d6c2d91f590bf617782fc9f0b116c7c24f9585b23e527cfc2f51f3d3f1e0e584669ec3185c7b04f8389c23e0a7b7c5411edd3f1625581ec9eb701547ad418585a60612186c2e906190e3622e838c882f116420b435385e60d4a136c2db04d909c616d8270874f0bd41d342a785b20a9a150c2d905410a7e16c829e875f0bd41d743a985ea0ea218ec2f106390f7622d83dc87b7116c1ed43d988b60f62135c2db04d509be16d826e8487078c121420b83c2082a18dc2f106350c5e178831686330bc418c43ad85ea0eb21eac45b07a90f5e22d83d688eb115c23a441f88b2107a20dc4590835106622c8418883b116420e4f9b85ea3e6a7a2c45b1e893d3616d8f4c9f871c64326c7510c99197632e819c8e0b1c7c38246958ea21a527e0c2db0ac2040c1374fbf889e185c2324f19828a3c627dec617086203847d38f691f6d3eee1558fb887570bd41d54fb988623ec27dbc1bf05563ed6099815e9f67183c2298faf07321c1c38487690ebe1c54380846503120f1232cc6bd0cb13ec60e68fa29f5f04dc2ca839908053eb62ce82a09c6f36747198d99076638da234c44f08d10bf602082fc9f570b6c081826a9f531c643a7c7510e9d3e9e22781c1086211921d5c54107553e9609d809102f50eae06b83aa9f47113c30b84651ec60b827d0c13507321002151c2d9054519fe357867e9f3f03341d64f9d9c8e0ec471a4f9b88b2116c1d3423383be08ca7ccc2f5019a0eaa7cbc3b51da13e562ce82a29b3b39246ce83b11b4139261db83b51c913ce617a83aa8d033ce43404f93814608a2152c2d905493e4609e81809f1f18142da4f8d894a13527c5c1dd00d6080a7c4c5f10bce160a7c3c6070b693e1608283d88cfb0bac270867d1f07077403782028d8b1c4c36246498e2619227c0c491092616a27bfc489091616a27bec1cb01463dee38d86418e86190405c4f798a260b5c05182269eef14843ae875f0e793dd630582de88cf113c30984669ee712ac26e81dd00d607b41008f350cc93dc603782008d131d5c3444f6f81ae0eba132c2d504c93d861688f609edb1ac47b5c7690d010576227846702ba3da638b86538ebe194a7b3c5990b2e127a7b2c5130a453d8e35c871d8e3e1c727b0c1cd05c506162ca81370521060e0c1819f03093d662428f590a0507ae25381ea861b12fc027830c804f009c75c4f5f83d219a27aec6c90d7d3d6e2468487065e0c6a7acc7310eae1c8a0f3c1d903cd07b60ec803303d93d5626d84fe8e67137427f462d839e04ba310c2fb0a061b0c0f4c7490e65009e25084b31c363a7c173803b004e07a4336862d0d8a0bea0f4ce1b09663a7c01d8f54804f009c70d84b31d3e00ec0ec84af1d761284246848706420c8c754805506360e0475684db0c4207a2013ce1b09663a7c01d82e709423d6417d8321004d3d6670d84b31d3e00ec2508f578d8a18b436ec66d1e351886336862d0d8a386c2598e9f00760b9c25086211b720bec2598e9f1d72123c2468487193a327c19083231d52015418d803f071200b4063812700c91886336862d0d8a199431086dd1c3612cc74f803b05ce3ae4250848d090e3d5c75682fb076e0c841918eb71d52015418d8379068201b41b58d6c9eaf12cc74f83b706ae3ada7aac4a11e353d362b5810f04dd009e0138f4d1d59009e0138c9d193e00d401c8d6d1b723d260398f48804f0b9c250848700ce009c00d84af1d763ae470d84db06463aa418d837906823d4e36e86211ea3199478d4f4d9e9a3aa41918eb89e9b121c013801b1e993d3e36e87570d7d3d361c0831a9e971b743ab86649e93006c009807100ca3d1e093812103713d162b5810f07b13d0e05c8f418eba1d7c31e46478cd61ce43234f3f811a3cf636e87570c653cc62bd85058c9e1c7c3a945018a0a11e428040c989b6140a063c0c9018e06e233bc27509a918c631886768ceb19d4367c7130d9d19e679886789e77179429187671e731da439d4f378eae1b72364c6210d913cd63ab86788e57137479a4005800a000426e82008de704140dc469f84fa18c434f46298c521bca312c6250e551a3e314868e8d97189436546f18dc21d24378468b85de0bf2339c6730eb21a2a79ac7310a0519f61a086e50cf93cce28186dd1e631d5c3984f2f8c0e148a796c7590ce51b9631686e48ce31d5c3384f2b8d1a19ee3a4867a9e5302ec793c71b1e4b1d0c320410d821204340164f238216041c0164101820203fc0164f21814602e2170c2d105c13ac674f83b11d610c7e18e838f063d3c7e0d081a903013c760d181ab03013c6e0ec81e89e3317bc2f382050549) (q (ReplayFast.packedGroup 6 0x438c557510185b20b3c4d282850506438c4d950ff85b643f6520827712fd2c6e87f8b1b21fa29aa87fc2d921fa2b8a58dc249186a30e45fd8c55094e079c335869b04f609541258c3b050a0a0c58d90fd8bde17f42c18c3917f6315425381e70cd61a6c13f81130cce189486b803f187a433c7c68c4321f701540324b1b986631545b582cf04222c6c62c851f21c543e632180b8a1ef14d42a650f5842e30ea879c0c1017e312c61a90f185b20b6c877c0d70a82090a86fc4dd21be30ca876c1e521d7436c04450e98002000c1018f2b0469439e7e2866903d212ac27f50e5963609dc55750e38a260894343876aa1c301ac04650df85b2135c26d820b0102311a86ec4dd1f15436e31a8668a1b312cc17e50d78bde17f486985829f1b0c8c25c8f8ca1ab0f247cc50d38966434619b82fca19f0c841988f8d0972310a866c03f09660cdc34550cb8a6a3e7a793cf27215943262898520a18f0b4c2c58724a18b068c0d59080a1871854801c1c9200514ee29f853aa18300dc0f250bf83a6041423a85e907b542f62a98574a08702b482150bb8292169c20d50098c12402285cc61b21613f767ee82e2a16f04cc2c58290a16b111430c90b38a1a0b0c2e850b183a211d2857c617215941660e59058a15b072c23442678ab203f413350ab81f6154c1e250a99e4600b411d826ea14f08fc15150a58a22148232ac7410ca92a8654f84cf154135560ab81591aa9428e08783dca143154c2bb40d181aa03440dc509f807e03d284ec13d057a05ea84dc58908523e1a84cc13d0549425e2178fb09fd702bc7f5507581fa41d284ac29321271a8c359506ba0d60bea7edc1cd1fb5424609e8f94a11f11240e88f90a11b07247bc86151ed6422e35882e2a0971c9482550899e4e02da827d04f016d1db622780fb0eda11a2815c1c1205541c6838815ea10f00fc0325085820e09aa841c09b05823e42840c09b02f541fe21781c7201141f608783daa0f704141ed5009a0123f2283cc2f505e6106283bc13d02fd41d62ac8264a03f0d3c0a3841c8dd7407c375507381fa15643ae4faf9f5e02e27c9c0b91f26057a838c6570d4d41be32c85b4a06f04d4201437d86fe0df425c9037068541b631c86c6a0d71354360c6250d81410616c9040a0d300fc3b4802ca0cf193435a82e2a0cb130c18e4ff38b363fca08fc1c101c2047c7d35063820604ba830c13f087a060282fc7090e2d4176170816120b7195c35c5059814a02da82bc3dd07aa04141fd5055827204ec016505381f20472828c5351f31413e792865ea09b1ce42d8504b8e76148208fcfc3023d41262f485f10ba1411e105821ca08b158c30050438a2a0df2820c5a1054614ee29d8600a07f1454113503d89aa40ee3128666a0731ae438e8468a06f1b94330503589e2082a819c5a5054940c62cd843b0ba140be30f8f509ff70ac47fd500b855e402a816c0a3016d40ae21990298c123f22813c2b1201d40960de84311f451bce22d86f2a047182c17085b720431ce435946d78dae1c6a80fc703078d40760e682a91f453f4e7e98520a037144c800c615200118fe326863ea03302ec7938468a02f3dac31d501583a611d2809cf2304e14046056837ea01f06fc2198fa2a01b169c20f500b8b1610cc30490098e2e1ce42da5007820609ba802c0a320070b847ee80b6a0033f843a385208cb319643b24fff820609c27fec34708313fee30582e09ff304fc20e4ff78a220df27fac6d90ec53fce1a3841c9fe312ac7f7cfc51fdb3d7c2814fd983823f627f5c34b01053fa67b582269fcf0d1c7f2c1490b4e10727f1c0e102bd3f860df8fdf8c2a0b827eec6430d713f6e30b82e09fb33f1c7b481609faf1d042914fd58a220c041bf47478d761d1a7e9cfcb08d13f4618083269f9f04d42c4839908053f367e48fcb8e3a1d127d9c75901713ebe374863a9f4302e43ac85229f273c9432a4f758b12100a7b8cf7b1f8d3ca617d87738d8a198233fc67f0cc51dc607d811a8edf1c9438a476d8c5e1c523b4c05100a606e23afcf291f8d1d760ce87288eb319143a34757814a02e2310c2e70c411d462a98fb282bb07040ae474988a23e82232c60f08c91d0e2288fae8cfb01bc33e471f85ae3e4a389c2d11ee91c362708f7083d707640f5422f83be08ba0f2c1d903c90b8e16882e2844f0b5c113420383ba080a100c1dd04010d1617583448d7b0724790430985d20c22133c2d504cd07de0ed81f683e7076c0f941f583b607d2114c2d704510d06175834084570b5c115422585ae08920ffc1dd03fd08de0ef8236846b077c11a423183be08c216fc2d105bd0b7616882dc863f0bc418f42fb85ce0bea185c2e906150c3e174830e87470bb41d1440188a21002202c45108090df622a837c8cb71af432d46bb8d7a1aea354c6bd0d511a1e35e86868c8b1af4322419d8e3e067237ec71f0df9195e38f86568ddf1c7c37746d98e3e1c32321c71f0c851abe38f86d88c9f1c7c327400f8d5e003a337c6af0cdd18e635786388d231abc348462b8e2618aa388c7130e2118de38986368deb1c4c37a47418e861d02376c7430dd91b5e3a186d68d071d0c34146fb8ea21bea381c7510e051b563a886d48e731d7c3ae47098ebe1c2237cc75f0df11a8e3af86a28e4b1da4392462f8ed218ba383c7690e0d1bfe3b486fe8dd3) (ReplayFast.packedGroup 6 0x15da886c2bf1f291b06239839489a71b0426950e981a23ce2851c04f03e9423e295852f05211b7631b86dc9e67166c20b4f2d86f20d025f7c06d01112e9e1fd855f07e50d0603684db0681188e7968622973715ac8514b8980da136c799834097070b148474b73840a051414f468f818a08d45c18f1a88f71a3c23d81e70cca3cd43448b728d1f08c4874868f0cd607925c2c47b1e3500265c2800904962e2223ecf1b03ee3cb43334009807612b478d86651e6a1a245d3910d1e6e19c41428b8704a20024119848108fe149429781f71736001c5f74009850a003400480c503ee2e6c23e853517df3e7c1fe8342974f0a141418b7304a22e1a5c8c53508123e7a5b9c231045e1204006820283f7446c0fd8b7297071a2433241f39706199478d847b08ee08cc33981f2970719c43448bee96e7085c5c541fba23601d40658285007612b410b8b8516e602fc0fd8b83170e094478d86650ce21a24119847f0a4a14bc0fb8b9b0092013c5c88ba105b20cc41e4831d1e721244011820a972f3fec31786b083f702fc256803b076a0edc5cd8ba7174214d45c3828504a23c6c33286710d123cdc119822f090211fc0f981f703f601240278b9106620f2418c83a706f20ff42048345172d448e1988064a0bb06fc82e51218cde447e256911d80763c6a88dc0cb04994466128827ca03316ac2814d218392185c80c4ce18d761d5203ac0cb181201d46014cdb807a43ea552c2350d231a44331468d876a3052274c6110aee1d5435d82e280eb2de410b807518020a1412882d905b63014126820f17fe0a0c552911502f2308410d85af185901d603a8c01050a094416c82db042e301412684e90a8e30545518ab107620aac610817913fd13a66028c0105b20b6c12685471546338414184e917fd01d62b78cdb043630041428251185a338460a852f018a0ec41198c210d1a05e40f48d210496301488a828317fe01d488bc489092e153288ac2d905b62a7455282b113e9348625485ab1a422ffc86ac4dd0a053486254807509ae140a670cc2d0bee17bc0d680cd0a6a0eb41b58c21083a31545ff8ce104961742670c2d905b6092c60285af05062a9266dc217049918c631886c697df07cc23f8232819743c40658c09182a092486a40cba1fe032c1248cdb17de43c41da8d2099b7032c6704be984ea09e44bd407585b201d2065c24901952f6e02a90f48197032c8788cdb17b62dcc1d8836b17d1336e06590f119b60ed45cd4d1b802a00740324cdba1e20ed41db836b1a35032e0f390f1199e0bb45c582850976076c332821b19ce083c63084dd0e4614940658bcb07660dac66d44e985b213a403a51138cde07aa7afc06d07fe0d0a27fcf5f09fd2dfe5bf8736a22301b41a0510f89ba136c6378c551a1544365c18c55172d442e29a8f38a21316bc19b5107954e09dc5825105892e082a881c0bf018230048788c14a20301ac0368c6118aa332287fd0ff094e129460450ff99c212b461344a189421cba065c2d905b6032c12150f5807e04ac19c8064a1e703ec85085058a0a046a871d0c90d021c7a7c6c03b1f1a3c6a836c03505f641b4870503ba07613427c6c6670c4a3e3286fc537048543561da8bb4a07b43c41248d21076a2fba03ac07504153d5e035808899e32dfc3314c599eae0bea62ac2d918a713cc040820a989f1c8c33281e6989713743914c4789c20d025e8cb9117a205546784c3d894e40f40f54bfb88aa02b40ce4b1b91c609d4473433789563c6c7af80c8850b0cdc5fd803b095a0a1462983b1189e312c78d866d0d8a0bec58d8c5496ff19bc78d44a18cde079a142c42109420a145fd836306d20dac1ab8c3d18b22dfc62384ad0076437c7e2806d0cca19b43348f370c6e07a41a1808d0a0604d40df82b11ff6310e82d815e986714d486a4bbb80da2dae336863701190c2625c8308963712845dd83231886435424990e2894343cc5fd803716d6128462983b7187a2c6c336864901ca05541b38b7e894330cc6278487094212cc62a8c3d076a312c8718b1b0cda1b145fd803705f5438e19083231886433e1e48f4180aa0c72619cc4f1636199c31286651e6e036c16c8363187a0ed4625853521e209342e7854d18aa15bc7c68c4307920e9c79c83fd0812008c00e8c47219e0c74248820b186630e603784e1068530d6036808c96d7036c61c8c4f21a630f41db83b518a6312c5b590f104992dae1238c35189e0a1413c827301c2044c8798bfb05b62c6c33286670d12189462a8b6b094e11fc29784d518960c847a0854921a230f47c68c430792435e23583f29e830b1c4ff4b6b850a091c61c8c3504e608ca58dd0c117f52abe259833505f90a161428aaf21e90a161428337987a12cc17e8337189d0a165bf8aaf17f631542538285006e3c6c33481e90cda18dc3328f3521e607641738b1b186601ac3158b6b18b2437c7b98f8b01560edc28190e109fe02242c58151187702e47a08f8696d72abc10c8c3a96372abc1068c3a955f0a1406d82a9049a43c46258aaf17f6315461c90f118960aa42538285006e3c6c336864921e6036c0d281ad05b62dfc0bd815313ee039413b83b5142a435c61e4aaf850a0ed41d98c3d06e2314a142cbbb1872315458d8c4f0ae215cc1248c35049630ec5b582d9059e0b6c09590ff220209dc54e82850506))) (q (ReplayFast.packedGroup 6 0x9c26a4c3e3217d34f615790b69a73167485a4d2f837e3fea691c1d120c1343e21f8ff28e1b07743864d0580760bea677ccef1a0a21dc15588009a0b0ab415887dc99df217444982af0fc1339603584dd0401316e2b5907c84cb15541324c599e163c541ff8f0e98a304fc20d4c4d80b20c62625c1a9034205f2624c44107593116260831a80af015c0dc4c41850a328c6378c890506094423d400980122e2a3e5c1c502351f263e487cb093d30de0df81c9038a237a618c0a5183343e435c4bfd8a2e127a5fcc0a321123f1a5f9c0a50a220dfa5f6c5370a992ef63a1905f08c52e060e0816093af09d413989d6954b183c8504077977a0ba423b845d06ba01145c08bfd1ede07642538c4d049230dc2978bed18822fcc5528f1b18b6199403b872297e700ec5fe4bed97da0d9c5c04bed86ba117689a8bf3094e2ef422b845b08ba0ed468c8f8d0ade306222ecbf3006e129c5f68cd91e3611742b78c3088bb199c31284a708ee115c22e8bf89863115c22d8c1987ea018c1f84bf397e644d460c4bf397da0ed46064bed86c6434c5f646cf8d9e19b25f6d1351a5e0ecc68c4bc9a26a0ecc8698d1880ef135c26d807718912ef65de8c44978300dc78d4bbd865e2dda23bc4bb08ee31425dcc45708b60fca23bc477177a12e4615913521a633bc1da8bc888ef04ac25d80db1a1e0d745c0845708b60fcc23b803b219a2f2223bc32108ee3c6c33686c517720d9c5e44bb988ee0bea5bbc45b08ba44ba552c35d06da2a92022cbb906ba2ddc0bb8bc1008a129c01d913303d52f5601d8c58808b2f5402284b3179d01de22c845d00ee0d4a022c32117aa2f3c022868a97830d9c5e7475f83961d7a5bec1dd0946312a5aecb5d14792a965be8365171d28ae062852f15490d76515835906b91b0e0ac808c86bb28ac0bb8bf31a462fb48a38bc109460d745e7803517aa1b0c17d4bed9a4628ac5f68d3d226a0ec45ef46c389ba01ac01a86c297f344dc26a4bf3986234146728bf917e634e2672cd23145605dc6728d3d86aa2f3a672c033094e34f417d8bd599ca0c8c5ea4d3d8d8e34ce3378fc49a4728ac6829147010a348a5aecb5d084e2d8a691c24b043934161ac8a2a994f1a2411846c388ae11643614c8d837a3e4a5eccf37068128ae5158bd91a4632340bb84a3194e341403684db1a6634f45f98c1e9a67115c22c866d0cd218dc6994d3d82ee323465384a31e3534165f98d048d871b1c36186391a6707a404685031a53053481f4ca7806600d41b18c0c991b3dbc6948177194e09246188c8d139a031429786650d1208cc1288c5a9a470da45154d0f89762ff25f3c1cd0c2e0b8c7b18fbe97b328ac5ec8be706c62f3c01a8177094a0c8c17d836917f201b436181e908ae1164687814d089a16ac0644d0f979e00d40bb84a5064633fe8a582fa99cb116c22e8321225d2f9e5f38c2b17a92ef625d8bbc9857116c22e9140979312ec6204b5588ae11741ca4a2b82ee28ac5d88b5517e634ba5aacbc900da02141bb8c2b16aa0ec466c8bf388ae116c095833907e52d5689a845708b6334c252803516aa2fca615c06d226a115c22d83ff0856334c252803517e7023468c86390d8e0bec190812b07e52f2689a8cff1a120ec46664bb18966011c19a868a96ab115c22c8431086a14345ad4a2ba26a02140d381af17da2f640be8bdf07fe28ac5fc84a309b63d7c373866f03da2ee2515ca2b02b208645e44a2b88ae1164517842f0a1a28d24e6c4a703d905de69989cd185612b401d817718b10c2e02784bf061505de0bb811308ae116c19083f31a6505de8688ce502ee34f48a481771a7a43446728f6f076e2fca0bbcd491456343c8688ce509b605dc22b845906d62ec4036803516aa11340a6913f17e63dbc69183991e7e0d0a8a5c6c70c7202325aac36b176216ac8688ce51456343c0368d490952136c0bb91350a06348c5aa8730a1a312cc8688d329f37116c22e8f9a9a9335241b48d3d06ca339489a91498762348a7cdc05506560c62638c497075d28ae22d84591456348c22e8c7106a6008c1d44c719456348c24b8f9a945728ac1ad8bb09457451c1ac80851856087401983591a9212ac8a38c7100d628ac0a686dd0119451e22c845d228b02042798352945728ac22b8459076234f48a1c5cf089940fe2d5844c96ab3cdc1cc8342939740842d949c188b611645ca41b5815a40fa0bbc45708b611644e08d3d139605dc5a981b51ede348c1ff83b11a1e28ae1aa8ce4836b06d40d38bf3025e0edc4e6d0d319c905de69e85f50bda116c22c842f084610c45aa8a2b139a0d9c1b68ce50ba244fc0bb8bf2939b116c69e842308b210c451581a7035e03bc0be49cb88ae116c22c89cb084627324e0c4212286116c22b89cd08ba27044e78511227a23b28a1c36319ca44fc5f9812b1a654506198912e96ab116c22c842316a944fe1da91351a4544f63098fc71f973f2c291513b8c6a189a89cc61505b93f5e7eb86b6a26f0c841ca5131a04216d27b7c45b08b23dba5bed13116fa2ec289ac5351f3544ce33686c505f53dbe06683a8972b0bd47b74b7d972a129417d86c70cde3c6c5be513180762df25cac45b08ba0c841918b95225f015418c512d8c321124858512b8b4e0524152512985620abc4d251278a5a162c11a5125889e10bc232911b9f52) (q (ReplayFast.packedGroup 6 0x72430a91dd98620b82340c5130a421a0411449a78c1a269a8edcfdd016d42d626790b48c8f00dc78d864701c947660e48ce09dd73bcc1d98eeaa3af14d41d350b5a16a148a2eac5110ba911f6139847ca14f06d482186ef0d0901de03b81769b130edc1da8d88961b020462990a700592b6e5068adb055e2c328d0c2ad1479196632c91a0a3ab184c3048b1ca38f2d5c5b1842d146d46ce59d8b010562287285ad0b50ae91d462118750958b08145624e51895a39420bcc179238d46a630791a8a29f070c8d950e58c1a439211ec5650479404628a90108dd7159437542418b420902221c59b088542462b5914e858b0b14848514180aa45028c6d18d22ad31161c38c44a3a7071c7e150ed806643b28e8c8bd073223228e7c07d0532034c0a551cd9d862f5471442fd89620bf2562c14523611c3607c80fb158919fe270867f0e193f363098fcd0a411d1e3a391aaa39708e47d651c99fbe1d1e3a38a04988f01bc6234e51895212947284ef5894e12ac2568ef4a38f010c8cf51c587f60fc408283dc95530aac554499784ea265a8a9c54122a543b603590eca31b184c7e54fd78c2a3f5c7f04aa9826641724bbc2771551141613b850492db25b44bb4ce18c22338417149d781a20ea24b6c27912d9269e2678522933b275c4d3827913391f4e8c687d2a38703844d851c1894e061a8d5c61505c52f562568bd4a31b46ac13c918ca37f071408c51af959a09cc4ea5039a0723d827d4c6131fa530f60e684698c2e11a47b18fda95f312ec61e4af58e8e3f7a567c0170052078c8d74a058c2a14824ffc5530785196632c82ad0562281232ccaf5055628ea2dbc58b026619642db497793fe09cc4bb49a793ae2b3a42cc9a704e62a8a3e9c8590fa5282657c82ad0562282257cca3f05562be24eec9dd04e62b5a552c60f1f522a928dec8fb129146ee0d481b101060402670cce10af146e602781f69fc710d47f148fb91f623f4157892ea36f068423a51a98c2246a247dc2ad056223ea8dac3e3025d46ce0e281bb11f946c615d82a495bb162456e51af81ea09328d6c13d05820a8a844d0891f91454e06b83ac963708e48ad82a2934b013c8a9492b807a0192490c92b163609e413b89209257251c47a8273125525b64b8827512d926464d28275132146ae8c682750f7546a63028b189d533aa475c83231d3d2166448827310b1469e15d823916e546961028082804f0fec01346d78dae0c9a8d1c03b006e374a16fc61105bd46865088adf055e2c62579c2ab15e5467e06680f494030ab450050e58c1e184458a499f933e09d44d94ad395a643928cecb03167a09e44dd44ed89da082a244c4870911466e58e8a13055e2b822bed1750af94666308861516791226244851a80e701cc03881b8a32f225443e88810fc6217c30284550aa646028cac1cf01de05fc02f805b027204ec01681e30499443611c915b2219464e01180f4a32307840f18883227e21728c7c2792299462e8c5864aa16f10e485d4241857a090485b51378aaa44da8c6c7c304ee212283ec2650d2641f2899c1bf05621c4c6709132a31704d431744978926125c28d514d81c2071415884350e261ad435c864d0cae4532282c0f90aaa14128c4c6a7052145ae21a916a9457077c5155187827a0af48c2c2390545460e0f1826ca29b453408d5181a18e162c157875b0b6945fe2298f6f0b1245f63848766a0e310d469e82af026641c25fec51917f945ee12082a2a2f310c407084631f873f0c08c408f899e023a8bbc04301e919ce3398234a2eb0bd417883d4847b08f4137408f84ea023a375c23d200d175605286ea8afb04341ed45798afa17542bc5173827e05f28b8c1c111f9457e1ed915f07a945be05686eb81fa1baa8b6c589026a45ae2da86598cb2057a375c3010ab21baa7fcc0fb0231110e2218ff8a27744ec04645058a0a15da8b4c60f08d1459e011801d0165459611c8f4ca2c703f41e251618c1210bc7e446eb8dd60dfa569c27904e62b4a8afc109075945766e98dd90646379a8adc1a904dd456620e841702863ce28abc61308d145563098460a2a712fc1875151829205041d6514f821e09c26c8c3e10b05361677883231e0536066c88d8106463612002c7310e6e3cd433780051e35428e25f90a29e9706fc15887128dbb1c24359418780661b747ab408b80661b7404541659e960d0a0b1c163030e05928a6c18f02bd452e20f844c939f2c0c55c82731375271e4e78301138d45260208064a283014c1ee513f82920a9a798c5551e623fca563c0fb01f22b1a89bc74f0aed44ce3028576a24b155407c875ca1d3183c871c1c708d1390e7288e43064638ea850c01321413f461f1907a8da70c047e883c70dfe1b4a36bc6d708d1434618083c6a17f0ce42358394811f15542bd408b811e00040454fa99f5211a285bc13d054542d63a7873ea143006c032507f80aa0c6a269c4d305f518c631882faa0fb1d2c2bb4a2b85da28aa347c52f0d1d418689a90e88edb071c3b6462189521882004c0cb00112ef62118bbca07f01ac361502d8c0a4492802c51321c53e362528f8c9ff7182483f4ff38386414a7e7c1c920092fe60e58bf88d830ce436040c9895203225fdc2d717f53e8e0e4902c9f27072c7d14f6f88563f3a3a4c42b0e91119622784649a0b12b46824f3f8216) (ReplayFast.packedGroup 6 0x2c69a821918362e44641803b095a002c69a8cb5194e321c6308f1b0cca1a2479a806b0506080c3478f830902345468082350a6a102405e83ac994f306c5c88c83196a002c69a803b050a06cc0db81a5035a2e8410a8c690506324e6538c9c990f34ac60d803b095a17dc0d68f1b07620edc3368d1517c618dc865903f083a31546344c61842231a2005c00b19062e4687882491a2a0ed45f1400b9836002c79a866509524472005cc1b18c231a4254803b1e3619a40f4800b010a0bdc0fd90d5049632d414185af0d1e3e0c6958d1517223402005cc6118d22e8460d806b006a13742548b6f050a06cc0db82cf034a06b47a88f3521ba3394145828d04423f147f7866d0c6e023464e825100153186630803b183531861068cb505b2314c68084a918c2083c5d08c1b18f301b426d8fc51fde19943368f370c6e0d0c04683fd055e432c3478d1498c3083465a82d918a6340417b8be323ea12a45d0806d02a6023431b866d1e36306a604c25122292f2e22d904493b72b4c4ed40bb807e484205ac0b5031602ea2bdc60d0d6a1adc3a7874123f215ea5d5c2d501f2196a37cc1a905450ef67e483bd0df21c5a5c5c60b026a10b482e4b79814a3ebc5f944059f92417c2024b6d85563f84099909493eb16848bd466383163fa439d462b8ac2160a311c5130c263f2c856456388160e9a27ecdbf076a3a9225ed1531735120e0e2906688ff03142b1447b894e079a004c00916f108ee0f0821c83ff12b42538ea283eb08ec13541158c4607d2061c03303ca19b431b86651e6a3394145828d043e030c12f825d011a1374255803303ca19a40f4866d0c6e3fc404481bd0e660674303872881871374255803303ca19b431b808d1fde002e01981e50cca3cd4672821f09ba12ac33481e90d1219c433781db030e1ccc0de8607018607dc005804d190e198a061c47f097a08cc39480c30339032e0658ca9041a318410c8ce709ba085c5c5910118123f143328f35040619a40f4866b0d361a241428f73043e088425580330592076c5b682cf05b6091c1258c791796324c145828d017e094411984830a52187c02681ff02a2045432341ff833a1ae439481ff15663f7c27e41ff8c16181413d40cb98120a1416c80cb18c2314c108820f1992339c5c584db09563f1488080331fde19b42d58637184a02345e5814d055e092488a8bab1925032e604828503b60b6416d81ff050631e487780cb199e440401982ed049214dc5e5824302a6030400a801d03ca1994336861f0c92013c0728cc319aa044c89141ff85b60b6423d8c7921de333c1768c09019600cc880828503b60794332866d1e6a07fc4fa81ef0c5602f486f49f58196092404282a905b206940d682db179605ec0a989f488f730241428d09192609440f3847908f5342660482850cca1a246498251194e000c1174cf5a1ba337e79a86651f89321e294875c984b00c40a9808c9757094463c4b779bd23bc41da8f10938307140e488f08d8b14548b742e985d2309222ec1dd00d6187a174c45d19be0d9c174445d895a00ec0bb8f1b0cda1b1417d832106462ddc67a42e9990e337c17483551a110ba66438cdf05d212ac1b28d4285d32eac0368c8719be3e6c67a82e90066076478d866d06ba2704315804f08ba05da643cbab226a347c1da835c9383030405f8c871382347a0a1c14301b13d8e8568f63235505fe09f81d1087a05fa918c4290e8540de2159036a45f028c82752278abe0f528c5c7090e0140868c5811a9977091c7a64bc7887e407a0a3c147244d2aae69385b2935f32ec65583b7178d139e2cf84e70839266e4d7827904ea266a4d7c9af04ee2aaa16fc5b520420b7a916c59f093e0d4420e513384ea44ca628c5330a6a3142914c1490b460eac914522b829248a62d382a29a4f1d9435d82e0893b349c1da8ce8891f123c24e854ca0df10d48378fe289cf0bcc25784e6a44f050c0164f3184ee3cc2806c1b107b9168e0a4900c8b3f167c2d1849ea44b011c34551938026464a19fc45508a20cfa273c4e7093d488e36583089e9f00d49098f4f05f548861e48ceca19f0cc4867521f88aa114403784e10689487610c8caaa437007407a521988a2113c2208447165d485e01f812b00c9485626e8fec867f1b3436486e10d7e0cfc00082faa42711542289212867b115422884db06790c2622a84530611484e036833ea423033401645638a5e08ca1d4c40d075a0ea42b1907aa41f136c1a1520d87d247ca653c25103ca11ec3328481194d19fe0ee867ea4170b6c2b086009b1b1c942d685209b0735ec6c183231b19482629e85390c01481e29985310c01327e0e491fc8b63162421485b0993b327c64e81b8a073185c81c52058c2a40e60e690388ab715742ad849ea407185435e87591ec9047617181970d6a193408e4ff3839209cc8338ff29fbb07247ee52018206074c7e08249025d3e860e480a50c2a14447d051ff97de3cf41a04fdd9fba02e28fec55309d104760e1811ca15b184c85651fb8c1a42b438c871b0e9e1d042ba91f98bbe148a8fbc2791ec147d604281faa3e7157c1ed5099857a426204bc0f3012e060a8f8c4e706a547be2618600896312c434551ed8c360fb423a51eb839247228f4c513134d479e0e482e0a3cb3f1486dd0db21c1478e04d844723c30b1c0778182a3bf)))) (q (q (ReplayFast.packedGroup 6 0x199433884bf1cd1217e0ec82f505de3b9c1798ee305ca14bc06287230c3e136c270806d10bd12fe02784bf03ee0944442c2491d11220633b884905e20bd41d88efb06463c3a43ecef906463c2a43cc6331e6e3d7a42fce7d1af6085477848498cee0bbc17888179dda3c041918f148fc737946e983b11bc11e761bc83948cef1e7433b8d6305de0bd41b587c39f3a392a33bc79d05ea0bbc64e82f30f3a39140368677006a0bc471f82f51c8e0b941778f9d1c96092470681df018a1f0c17d86bf0c3e013c6fb47c389520da4727479d97aa19da385cf07076a377233bc2ef1c6a0bc476f83c11dde3a7c73484b9094e079c33286670ce2189433b867c8df308e4136826b0be21be2351c8990732419a33ec4bf237118f621f8fee87830f0444a881705ae1e74051888d0cfa021431e8fef110a114435188890e161f8c0de813507220e4c05b904f10fa21e431d8bf30dd23bd23b3d00d07191c2e04d867c8d470f0444a863d1fde221433e8085111a205c3ce8bf9084e026c3f1463d8cfa0214446879d102e108431e8bf9111119f61e088950cfa222422291230782143444a463d87822254892888508a2223440b879d01460b5c21084490fc606f409a80b7209e18ec31e8bf31ed61c1c32988811ef205843a180fd03f20aa442f91cb109119f6351888d078222547f79123110a13dc211867c8d471e740e5888d102e028c2108f708cbb072c05b43c18d46197444483c10fc610842128f728d4719744448609102e1e7405181cb1f921c6c79286a3010a02da351c65d11121824385879d03963f2438b87390b6a0aa438a8f6b102e1a8c27b888d1ef207e410e46a38d462232376c1cb21111a8e32e88890d46108433e46a38cba22241e087e31a2a2214212867d902e144c88e879c8cbb205c33e865d111a181c35184f70f3a3ecc86446a387821f8c223809b224519f61e087e323c61f0c0e1879c87830f040de879c8783367c1e088910c0a1c2c33e881705ae3e6c37688891ca21d9c3518d3d045a1dac099865d05e60bd432d8bf3110203ec07e87c310923f544428439082e17c48034fd5902e0b5c1e088911f361814385867d0dda2224728876b1b3e04cc32e865b1faa2fcc140814d0b5610b48cb4fd58dda0e444444e5188aa0e4443e4d9f8dda22246cf81bb0f8639444408ef7820a4402728c3c11122181433e881705ae3e6c17a82f310be168c8bf88849b3f1c2c17a82f310be168c4428135078222443028f9b102e0b5c33e84510ed61bb4444865d0cb62fcc8bf888097e703dc17882f51736440442480f90f851c2e17982f50b16367a376c67d078222443028f9b102e0b5c17982f5089e07042198fc90e2a1c7439490c71b3d19f640b85131119197640b80a30f390f061e088890866070417982f50cba168c42f82af0b16402232ec3c11112070417882f5110a19744408b9b181221243e180f922f1197621981c10c123dbc82f8fc8878322347288881086a197444283c10f3919760a68e51110200ac00c82f1072210e443e9079033e47b41c987c301ea21e407083011bb50f062168589026a11440de88170146144c30382d705e20bcc17a8f6f073245fc38587091faa197434186ed055e0f047bc8bf30cfa3bda892c43b1fdd448e17782f306ed44760e58fcca2030bc417a83e307ad42563e685a30f7d419e17982f510c2168c44d505d85e20bd407c80fb20a7214c5cd88baa08b1e545cd87a49e0b183c2304ee185de0bc417a8f051dc20ec477f48d9a08a235430988d8a08b183430788d0a07f070c892500b8fb62e6c3f64fef85e60bd47994fe9a01640aa7eac7070eb63e1a7e5c10507ad3ebe2af91749f370bc417a85550aa621245cd88809ee734544424f519da63b641d88ec69e230bc417a810507ce0f5a786c1d323d93bd67ea88809ca3157c1f091749bd3110468a4d9f90be16242d188849a870bc417a8d3506463bf41da8dda9a6b3c4c1da8dea9a570bbc17a8f0d1dda0ed46f24d1f81360dda68ac13f20f1342684981849a03073c8b94ce78c0210445bf4cd584e2333e261856b1e8133260a291a49987184c26786d6996b130c2af8f4089c7138c27286009953142c284849e994f0b1c0c1440988121132503d19b194e281c1588af6994f0aac8d04c9d9c6a391c1da8d9e961b314c15d8b0c992714d41d64c878bf217ac2c14c839dea394471d84a31c71042608483d898f3157c1ec4c6997da0932630c03905f5134e25284bb09a5306e714824b1b3d3026082855f07d20f625f1c1cb22d12e86204915297230e046264b7fa4120eb25b7c5611ffd1a3e2188be68cf30aac7f0437384e61d1a1b7c5030cf23e0a0dbc27320a506ce5bf90d48187026c0c0400b8186320c005824917c5002e0058d2b0186320c87883b31a29002e00583630195030e60d80c30d1e06cc00580cb06de0dc410e41b396de06cc0198ba08367030c65a868f18d20a0c00580cb050a06cc2fb81b70bde06940d683730ba2327404d8c0896df06940618cb50d1e31a41418285036606dc0d68c928d1f1a3c019820f17411a3e16c8c531a0208443478d348d8701b4361468f818632d425591091e3634ac33686370956002c0658371174201b46128c7917c5030e10c82171742306c5b78285059e34d47e286651e6a0834634806b1ee6437411080c28017) (q (ReplayFast.packedGroup 6 0x1b8c89287b323c63bfc26788c908561fea3d4c2f305ea1ea42d187988c530bcc17a86288fd310bc5f34623899e188a3e8c3990f9b0f140c78f748f8f0e4c1c888968eff15dc13a83c08cef0bc417a8865173621122c9c8750cee20822a8c65b231648c2230c2ab05c10dee21c841685df11ac1bb408f893612342a6863d011e0dec23087b305a616543e38393088a04dc30c842b0b2639c42a881d305de11d22a8c59508a20b4c45088990c1a14442a9917d0e850bbe169808f06f6165423087c7072604dc2228593085600842a887b305de0bd47748ef3099e47422c9c42b029a11443d9802b05de006417882f517363bdc2c980f501c21dfc6a18dd48f8f118404787b3088a0e4c3e38e7123c61fec3f287ed099e0c0477047c7811e0e4c3d1cef71ce11e4630684cf1e611dfe450879f1096183428880a5207d1bde17782f30a1a347a2c9c4510f661f443dd87c50c1a14442678f3a88c3023c23083910b1f1ecc3f487a323c60e4c89683f70f8e225c45883bf0c1a133c798884c88c30dec04787b300420bbc17982f508c210ac22283931162225c2678c591de6154687a8d4288c30e4404744078732229a1bdc7b31192183404782f105ea11141c983910f52226c45484cf1dc20c0445b8b9b1dee214479887cc811f1ecc17882f511b2023c46888c90ea2108c45e8b9b10ae118438c874f078206262aa82750aed023e46c85ab05a61ecc172808f0efe23143ff844f10521ea428981cb215a188c38a8fa9098e132c392858f0b263d62047c8d905a61ecc17882f508a2165409b808f1bb2206c39287290c761cec38286d90aa222b437b8853173622ec1cc89ff080e0f141bd818901721eb237bc45111b2206c3d98dd90e521c143b5865b11761eb41ca8d9f1e221f3c0e18baa8cb70e648b1455190360e3c4d3889e811f2364047859508a20b4c3d98751084633c42aa84050e4a1c5478244058a261e42047c1370b2a0b4c0e58bbd0f6642b438a8707039611442d58423080a100c1ce808f0efa15442aa87250a2620922a8d0ad0e361d0438a82e50dee1c94290913d0aa2136c2658f58811f42b4390871503960bc417a808f0dee1c942a783dd01ee196c0518c4e8def144c627408fa15a1c542aa87250a22144c85687190e9e1bdc04783c090eb144428a8834907309d47b047ff85e20bd42a9855517091ece3ff88a311aa20e47be87b28fff228c46a87ff1196108c46c84608fff21d46f487fe90eb228c46a863d11ba10bc17a82f30b4621d42c581c1055e4022451c393093612342a688a3224a232c1c888b3117e39c6010801900c922fe17882f51dee22fc18083991df611ac77e842b23c61ffa3b3c33900051a4e17882f305ea17c42f9876684cb1eb46cf845111021a4c3178e7104ca04dc11682c510d939c63fb88810f5a04d46cf862e9cd7212c26788568f77126c2468499092a0bc417a85530aaa1f245cd87ba9ca3072c7bd4de7a26234ba6eec2bb047209326ecc2f105ea154c2aa90529ba70af483b4d9f814620c2695c2f305ea425268ac2af1f69213617882f5109a2e6c4534cf185e20bd48224c4f85e20bd44048b9b1049310e17882f50aa615548054bf3a3ee0f025c5c09b194d2e1645b8b9b10a1230e8268716912b186c23a489185622e2a11ac52f046922260e7817b110b06a4097488185ae20c242fc3012021212630a85229037144c41846f790420e3c40d46e59886479a371c49b091a153233bc513116118a643285a3116d12fe0df813502bd0e8e2c4860b0b690e8603684e104050e7e8498d3c873706bc300437585de0bd41ba8d2b07660edc773437585de0bd43f143078ac209b2182c2510ce219f211ac0c5050608d47958f82860704f414f40c99d920c8c76b40038cee000c17782f11d51000e00180190cee0c8401080648007000c1788677060600ec256830501923c6c335869b0226126c24682f105ea15342b7830706463bec73583b5223237641248e8c860f3c3c73883b52232379c1248e90860b0bc4179887c819316ac001867705e20c1418380c90e6e19bc88f8302860f0bc478183231e2d0c162e684be860738fc1918e4c801f114c22883a280070b9417782f105e60bd476f8ee31dce38d4001839f001e35ec181888d009e39a2181c2ef1111003e17a82ef1dce000c1ce84bf1c6a07641798ee305ca0dd477884ab09b622446274003860a0bbc71a81d905ea3b9c1798ee305e23b7c33b82e5060e3bc425584db0006003c00088910606198437a86e507460c041a243038a5e2212007c2ef0cee38d41838ef109560c1417282f11dbe0bcc77182f51dce000c26d800f1e36001c332889110be2212001c4db0956003400183a11e36212433283031e6e0d12183c369097d0c1625f82ef07360da4778400f83b20c1c1828301001e187c37b866511290c1e0ec834511021b9c37183070cde18a444acb850745220600786e706890e6e1778e3523460bcc771849b091a12ac26d8f1b0cd207a41cd90190a990e6e17782f31dc60bd47738e3523460b947d7854711222124297839b073a3a2446188b7048e168c761888110c9224617782f11dbe12e4777488d83b200cc036902e91030ab41e0484983b212ac26d8cf0897f0bbc42488811c6a0bbc25f8889894e3bba25fc2f505de3b9c1d98dd31d620bbc1788edf03ce) (ReplayFast.packedGroup 6 0x1e240e280ef0f09174e0f1824d01b616ec156860b0b1607842d984f7043a026c042823b055a182c7e7878887d7007c00b90b907d601922ddc2ad0c16162c0f081bf1a5e04cc35c86b30cae1ce40ad82650b6516460f1885b049a03bc2c845b983c60c1a2c9c03521c1164642382b10fb1163e0f181e105420a7c2f8915a8b1b13dc10e426589ee09922bbc1052419097e792875684bb0a3412e825f0eb915463fa82ab10d5137e3cd879705561e2224dc42f1f9912660e491aa892b0ab48f344658ab2154211dc815047620f423282b1055a1f5c181880c88cb20cc11d883d102a185424a87d706060b1c40684650b1616cc3b286bb227220540f1824d01de1ee42478273060e201224ac23b107a205424a8827091a0f7a24ac815106608ec41e8615054e20342c584351bcd12363b286bb1a5d0f7e21683a28607078c0f082c1060508ee16488330f1a20541ef861523ce1ae4321850d0476021405a447f8a1a026c11d43df902a078c0f082a91f5a203415587d70a8e20dc1ef87b901de09321efc815038a09e43c68f63193e47644168823099e44b41ef881888d30b2410e446583c213dc04d821c854f0524153440783c6078415f8fac880b16ec2e985b886ff0c0437486ff06fe177c86844038afe16043004401967628742168b2e87eb333c7ff43c5876e0ed475943c38aba13121e0c60b22620b7217ac42b086a10c45ad42f3838206fc0de8942854f078c0f085a7054d0bc60df81bd0f35023e00181b1015e02c405d812e805735c41918d6a80330fb49004003811e0f04001801907da00ac46888350f6242bc38d8f250d7900ae015859305e900ae01583c1039a455c38d8f2505e20bcc17a850f080a0e3404e80b885eb00ac1e081cd22ae1c6c3a08f2508d21c542278615011e0bd400c8c0905a22dbc2a383c307ea1af43d283c50f6d0fd601583c1039a455c38d87410e2a11a42278615011e0bd400c8c0905a2209442083c58ab236321e1c8091efa1e521dcc5590cb500ae001808f00320fb43d68d9f0782072441882f5181222ec229881b0c2a0b4424d802b025602e45b7863b1e4a214c7b586b701fa15647bc91e70cbe1c940fc82a9049a04c42c291b10485006600c83211ce10dd67bd90ae803300643b387c507821e7c047800307da227c0e5846906ea151c452437585520ab415888610fca03bc09e81cf21010b960fc8265810a0872010c69108fd00663b380210032044c03242378d7a405c38f422b8d32199a08fc61b07d6160a08dc2d1026a2e5a06fc56104e1023e3d980df05ca0bd4179808f0b46047c06f8237038e1ecc30784070236310c115911b08c9046e04786e3058a08b42ce82f505e6168c06f8237038e1ecc08d918704ca214435c84230e3a1192132c23701be2fcc3d9411b8c1e155407c907c811f047c06f8237038e1ecc3078113080e1b8c04787df04ca18f422588690846119438c864d0e9e0ee408d80db06ea0fd41df86770aaa15da1dcc0df0f660b9613c83c084cb037c04780f901f619da08fc7b301be0f0413c87b3046e183c08f80de846f0f0420387ad1b3e037c0e186e30c7a2314047886d0b3a41743d988810c2209e411b87f7230e214c132908a846f114435140df8dc6188c371863d080e037c115c22b084610c43f8422b8fee10ac46240df8b1e101c3d980df0456018c3e7422b8c1e11947d381cb0f15037e11580df011e0e643d484070dc618f44628f7d105108ae38c874f078a1ecc203858f0806183c24d848d0932125417882f5046d037e38a87070e321c0c371863d0b1e0c84203808f0f66037c3bd886d0fbe21a43df860f206e3c442ec858d0b2221941e1874f0df61ecc172840081bf1c643a7858f080e1ecc24d848d0932125417882f50456100c30780df046f1f243dd8b9b0fa615da06fc7b3080e163c11584030c1e1c5438387190642023c78886290fda40dc2ec858d0b221df43a786fb011e1ecc17282f105ea15d42bb83bb0772129406f803905f61afc1e086890e4609d411b84b9109e08e474544038f9e3c4445d422b8e2a1c1c38c874f0df61c0c371863d0b1e0c8420387b305ca154c1e1822b0f021fdc4628749206e137c2e9858d080315d41dd83b90972129401c8f28845708ac0478d2b078b018c2c7422b8b1e0c843d985530e321d3c3078703078615d425c87150e0e0f140c784030b1a176c20084df032e3dac37d82e507760ee401c84a505f61afc39181db03ba08ac3bc458f8b1e1b8c311c44b0ded163e2c7878b080e1fdc3d98be30e321d3c3078c4305e20bd400183f117361dfc3ed458f880e163c1f880028b1f39c420387b305e20bcc17a8b9b020a0f742a785f90b1e108446c8395071a02741e081bf0c4639ac13a8be71fba1eb2311c40711b21ecc2ba8ce10ea609d438e885322aa215a2c7c2f105ea39c408283dd0bd2101c1ca86930b1e101c04787b310da218443887990c4620422c7d0b30dc5101e203858f07be000a351c0e12041163e3d184078d46101c37191250f660bd41c887c7088a163c45488b10856133c78944078d461b8c8928391080e22a2351c6e3224a1fec222839323a21a8c3d984cf1dc20c043d28fa107811a8e04786a28ff71fec371808f072634e443047fb8dc6023c3fd83011a7221923fdc32105e20bd477d83f705ea0bc477d846b1dfa))) (q (q (ReplayFast.packedGroup 6 0xc854447f800641a21f5c0031ecd0f7e0018f228203000c080410d80060432016c00300590e6e001849e86bf133c85e416183c6058442342e383c63eaa15fc1ad07350a3e0e482e2851b182c24a428b85620f7a144c51310910a1e0e68f6284cb14f42b14223894e2f0210fc1cd138107d608381f483fb185c8ea41f1857e472a0ebc2af0b6d07060dd917882c710b48b6415b83763f8a002c4ab0009007e29a9060802f007c23f8016822f09e481c40a78c3240c200fc1e3002e029c30c801f159e074c126844521ea11d2053c117014e1f840f181e1002e3eb4443888b0476143410e808509be10c45fc411783c6078400b8fad014e15440ad823b02c60aac437851309be045c41c854710e5058e05381e303c2005c7d6823b0ff2144c2a8815b09be045c41c85470ff9056e0b1815b110d058e0ad888b02b6029c0f181e1002e3eb442384df03c63d3443f81e1002e3eb4149861304760b5c051876d02c33eac3e0415b814e058c0f181e1002e3eb411d82d70aa2113c0e0861702b61f743ec87f90512144c8ab87150e4a153c136415b83c6078400b8fad014e154430b81c104760aac437851302b613dc7e9415b83c6078400b8fad014e0aac2a8821d0862021411d886f17f2137a053c16104ca029c4238617002e08ec0f0850d043a02147e78792814f09940e0816303c6078400b8fad03ae1f740fe885d0476029c10f861703c6078400b8fad0a1a087404290030f2d029e11d8fdb03e21ae40c880a30156029c32b815a83fb078c0f080171f5a08ec289886e83af09940e0844f02c608ec16b81e303ae395c14581fd0a26088c4458fdb0d7206741298e5883fb078c0eb8e5702c60a34145823b03fa09940e0844f05ae0a3c11482870d0a1a0c0ce82610bc90a3e00b850d0476058c0568df1002e16ac0f0821d1cc612ac28187310e6e3cdc3378c47223e397c1af8e5c83e33f6c7b6822883af058c11d81fd04ca070422780170b560b5c0f181d70442087c0f883eb1c06123c30b8fdb0d621614099828f0a1a1ddc3928e870aae12ac7ac45859fb61ae40f1823b0382113c16b819d04ae3a02247c1e303c2005c7d687e105261e6c445850d043a02142188fd887d708ec10f8221089e0b5c145828704b907060e681c10fc10a1e30b861311150996132823b110e1eac46780a32185099600b81e1010a143410e4161850e221c3fa81e31e9a22e422981bf03c2005c7d6886b026608ec286821d010a1eac05181610d72479c308830711a5058600b823b05ae078c32b819d02c203dc132428783c6078400b8fad050e04c4149850d043a02147ed86b90c860fac3ee8789026e41643f78d0f0fcd0fae09881e303c2005c7d68133026a1e5c43390591a1e218a149c85d02661f82143c23b050e028c3cd823b050e028c3c4823b02c60a1c7ed86b90cae087c05380ab0146062c0adcdf103c6395c00b85ab03ae0784286821d1cc6021426e84ab02b61dd428180bf006e07a43134287802e14340f1801703c20874042829308420a1a149c29307d61f847c9878887d7113c0f1823b05ae070431780f704d50a4e32886b117020a4a181c51323910a4e7ed87e084cb09bc210904882c7058c13288870fea08ec3d588cf1ef23db433c426582c608ec0f082930f361f8444580a3037a184c7bc86851ed6190c39d80b704ca4322149c23b03c2073414987890ff2028c2898f790d0a3dac321873b016e09945024293802e08ec0f181e1055604cc7298e731fb61ac47b586a10526176c2ca822701461e9c73a82510a1a10fc3c98287a09209b20b1c1e303c2005c7d6823b0fba21ac42e81c10f2e028c43785131ef21a1408b871d0c863f6c7e38159016d045e35b87410d72190c11d81e1140a09947d140298b0a16242c59190802f08ec16b81e30052078400b824d050e045c449879b1116217405185130c0e0a9c150829f0b1e0c0c44190cb0b0a04c442387e108a20bc4839887f01ea30242474117850e078c126823b02c6045c2dd85130c2a078c0f08cef053e04c41508585049a0a9c865858f04760b5c014801701ea123c2c88c0907d6174c0df82b10f6a230405190728ba708ec16b87890fd6028c0e490728b771fe415888da880b1ac47b586b905ae028c0e4871f04c606721f5c45308a222d208bc0db03c60c0c077879710de1ef424781c9060e210c13980f923561ad4326811682c70a1c0f1824d02c60c0c0778877091e425c1f5886a82c70a1c0f1824d01b6058c46d87b510ee200430a91e7054e1ae44668657085612fa0b1c49b0d721acc32b87390b7610d40f0840504ca058a2ddc7dd0ff20a9c84d87ee8937182c8f38d2f0f110a1e0f1824d01b608ec0f0849b1126236c3da85130c2a072414391e70d72195c2dd88010266056c042821d09ee47222ddc49b0f6a236c449861503c6093414391e70d6a19340e480db01de1f54247830710b603e41398116850f224c0e4823b01460a0416b81e319de03bc3ea848f060e216c07c8273211a46ac14182870d7231dc0ce449b8502078c126823b03c216ec3cd888b0a26174c67780ef0f82123c0e1809b043a13dc1f5849b110d174e2dd888b0c0e162c0f1824d01b6174c3f082f1026645aa2e9c1e3049a03bc3e0848f1ff6221c1f5c44707d516ee0f1824d01b6182c15685bb0ba61d9435d91e705c2) (ReplayFast.packedGroup 6 0x1f623eed03b03d51e261ae87888fb708e480347d98bda15323ebc03b1ab51f5601c8d4a8ec3159c262440188021d842188a228847108c51a47d3890e124c2a6435380fe051c1a9440f881e11323e7d09107ed1f26080802d018e04ba3e3c40512f11f163e289bd132a09d44d541118abe04423e2d10704e609e455d47c1869213d23dfc27514851ef65ae8433084a28c22b5c56b09bd1eee3c290a08f73361478b47b78b4e44fa271c4e30b511ece2fd8f388b97155489945c38b86172a2d0c7b31abd139627285a107351ed65e5856707351ece6b083231ac91e5e3cb8b1e87a72ab41e98b168f63071c47347af8bf641822e5c5cb03711eb62b4856507351eae0a3841c8f5315544cc44ef89de06e23d3d1d321c51e9670a8e1f0646385a3d1ce4d1c6a0c8c71f47a19c2a38741db8d9487a709dc4d8405980b20f4a3cfc07901651e6e5258273131904a676a83b71b91048e0918129034d1e66494827312891e5e5598277136d1e561d98ec08f2737cc6fc83b11be91e367208e2f076238f23c5c23f00591e2608881a68de7073c3794785824a04b40d3478194be260413c8a728eff156c0d3407385b208fc039802c8c5b0404316477d9246253c13a893a821b04341ee477b819e04423bccb6b03c91dde569899f13b51dd6585827315811dbe85d8c528edb2c0413a8ab682cb136c0b2447f80fe01ec23f4297852e0a6410e476989de0d4a20ac415057d14062d7850086df13741b7433780660cda3b3c147069e020a3b0c433084a286a0a2c1450283050401643d387a641923a4c0af07291cee89591528877186421d84748e6f0f44205840d03720114622472b8c32111423a46f7886a3e3a374c1d3020a46d2371cfab0d4b42441d546a382ce069a0f3c07d034d015e25581e6808b011402b44c1808a1302314c0450c51100e022840289c701142714699808a339a349c04516fd180602289d680e7011403945fb808a48222f6c045240d14ee022920a88ff01147a34477808a14ea068c04501a1116e022847e88af0114820435d808a1da2174c0451e91031e02280c68373011430041a7808a06e20bbce0d04a237da03bc53904dd0116022832116a9011603b8045226a34641da81a705d20d741b58ba4808b0ce4022845708b60fc460f8bd500ed0116349856f00ee17b42fd81770b0611dc252812b008a00e483546938bda17ec5dc858289c343ac4e640778d2601dc34c8b8e80ef1a4c66c869309c20d74018807689c301b403584e080ef44d43498cd3018230ac6638077009e05dc0ed82ed0c3e19941118c0c8d33069c1b582e88d27069c1b182e88beb31c41a944e1999a451c6314459921224042128902835f138451141a7834e11641d9835d21a60d9c5d241a788b20ec41d985f5034e17b421081af0ba2092c5e744598bea069c2f68421035e174489a845919a60edc1258bde88b344d45e4836706ba2e7a0d7c50d034f069c22b845905ea06bc2118429147506be22c845705ea28d42178a2e834f0b1c21081a7035e030a339c44721710f1e2ac907505260f1c297867321451a1621a85b48cb7026c0c145178a32145c12e44e19402282a202d12912de0ab44b842a78ec61b643b087030fa10a4e2ac916284bb15242a1839a8477138443c86c28237090c123912a805300a408d8017059208ec00b82a9072230f446b423b802e0b2444940298236005c154839100521eac3cd8fb108660b1c3c4402980520724349865a805300a4467801705520b1c15387f8805308ec05190f9002e0aa435c8fdf110e005c15486b91fbe08ec05185130d0a08a47bc86a70c0e113c11d80a305ae005c16382bb0fc200a442e8293080a34f412e88468d27072c0e1888723c61f0233bd2151f89196e0e581bd0fe9126e05185d285e3072c131c0a31ef2098687c868484bf30e479b872a82c30aa461e411b84be046c0b080170552196c3f391df0fc1097e0b0865b0f11058611d811b0a26126c0b087a10f2e19dc3da8607026608ec0568455002e0aa40f182f10f360b8435c86b117f63dac86380f70452153c131826f0f25058600b82c90236126c0a6869310ba224c43d829308aa181c2c581bd0476028c28982d70d32097c0b086a50cbe17941308d3c8d33115411d80a305ae1a6442380f904be197a34cc4550476028c16b81e31e9a21fc12f80fb0cbd1a4e00b811b055208ec30a8691a3ce1ae432186bc89370aec00b440584760b5c0f18f4d0b7221fc44785530ede2f8a153c4331f62222a08dc65b115e19dc46d87f90476145422a811b118e0a9c437858b0266222c3d787f9037a08ec28a8455002e0aa416b81e30c16126c35c86b117f61c9407b854f080a09bc42a411b8f5e1fe40de823b0146005c15482d7026a1624445860b0936046c35880f70e4a153c202827110a919de16480168cb70b1c00b433b8676429a02bc05900ad19460a485a70576461231ec1490b4e42ec1d582a28c5311fc0be40b1816200b2313c2070a960e6a311c095012204322e9c1cb1ee116ee4f189f7141a1b1450745b78b12109439287152051167e0e185919f66269a260c4c123dd000e0018b0c8b1f000c65440bb800602ea273c00309cd1616001922c8ac7000c2cf41478006051a2adc00320a9155e001855a8aa3000c8dd44df8006404a24fc003232912560018bfc891f)) (q (ReplayFast.packedGroup 6 0xf243b04977862a0f6a4b9c1ab12ed210e16a82d1154d15b64b982b1135513c62788d55108513c66e48d7302aa3b5223bc47709e206e229cc4bb03ed0f461e884c30a7215b23fbc0ff0fed0ea66a483a91f95267e260831c8af3133c2bc44bd897a3d3215fc5c70b7e0afa4cecb41160e09d455e4795876e1e524ccc4b32449139600b84e4932f3a841e28dba932b107c2f988a892f31444800489fa1222dbc1f847b1943a30f450545f5913e0f7203fc0d500fe104c2fa457b899e15ea10fc21f0f6125c610f89710386250a4bbc1b101b202c245bc8b712c125c610f87b113611ea62a987a88f63072c3d8407180e202ca4b7cc3712e125b64cb89ac92d30ecc74e4947889e114c22a8b44846b086411a4901836208f2458c0d9033e04ba14fc4291201050614f8b73028122a60dc84c50ac508d61b2823490f33b5476783b31b9108d619c821110f214342578bed21ee0c841ac823490f30ce40148c870a86163c438c32f0785128625384a109a9031e8c980c701e91e663cc88f28eeb251c3ba484180fa2102410c2791041146628c88b0909b117c42646778c36224a1e3c5a510e103f607e83c684ef09dc89b45b788a216da313c4ab0ced000e0f0800280e7078c0394407880e189a273c4af09cd108e21188a8884b21e451c8a3f084a28ca4a7c09b22ed251e13c8976926f01ac3bc479b8f3629aa494c8dd02b2055c6a6477980661de243cc8790866109c5af48dd9b5e3a5c0aa8d6691b73b7c33e8e68913f17a444f48d9839645c2272c4e50549235e136826b0bd246da46ad1bd11f624e41558908819f074c06743bd885e0ef244cc899128d03260648ec291a7133c50348d182e205a41ae48cf88e2187220acecb1db20c8c76243cd879a0f2c20a48cd872244ba465c055065e3112464c205047e2062453c5e9114e130c18f48c787220c62462c2ab14a5176e2ed8fcc90f321e45b248c383a2111c84148c1888e2e2a45fc16b002122f60488095005920ce7cb8ec48feb06ac0d1817a835f06bc3fa883305020abc0d748bb96062cfc1588a1e9173133c8fd48b7886625a2426d1a90c12184c5b340b1815e02c211ad1cd046a2f5442648b59afa35441d98d78916703846ed48b1862a1d820b9c89f07b105ae0b9816b034d22be6e88d51074236aa1e0c2ad07811fd63fa8b06915b38ac5ea8ec48a7b04141ec85e9114d0a86895915305420a7c29e9150883304fc20c48a9947610a451748a78be217e43da48a585ae48ba451c3691e1908d67238e011c8a08d470646758cea19f2450c00d1849227e2f885f90bfa1ed239dc73b21dd226e7158d9702aa357244cc9370556241a435c2390fb617c4150476d8eda2ce2424c9f904ea288222bc457109221aa44bd0ef0b4e454a3d6c7ad1ffd079e03c81e690d7115c43548938abe3642447c277153922361fb90910f89222e0e58f7b21c5221e58389bf04e62af2441c60b15551ff63fe8b1889e30a6c2784881a1220fca43fc94f04f223a243dc96d13ee25c413b8a1490f310b45ac44fd89fa3ad243bcbd51c391e2e562878b0541042612190ef021113fe25584ff1e3521d62fd83a690e708b48384871840e46c2424c20707351f1e4f68a570556299a063c0b3018d101620287c7136e0aac4d445a994122122115c27f04563c6a278c4f10b51016602c838c90df158458d486d9c362f5474f4415882a069a18bd091062e3134261827090d740cc1cd40118022486a434c6a521dd219e067824290cb10b44ad48638a263ea2430d0e516c1217621182f51421108e17a842f084521264248ae3055e2c7a385c70b1dc504a60948ec290b70ecc7734825904a0c723dbc7b7041a48aa42bc85315b52156723852f1c19214e1588af290a31ce47c3484f9bfe08d4718484d9d123b9c77182351cf9212e271817a9093282450a4847906a3c6a412cf81098105d60d4882482db05d40b681a68ff3051c20f4769805a033e06787f88eb317f42f785828c57186c31546938b7e166c3b48376882b105434945ed8eb24292277c4970bd913ae27584ee908b324c63c4835807620d2421cd8b02a63792420c299107b4414121448f8ac2123a41bc431085e288a3eac0350fa920d601980371aa120ce1588ad89063078406b90ef105b081401648299dda2f5472548278be217cc26241d7886a075a2b2c26d0aca1532412c1a102f51ef622f87bc854f10a4153408f8346023a411c6050a090dce0e28372904307148fe40778a8201da40dc4ab21a906263088188823714dc08d435f8c1a0d7a3f0c60f1f4d14fe29f87e085fb0cd417e481980c2017440ac02900591b960de86e4822b076c08a4811837641ba175c2eb11190dce28983728cff0bac33f43a981aa0ea2247d183091d18b60e78fa50c592036877912b17290b7e30282de901309ac13881e30f5920168c184de90032d044df8279160d1ffe13c827513450f4e4ce83d28ffb27641398ad08ff72adc4dc827316011fe606981a68fef03a409747138c16272c38947f585562bb2349c0d10d251fc630488c31f911fbe1918ebc8f6b1ed40dc44e3827e138a3f6c5f30ba11fae07580f30059138e0d682bf027a138a16ec61105b91f9e07880e90059138601984e08ab7005c0c08183007e156a3f2c14708311f8614e80d304851f7e257854c801300240fd47d9895e) (ReplayFast.packedGroup 6 0x541258247176a300412883a10462303c19186310cf908c6065833104620fda1d0c01504962ed400582850976032c2b7817b06420c8c6078d1b04620fcc885846b1c6d08c61e4868c835b032c00580150bee17fc5ea8321035a0fec1f985490a8600a41ca820d0a321f041cd41ad8196002401a800b17aa07ac336863706460c8400a824b019600d404281ad0cee0834042839108d644bc6328bd121c106b600a82c704960b6c43d846b17a20ddc16481a58fa623620bdc4a520d50056065841f0422005410d82111806328c62f8c8f170e00ec0f586651e6a05ec8788c9b07620da4650417b98ea0a0c1d08359193104560fd8075170d005687f80cb002a32f4613803b1e3619943448115207a032a08acc6f050a32246208251050612041184015883e032c29280150012275c126823521e206940d6808502f628c428682d90b52234c0d74015802a149414284bb083e13dc06582e705b206940d682db0eb20fb4004812b010a00d40bd8a1b21e214dc1218547017a28c432c8267140e42b4431871b1e4a02e404f80a10229149620f85250bde0024126875921ea02140d281ad00220da40c045ef8a4a107c065828505b20b6c12682350f8a421c3bb832300aa133c6568c7d18ca09441418aa28a4b107c16c82db046a346c86f4015883e0b642ff85ef034a0b6c2fe8009010a149444c89050ade14dc2a38243002a0074124884b14660a1460289cb06420192519c2d911a9241616d8920913343c4004808501960b640d281ad05b6002c095817b1466018c3be8a311132133c4824a33a1e20b642a388d514632f141da8cb28a4b107c292800b143704ac126452585b6248411a90a1002e17fc2fe824d0a8627e402a84c50b1d107e005800905b2021410e8c53083e32fc6028caf02ca286c65c441f819643fc00482d9010a0874629837705b2021410e8c530a4a28d423581a5035a05ec2fb82db146643c429b841f0486113401185ab0416135c85f8379146128d66168d1117ea054c4db4a33810a0b6410e8c530a4a0932518cb891fe23042292c5251a8a30b45ea832300162f6c67c45258a4a301465781651972002c50dc46b068514961248285001604ac50d8525221e309c6858ca31fe226dc12885ab029a0abc88a4a1b807e300463f8bd5136e0c840a68d1b01e9149614284bb006a0b9c0ed8a1b182201b426d8a3105f618844d686bf055e3cdc3918a2b241e149460a83fd1f3d28c6191800b17b6303a50dc03f17aa0c84191800b0256286c4db814d0022485a50dd0fb19d5002650d8008945306f43998ce521ba164c86a84350c0e345432a8f64943701d40fd4a158792442a507cdc1141b372c501c3b11b8d25de4bb8dcf1aae05646f6497792ee055c0a98d8e92ef35dc0aa8eda92e32b6c4a2ca29055a280a2dcc28306dd08a6484842b12b9009628982288037009400d44df8b72137a0b2c4ab02c91eb62548f5485c70b8c3d643a987c60ea2174c07505d1071e21781c691b30cbc4a247b580821ed202cc5f900b121062b389768fab0bdc3ea476792e2087e22f821e8d47034c420469382de01d43514267839a236207ec0fd04cd115e00b84568ceb16f4349401b80361d9a2dbc6090b6d0c2e33a830a941305242d391b09403356c5ea8d6889bf158426f4929810a1bb20e3c1c72051179616a86050aaa17920ddc1bb037a06fc47348dd925223746b781531b75130e1ec83d709860c6a4ffc5490d15185e30b860f0c222c0230bcb390c2e2c1232ecf270cb927e63f3908693ef3e2464384f4928b0e0483f43ff87fe097a0b2c06d1f8a059426d89b7085a3fc249ad1130dcd24164828935055625124edc3e123e51ef63de91c690cb10cc43249d9821609aa03ac07513af04ac00542c1a21e351203ac0751a36253a03ac3670642032c0428bd500e9048e0958d1b12560fec8bb805300a2074435140e7839e03bc073812f039e00a4160909d1f4a025408040e7827a0b64014812301ce073c09e82c12101048e1f783ed0729039e07380ed02451da60a383ac83c7078c62a80810ed1272e0198af886873f1433686370cca3cdc01984db00da0d0c7f8808d07fa34a24e0c4791e35268e0d181b1025d1ed602a832b00c91d46667826c8c6b00fc095919e8c4701ac33d863503d2437404682af21a9112e3da899e859b0f6400b862302e9011e2258046858b365470a83b51c31011e4e0809b0a1a112c12482c5059a011c10e833798a60dda137c54b0a8a0e6a023c50d01360b344d180470136112c12484b30d160d548668329059a08740fc90491e3e0f6c22184490b560b142a380ef04de0cdc1e98777124242b438a8f6b1ef21e6c5f4899b149e1d4453143379d76386c75683371ad92706166865a937b0e448a241238162048a224c50d059a112489684730136060409d8b830c3217442cc9046936f00cc5dd81ec800b001440d405983620162393c0b1100a14ee2fc8ccf0719044629d81108af715ec24c47098e36065c320459f8146144c2cf411d8386184413c811d1fb91c06052875706fe18ea0c9c5530b120e6485587010e061c2439381931ee926c626e8202935b00d467f47d5906a1f521cfc39f1a5d0a2657a828893530b1c2ad410d8abe04323f6ceb11d6d17ae2f587ec8e771e741a046a58d4a1cea4d1c44b030502ce02880b28ec3))))) (q (q (q (ReplayFast.packedGroup 6 0x5f6194845508a205f20d1c32908aa11440d1817d83a205f409f86cc83472abc6628329189600e422a8451089e2cbc592889d18a204fc680817d0346104425782648823161424a849110820e342fa83fb0822100a366c391164511e690983459e7a30d2196c455089e0cb41c9838f144d0cb622a844f14320e4450e432980720d14194832d08f21b843668c0a8dc31154228844f164610e459246cd868a0ca41c08ccb0c7e1b0e1b48ce888f300e41a2832908f233a46058cdd1f8a19b43888437049632aa23cc3450652302c01983450652337423c92130dce18e4361921c865b00e41a28329065a335a194c32913310d161a28bb1198910de228844f02b216bc21b434597620d14132c26519d10d165d88ce306120d1423cc35919950d1636686e10da219bc22a845100da0d1423c873684cb338c18486d10cde128c39b403980722dd41328b8d06ca26645d9835506420ca45cc8b93175e1d6c19e400f8a5e0314007426597462ebc1328bd516f5099601c8b7506420c8c3968b92807300e45d48aaf076e2e3201cc03906c62e3201cc3b500722e745d18baf08d612941b4835717662e6419e8f370d7e0bec19083231726232c1e4826508060fc2349c05300a21a4a022c32d00891d6e91186de8eb33f14605407f88aa114c4d2404587920e0418c894700fe11cc022473783da302a399c6f30d551cbe1ac921319951cb602a92168de73d7418446eb86460c22367c0350d5712a417d430f89721154229804f1e361b3c187463f88aa0d0469986e689070f8c7c2907b03a6186c2418f0c85830b0431f81188d3b162c56e46998392476a119c02900be016c119468d808a0c62345c0ef058e07be444803d03dd1a260cb82c08c670b24375840710d518b61b3850d088a186416485d11a7212cc1c9868b002618b2318c4ab1fda3c6a316c5990b82411a148c133052118a67ff806489b313645b640098012219a313c0090f75048e004812288ff002423f461f801223420f3c00903cd112e004844a8c0300244cf45ff8012265223bc00908ed17f600487d8818f002406345fb801222a22fbc009114d0f3600483cc8bdf002445f416b801205aa29ec0090a79170e00488748ae70024412452d80121eca0b6c00902d913ae00484ea89df0024277452580121e2227fc0090f91134e00485c2898300243c2449780121bca241c0090e6d0116004804489030024260445b801218a2201c0090805108e0048698883f002430040d1801203421d0c00908b50d76004835c837300240dc41a78012069a199c0090f5d0bd600481670fd605bc02242db85ea108a16ccf39059f002424b85fa836712ac0d942c1838602e20dbc1c5036d0ade004803f08b6049c07a4143874a050a142c00903ce1f22119c009039e1dfa118c00900be1f22117cddd234e1f9a110c2730e25080e15d86f8803f00241e4801e83f7029405189e7118a2b6a0f9c347071907be014862c83bb078441641bb8c6618dc79a866d13823e2a0d6c283095616bc26e82b70d561ab479a866b0406000478d41879b2e061c6e081ad1b9e0d9c1aa83631a9e37140b28dca830f061c6e683211b2e37240ee81bb141a1a9412641dd8646370c46583211b9200ec0dd8dcb03ba41fc8978761140507761bc83811b8a24d40d68dcf0682083c6a741bb835a373c235836b072a353c1bc83571f8a37145ec8664835b00246e68d97094e086c6a782111b5201ac0ee8033046a3c6c6d1866505fa37041738dc906d206b405e80231a36187c0968a0f009e03446e18389016506b66cb8dcd1b820da45ea8a0f064614d479c83c91b85061e5ea8d96819f00240678d1a828b39547c18e668017016c02f81448013002c86c8008822b120c3e540cb8eea25b44e4400b80120ccc00540758376453c4b7402d80b6017c0164015895a00d478d866d0cd207a431b86651e6a061c51485928013002400a81fb00ea2eb200ac015001243fc61380cb006a045488f86650cda19a479a863703d206b46a2820d18de061c51490e0822b005410c80cb006a002400a8c2716e20aa41428d450582091c64480bf223e13fc1db8ff10cca181c344912719463e1c128875b03e608cc11785130a52431a004c009022a002460180cb035a32945ea8fc506420c8c332800b192e3cdc02a90f517860ed41db8c9b19420f241ab912f1e5a32620d6c2190029002600a8219001206b400a820d00c6044c14280cb094a0b9c16c82db006a07bc005812b04422da46168bff176a147c28e806b09ba440c1238c0104a208c413e84cf0ae22a844d683b723021882118c06b050a12ec16786970d3a3cd45be845d0c9218dc4d885290a5a012c02680e51eae04cc0de875c844306b40658035050a018c00a820d03de044c0f58bd50cca19b433584cf1e6a18dc34d91190442091c142911918ba189c03589b121c20e7c13f4221848e322a0f7c035050a12ec25284d300160c8c095823109a215bc2b8857303de07ac33686690c6e07a41108c73177e1eb41db8c6706ae31b2110c0350e6643845fa8cf902aa0ed469f8d2508d60f241f841ef806a0b9c14282db16d230b45ff8bb500d61ccc88187310e6a117479a8637076e33944d890e1184208840f785cf23022b52118c72f0e5a19bc0f4911f185a1ccc5ff41ad802a08640d680cb001200d4142800b094a) (q (ReplayFast.packedGroup 6 0x343467e826524410b0601c8087006a075a15bc00f0072021c01a847917ad04e6076838f001e021c17b84510bae113c6258377070a0e041a383b3165e2d5c4ad813923e6316c5ac8ac9099e3cc411989d282731144076844f068e2d5c1c78b2f07660e041c28383001e312c2f185e10bae0adc09c82c1216a2d62160c55f0b02108c1ee42b788a2113c4ad85d7092e274c5888ff3097a2b22110c2190305075e23c8d02834b003c04382f717ee12741d28d37142a33ec0ccc3231a8d03b6227845508a22d2400780ed06ae0d644a38087033206945f583b117ba2f941d28a1517a609945f841a5889e11542288b49128e021c1db83b51a3a34b41d28a1519e6099469d4199801e021c5fb83b71a8103b6228844f08aa2d244a3800f010e0bdc2ee818d08862d4422083770306340427b82a9138a32ec5848221157d003e0cc82b7034a036c04382f70bba06540c685d7089e003c29a8f990752075c1c7802901da0c441bb842105820aa418785b50ec61d9432b86bb02be0b84508430f832a175c2278a3b12c61b9458c42c183320c3c0cc800f034a021c17b831106ee075c29a8f99056e0e3c01480ed0752113c16086590072021c01a847919610c4600783a9033206941b48fe503ae00a429a824b010e0bdc15b8f99071e03b4227831081db033429a8441027e03b41bb84af0496139c78f8f1d062a10420ebc3a9001e14d47cc8199056e069406d808705ee177422a818d089e2d442098fe506ee092457884f71e9a2afc0eb8a2701de2c244e285bd055a1c4a0ebc18d0bae075a209c44f056e11540cc80db0bba06540c685d70882289c160916b05520c3a1d4c199034a021c17b843f0a1a0dda076c49701da02c2189c54b0929003e0d282b70332168c227800f1e66106412583118cb20c4a007c199034a168c15b8039010e00d42278369087e1104160832d0fe628ec51b8479010e0be40d2824905ce33f46898c81001e14bc27c86f50cc2132468642c1833210fc21082b701b617740ca818d0bae113c160815f0ca6195c35987630b6a2d8c7f08b1885830664220843f056e113c32c419988a2113c15b831113a6036c0c6819903360b044ad4311856e1144227845316a6432c2f185e10bae30245ac831107ce2cbc85a8b568623432c0d280390492340c68b8c8524261bc400742b788aa1144229831107220adc8658b4307c63f2c7c28567072641fa15bc393056d0c3e124922a856f0c441c8802923c6074c18785351f3203341f18105069e10ec3e987df049641fc1d482b707ab079c10e430f834a0c441c880db0872168c8f18f33082e0c3c2f883e31f090d3e2af848286230e4c0148311088e464c00889f88623092c1c880db08aa11440c6819903360c444e182c112a50c460d2808705ee0ddc1c884551fca348c18983110a1a25c2189c087007232c4603921322421b9a188c50d10ad0696188839106220d641ab824901b6092c1a780a71a4648ac187831307aa3c340d243d5802219dc3e9839306350c4e06d83590622092c1a780a71a460924915830f06ae0c4c6a48010861f177422a8195031a175c2298a25168e0c3c577434f937a0872189c31106ae0c4c1c990868627092c00b845508a2114c6a487e7069e2d0a188c58507aa113c20d845508a22d241a788ab07660c4c3f384550836113c1ea83b30622128c55f845116920d3445580db138a097428243d5889e106c22a84a3157e11445a48357069e22ac1d980db0b0a141c1ea80cd082617044e285050abe00fc2be45c1824e0e822dec455089e09cc584458588360e52282c44f08aa2d3c0c685d70a09141e22a818d0bae113c1f383e5138a14145a744a3876610de1248f4c88370ecc228844f0702106c1a390cb17362b2220dc41b068e432a20dc38106ae0ecc06d83d5068e0e041d980db08a206340cc819b089e0e3c4ad841b07ba041416089d2883704ac5d343d588a206342eb844f07aa489c1eb8fcb0be206a420d8b590a0a274a1d9c45108a6113c4a3834716a50c3e157916a84cb00e4043803506461cca043caaf010d068e5eb8bf70c7e2eda0becd030c7e34da043cce3010e33a401c817d0cd61d620bec70f010e33a401c817d198a302c2518033061d05f60d1808784ca337401c8cd702fa021c6628c0b0066129c187c30f187d021e19082ff064a1b6c32283b302562f340188155031a066c1ac872f19961b9c03686390172021a1d9c055076633441e488c707e50ece1d992171799068e1328cdd02fa0c8401c8ce9086e32ac0d188d90a0e17042e48480834700e40d18ce88a0f325422a844f070223648978317187e1f4c33b8abf048e094463d444b996a160a194c4af0b8a141c2de844a84cb1b0c01c83570347332c31f8c0a82fb05f41c7826500720ca4557817d03461154228818d0336175c2278b4912aa11040c182a9161230648f34265872605f20d1cbcd07261154227838f144e054c2ee85d702aa11542278cdd1956173c5a885b50eca1aec6978b0882fb1154229844f02fa2ca41c88b2082fb0ca45578bcd007205f40d18cdd02aa0cb20d1c45508a2068c1c884391645068e0be844f155e0ca45e68039143a054c65585cf16760d5c6658369242633a459b86e709f6302c337884682fb4864557845508a2113c0d1817d165e2c9444e8c51027e0e0418a84e706ed) (ReplayFast.packedGroup 6 0x3ab475c8e9f094a3adc70d89b7076e056400f824b1d29106601d8e1a878b3aa4436422186c60d541b3822082e3265c1e2896882d305a40b881a6882f0f843394413859e3e62205c6110c162d9a01cc389007101ce01e8072853f00dc8844229845210d414f43dd88160f72208c2d505a20b4c54e440f8f5226842ac89d0842712ac4db401f803e084c6df401f881e35341b5801e881f13dc207401f882636cc20c8db1082e007c2088db8803f084c6df8dbb003e35346ca81651b69104e20c84131b61106600f8d4d1b2a36ec1b28dbf02ca0d546da44178642365419a8bd51b61007e1b38db11b760ec46db8db9082636cc06a812d003d104e6de8323082d084e10982fd1b61084e17b836906da0d646da8d951a9a36ec6d884ad223e26dc33288dd08563cdc61c82131b4d103e2078db108260c8420bcbd51b29104e6de840f1b6200d46df8d9503d6199479b8bd5064636cc6dc8085082236d41bb834108d61e72208c8cb00aa0d5c1c088d91b760c643b083b11b6d103e6df835506c636d46dd81651b29102e4c88279111d0f7642c8ae2876716fc2e381b887531e6c5f490fc870f03ec0e187008707405c3ab433f833e221219ec011210d0cb611a821c862712a433686690c6e07a42c9843521a90c46095805100a617ba187c35507190afe15f840e8613489c29a915e85f727dc12e42f98c1e197217ac05107190b2e0ca86b085871164432895d084e258a160c38501650ade8a0892a84cb125405942219c363adc75d8d6d02ca3ab2007c00f0bc9064e0078192842b003c45241d7801e1d720d2c00f2095068e00790c6833b003c827419b801e197a0ccc00f03390656007862e831b003c3b5417d801e1ca20bcc00f0e4904e62a2831281db0b2c24f408780a6421a03fc3890785011641b8b3b086a287201cc4c30631003e03f80ed094a00e460e803b1ea6003c1ad8d03243e0cf4043403981da01fc01c800f008a04e45e990f502561a4c008413981da00e403f8045001e0edc09c4045801e011402a835b01aa43d4096836d003e05f40bc8e4882fb2fac1d88bdc803f0ce400f41798446199479b83b71a0e0cf46a040ed80fe00e46988cf7008a015469d90f5076e2fc203fc03900fe434c6628c0b00aa03b487a86e7179a19bc1118ce2808700a4021817d02f2467c23a82f50bd215f20bec1d303a2467a09cc36b19e503561978cda810f34dc10a8c6a80ff021c66b403981aa003c01c821b010e05f201cc139010e01fc06a81390646343419e86df0d9600e20bec19919d103b6007836d06b633a419e8cca81ab0354043800f06da0d6c674807f99960cf436f86cb00fd035607684a501aa1baa09cc35b001d03b65ea8c2881ab003c364833f0d7e34141ad8c12810f0d9c007407f80fe30fa022c36b001d00e6375807f18ad003e06a8357010e003c1db8d2d076a34740228cf31a760c8c18486d10cde088c611400f801e021c5f58be507622f740228bd300722fc2022c04501a900e604384a5007200d419186f305f50356076800f010e035468383b717ad0356076813901aa11cc01c80ed24263cdc35f800f010e05f45f583b117ba2fc42528f4f06420c8c00f8bd282fb03b404383b7076a347469d80d508e603b404384a518c20c841918cf3003f0f248978389003d04e600780871a5a0edc5f240ed81aa10e406a846b0072021c01a81d701aa003c2ee845508a206542eb845301da0aa42e7839116962d0c40886e9138503b606a846b001e2f9401c8153196d0356007808700721154228844f01da04e451782c3165e0be406a817d06d2450c22685ab031a054c5eb8b8917ed063622a8cc1171232c20bec0d5089e114409c80ed145e021c00782f704420ddc10c89ae81ab04e4228844f01da28bc22a8b4900720e141ab817d02aa0adc0708535075a274c69680d5098105f609c8451089e021c1618b2f001e11545a4838117a60c8c5f8413982720da41ab800f0072068c0be813906d20d5c04382f7007212741da8cfd0c7e305a0bec13906d20d5c0768453089e0e5c0be8a2d065a069418782c082fb04e41b48357001e00e40d182c3072a021c01c815306220be4161813906d20d5c210818d08161034007808705ee00e4423817d0cca3cdc9098d131a1a09946768389070e0f24260840307ed063601c8087006a177422a818d0336175c6098c2f23fe2e247a185b486230b0c09c843f06d20d5c21080390bba175c2278b3b0622054c2da87650d7634bc58042c381da003c0438321071e0cb45ea82c318390c46007808700722f5c5fb84a91e9d0b0e2278455128e0f9c4e280e1176d0ade043803902aa0ed468e4221801e00e40a9815917d504e6076800f007211542278139068e0d645138b4d072a2c241908221056e2fdc0aa8d40856f11542278b5101da289c0078039010e00d417b85dd0d56188436384dd0cde2db457882c3135e054c0ac911f1b41088622a844f01da289c2ee85d71a5e0ac435987390d0904e6076808705ee17742eb844f06ee3f9427b850d0cb204e41108b63162a12342d942218bc640042f185dd0bae113c58c8f770b6504e62f1844f120628dc8f58a1081db003c0768369044103b6076838f029a021c17b845108a6113c09c8357088248645a982b7076a0b041878d47093a0c8c1e48cfa861f00e4043803508f2))) (q (ReplayFast.packedGroup 6 0xcc766816500da136c5f78c3506823d54281920f037a04d4288815f0caa3cba2f2c029007a083c3c545dda2ba055440b45db8872407a063c0c7030d088602f81d30441171e2e38a1f0bb6151c45d45db966e3ec42198547167d171e59b80e70a8e2ba459f85a3855a30f22cec94d029a46640768fcf0556165645d845115d111860df84608abb162c37b44b9849209aa251c3f721610fe622f861701da1e0452f8c3d1222040c15483f901de08cc251849e87f3297c11789e5055607c4528422f85521be40d741d7805208ba076c4b903ae03b4023884881db157425c87c503ae0fe407685948837021420d40ed81da111425c43f9859212e2076c4b90592075c3e284b901da21242ae859d0c5a34e445682ab07f116760eb87c5097203b4424855d0b2b1db47d882ab0ad20fe22aec4b903ae1f14210855d01da21222aec55d08621db22aec4b903ae10ac164850d014e157225cc4b91339157655a8275166512e63be81d70b2a028c25c855d109116563df8a728973075c3e2809b0971107630581c923b90cee321875683af297c58187c509ce144c582860d154e15543e2877d108611ec505859515b20aec2b4899d03ae2bfc19d876d1efa40aa0ebc589026a075a19dca090292169c21c839103f2107419d8afa8b2b210c3be8aa7160a1554306851308f6282c09981d70b162c1c164850d0efa144c582860d154e1554421847b141604cc0eb859515fe029c3b684310935075e051818d03ae1a1c12b871e8ad300a4005859d1f2912e68f184a923c215a43b6447b837a072450543cf897212ec73241e5a23e079423d80331afd0cc619881b9079e168a2dfc4a70fb91536496894904e623da11dce1106ca38141b68d59006a0d64704806d094a0da47078211043237ec7018159047626b41db8e0b0bba364c6198e0c89a7018c86c440d93f609cc4ba43f995b22bac13a8a9e82fb15540be416d89a605b422643ada1220eac8428f388653176c3f843098e92020a16ec273149909f62af8308847b0b7435a874f0311043e8f4802504ae09f206ac0d511960cbc02a80290652179430e85fc81ab035419780550bca17b41c083770a9a0c7419785ed071210840008d1b021e16fc3bb410f821e3d1411e83ad081a31241fc45bf87a6248424d83a88a9b01542438493062a15342e385bf0c0117b619783948bcb0cbc850805501aa0e447ad831b0926153430c86750901178e30387968bc311341ab87f88bbb38441918e0687473fd41d145d78fde3aaa2e9c3691d41167611f859d158a00b21c6c34907190f6687b854d0a620f622cdc59b178d173e30985130a46198c8c642e5858e0872147c0a3051e1a6417286b082e305c400f456597da15922e4c2490f6d1106220865a8b8b0ddc1a383948b8317b43ab45bd87e600022dac1cb21c61c243d345b3897605ea2d1c0550c0115665568559161d079e09681e7005907be07781ee891f0d6c1c64095812a024424745918dba0a322c6c1990d4d1616099815a8afb144c2c8456988424072251c4210945159e051855d837a306469745458c5a111419bcd390a1a0cdc23442e59ed60b941134535960a0ac451045079f6e3da47df43118622485a282c0b91e4a066a27fc93d11d609cc49244e588f6447c8608dd6878304cc2c581d680cb01940f5839481a3069c068876886270a9441384e4859f0af437c42938b160f0207ec4411fcd031683a8293018a03f20e0c313059d065e0e081970ba5139e04d84bd858e12a607781750fea08ca251c09d12521fd220dc5130d061d047bc841b1409127629b8008892f0e041bb448d93a609cc564445188a21f6a00dc55d0b05004e009801a86e31f541b8440b8c2a102a241c4ef0735031e55787951065004600880c6832710a40c94111822206e223cc02913f1050600b8140879b0f341994459847209aa22ac61f0021114e2298deb1bae0ec46f144539dd60edc69a44518ad218ca0adcd2f0562416c0ad4407899e15d42ef89a683e3151488681f10ad2101a227c6dd1a5d110e0e884471f2110ee0e481c31365106e0fc858c88330b847ef886087f307540d340878242021a1e2c3c50faa43641b843c58faa0cd41b841b3805206cc1ca4371906a357c0188d9886970724187432b87f20002167c2cf07590c4e8b380d0861f182c69383a285eb1ef420084cf08490a160b28e2c8507321c1e1426582560ce401f831100c9088602d84fe83d7015417a41e1872a0d2c1c641b381620c3a01cc3fb000100de13382f31421003601482648003000401c8eb68003003410b8e95041e39e410d8ebb1c3616bc40d87311e6a06cc00080371362007c14182491d0906ce70d800d041e39e410d81b31d7500e601c8371001900e674f8419001a083c73c821b1d76137410b8e951c3618c42d7836b1d6d00361898211001a0c84110832b10d90036189820d1d2a08446b68eb91c363aec25581e1006607ac3368637044201541e280650226003400f81270242079c14280bb00710f1670d8041007e3a7c00f83b702a63adc10983571d59088611083c4801b054c612800d0c8d0c4e75c8e790626106c6b68ebb09ba439c70d43139ada39e420d8ebb09ba386c253803303d64704332866d0cd23cd431b90e1037a0884311863121ba339474f858b01460c4c61d441b85fa0db41b483591ada) (q (ReplayFast.packedGroup 6 0x3a84184820d1d262abc1798ea50b5e385401981ff1d4607b4045866d0cd619a431b86ad03d2023428080690a3e3f7415c43099c2a00cc1798ea523ca39da109ce1505e63a941ab82131d350bce70a8ea3043608446b48e77006601ac10c8e93139a19b431b82f301190bf61ce872285e7086c6b481590ba50b5624a81ee85870f8c80a42c181ba44ea110c615044103fe07f88b0835306a44a042678be6099a0f7c9a303dd0afe28684e2854b0aec29e428f855e15720f3c12503cd058e0e4816280f701ec1604271914601fa133c5f1057d08c655780c883f707ec46a41ef80b608c20c9c6050325078619991670a5906ee3a481e082fb0b540be407f846a01fa01bc2f304ce0a3c01b41ab879a2e6a0d4c399127d05ce6bd8e351dde272c734414188aa421a03fc17300fe08640d48f8903de044c286821b04220da417e835902820cfc18482a5005a02f412686a510f206bc5038e3708a61f8c26684f10c8d05060b9807f0432016c0d48f8900be0da41ac840d03de143410884f701b609240a082db1daa196446a8a070396126c19489f314da141c52e41a982e6142c28482e3035605cc108850d00fe08640f7800100be016c076850b03520da417e8c690c3a092487b814107d615cc16188168357143430e84ef0fbd06a603f81730a1a142c08283d882e71434285821902e631a410c8173049a14dc1b3850d0a16142410d821100fe3e241b182830d4a06ac1388317035205d41b084f11ffa0b6c73f8e4b126e362a0d5c07f21b205cc10d83c51f12086412685371a361434108811b04860a0484c844d05b613c47768e7f1c96362c0dd859282e7142403f908700aa05cc141825c82e7142c284808710121d9c286807f09ee187487b817306561ddc1d4886307a501fe189807f0a8606ac1f9431380fe0fea0d5c3670a320e5203fc12b080208645b783e9042204b403f84c100161274126407f895e093429b836703560c0c03f41ab83561a348b383130485100610c850d095e04ac63442c388020bd4161885d0f7a10948fd857b240609d452343eb868e0faa1b0c3612295155e72890ac8aa3250c493827311e105760ae81910dd901f603e86268a8b2abc711453d93ea0f1c11e45338a66169411e452b9e9623e21c6c23d06060e32147c1c912050886289828e805300a41104527805217820f3c02903cd00b6014802c81a300a406844838052120a137c02904dd0bee01482fa8a2f00a445e4139805204e2118c029046113ce01487ea801700a4005449580521f9a248c0290e4d11ee01485f4821b00a4086445b805217fa21ec02912e510de014856a881b00a43d543eb80521f921efc0290bf50ec601485f6816300a405843a1805214f20b9c02902e50d4e014835284bb00a412e439b8052145a1b9c02908b5023e014808e86cf00a42c743658052158a0a3c029028d0d8e0148556868700a42a8430380521252177c02907410b2e01483ea850b00a41ef41018052040211ec0290735004601f8010839f1dbc4de418b89220c741c6416f8052155c65a838c82cf09440278538827f0b9c3b986ce8187074409f843d058e030a0b2ce1f17aa3a8a0b1c1cb038611ec58091e3135504560b789bb1606062c0b789bb02c62c0c0e282d102ce2cfc08a816503a2026c22384170722230c4a6818116562c9c574813101f60294165828c82cb058c5818167167e05bc4dd8a1f117610d40ad8165026610e45748fe506aa22b20b7c163022a478c7868167167e10e40b241678a8e04520b1c167166e058c0b78a1f1606273c7dd820315d105be0238b3f085e2c0c4e78fb1055a0b3c5744163822a171c5814115839e287c581811502c62cdc3478fb91f7616540764115967a2c0c30881cf143e26ec8ce80e11042045400f8b2b01f210dc55c4163839e287c58181bf167a058c0768a710b3a02142a28b3f117610d4697830f0d662cc439c865102dd058e0e78a1f160606fc59e8611047a036c142844508722cfc45d816316610a1611e81cf143e0a1459f88bb086a092c74b4285967a2c0c4a681d30e560f8c64f8b2a847b073c50f8b03037e2cf437491fd1655073e11e91e3039e059e0b38b36839f03b411e91e3039e03bc081889f025d08f68ce8b3d1376011c59f800107ee2c0c0e284e9047a15541568ab922ca2ba211ec23d21222ae20c5c2c7143e0b2415d8b3f0b0a2ba20b7c55d15d1059e81c8b0282cb2cc450f842d0b5625340de88bb061e2c0a0afc15f046a13dc28990050d0224ec474818b06060dcc3a3892310fe1be42a38931055a25420afc2350c2a181c3068b070a8e2c1205dc40d14210206293852b02f101b62598c68802b005476b401d8d8e1b9c36783210e7500560408d7500da00747638015030e38b41db8ed908d60d5c1a18ecc81030dac76c8015030e00741db8ec680db3b7400a8187003a3b1c1b483b71db1007600e83651db900761b383631db235d41aa82851d99005e1778394802b00545578ec71dae099431a8ed907623b4a00ac01502de059c1ae90f51dad00565578ec71c5a12b46ba8035029a005410881ed21b639ea00acd7501b638b476e806d002a39ec04084f306aa3b1c5ea8321002e032487a8311003a3d4482385c91925005e00b835700aa02ec7a8401581b600541aa8ec680db3f1433481e90cda18dc3328f370956) (ReplayFast.packedGroup 6 0x238a0c0c1c111e2025c46f87e10e421aec7dd88e510724594471413b812e237c47382b100de23bc03a830f015b01bc477809711be109c21688f1038223da037c8f3027623dc30388e10a260ff404b88df0f061e1c0c088f111ce01d41588d2f20360a2435c86b109f613e43778f6b0d420e4447580ad036a410c0fc806f14120df44728587034614a41484181827623dc04b88df204e239a09dc1c111e2151c473809711be1a3c7dd89210ca2239204bc097008e23da04bc259058e026c47381c103a2111c2218d2311ee060404b88e511de089409d8429082e0a4c21b8920844b097c472822511ce23b404d826111de0b1c691426188520e8c3a1425f9186096611288e7212e23c2112c8f30c0e097c03f88f10ece10bc04d822511d63f2438a8f6b05ca07e40da88e0844b026c12f88f10ece01fc47382ad11ca0b4447980fd11de23842899157240a16dc38a8f6b059e0b9447181f904b2089212fc8e7055a230c472425b839230c212ac49f06d612a2129c39904bd06663a78574831b162c09982d3031a096c12a8199231106362c582d3031a098435482531a7909860de83c084bf1bfc38387cc845f0e2c28d421580b61252021c5cd008507062228042816f320c64e8b771e3619a40f4850309b61c2a053d1531e9a107c48083a68087010c28682c90c3217ac16185d10b3241241c8839300b60c64262826e80870b2402184730a1a412430c80a707220e4c2a383f7016e070415b40b78c5a0cda021c2c90a1a029c3168043137a083c1bb40438c320b2428685d10b3209bc1648547090e186423a81a10892405428685d10b3234e41c88393101211a40498085008601d407680cb0eee21ec1ee89210752144409980a5016e085431d8f250c863dac35b87450e3e19e44d382571561010e30c9015059214342e88597209234e41c9862d0a8e088c3f6810900860932113c2471f55088e1fb8000804b1ddc289892101460b5c111863b0c863dac3a280250a4605e412c85711561088e49081c31e41003e43d80750eee144c49080a30ace26d44c98641001d07b61c9819c835b1e5c3ff89dc833b230c07687770752144c49080a300ea21ec69c81ed044e07e450481ad010a067409a899b16262d7c15890c283db01d40518260835b248469c807505760ea410e84f70722032c0d6833b0e8906b63bb85130a4228142f1419d8a26028c16b819d016e18ec3218f6b0e8a00944d3825715962ac44488ad682cb013417b816483370ce4000402383a60fb402d802305a906561f6834f020a2112011c3ed0a86008c30d801b003204dc1098243032a0aa4126825d08fe142410482fa832b074c1f6801904261044786842123c6066c4a48a6d142e2b9405181bd0266065405c419b87da084c78684210c36478c0cd891f12ce242449c901b1fc213dc35c86d90dde15247c486770b06321c1b189590412217c3a184f512ae0d444ae419b9e1a10841f681d323c607240cd8a99147a2bdc05186bd02660656646863b01b6065407b812e833718548ef8691072229fa09bc11512a206b459d8137137e478c0e98b070c2a066c1f687f7005a07b4109cf89158907b653a81af0d21066e0d68b3b026e26fc583819b022a18548f1895101da29d4117869083372c1c4a8811509321ae432186bd14e904de09b81ed0226080c443413783da044c08a8aed026e288c58388870cf21ad4326909101c22cb407d91be826f2bb40d68b3b03da044c4008677165a03ec58382d312a2070c08a82c7018629d459a80a3026e066c792841b1f4507b658381ed168204544a884990d6a1d3c4108b2d2122062455e41ed92a2045424c86b50c9a070c0d68b3b00020f84596877101b603844608a22835b04544a88557014629d20c3c1a704d212720acce051c66213c2a24155850a09aa07ac1f501e905461d283cb0845053e8ac82da81cb151471383b5030d033605080b88183075400840bf92fe139c4f1408d82a6192431b88a101c901ae0c3824d1c562abc00a82230cca1b2476283b51daa3b4406b8a1522163b2c20a83bf061a3982015c02b05ee2802034c01f05ee00040b883b7142a175a01ac0350fad013e75783231d4d0136557804b85e63a9470a81ff00d202346b48033019a007c0a9815502a23a4c1068e7700963a0c05f8fc50cca19b43348f370c6e07a40358e9b17de0d047aa804d05d6013c5bc406b86ae3a82025caaf1c2a07fc1798ea500d202346b480cd003e05540258e9d1d422e845578e1503fe0bcc7528069011a35a40258e9d019a007c0a98e93041a39dc26e8cdf1f160a047e2866903d219b431b86651e6e19c4877824f02a200cc74d8bef06823d54026867d16f1012e5578e1503fe0bcc7528069011a35a4066801f02a6053c0a88ea30182012a026c06b0cca19b479a8f370c6e33941a080890a2a0e0c38f404b85da3a4c1068e7709ba385401981d9192207b472d8cf50cca12ec391845d211e012c026858c819b2abc03480cd04ca0002066ce1503fe0bcc752808d1ad23a840ac8e93041a39dc26e84351fe1023610782171cee3a4c1ad836b1d363a8414f85af003e0ffc2dc836f04be3a74741828107fa0334877854121220eba034caaf00d235a41b582171d26083c73b82f31d4a385475081ad1d060d6c7498ea51d42385474d829f0492007a034caaf0426)))) (q (q (ReplayFast.packedGroup 6 0x10bc0d141bf856206fc8078a90837f34bc35c86431236072448d83910eae29ea0cac5ab032a060454891e3037e27ba0cac195149216ac00c81fc832b018c0ca81cb152d065608a860b0b56246c0e481df13de0ac4100861b03a63c341f6801b09a6016c2108225019a162c3fb85430a92065411e831d09ae408c55490e70f4508961f681d304271fdc109802c840316ac0fec1df13de409c54841df81ce478c04f8a90839716ac2b785cb030227bc8f18a90837f2a5c69786b30e72246c0e481d9051e172c5458a590ca229220d1cbe704e60b3c52440a9819a182c23086b70e821ae4377839f03be1ac42c58b6d055a0e440df878f1222244c288825912f2068c26484cd09f214a4242867f0cf63fdc0548200837f033415691df0722033430584610d72190c35a864d03fa06fc0858982837f06fc0e541fd819a182c23086b30e720ae20c8c0cd051a1ae432186b50c9a0e440c889e683973c3421c81d914ed06461c8881d103e07240a691e30142260a04fc0cd0322247c54c883f107629b40e589f30466027c4c741cb923e0aac8124191819a06440e58fe913dd072e066858b03fa072c4f182af086640ac4288716839710bc0e541fd921e07c681388f8832303340c885a3121d064606681910b4629a20c8c0cd085e06440e5c2ad1f25064604d842f1f8e1c5435080cd0b16117c03f81fd058e12f4172897f03f2064414a822d049a036c2da418185a607c2071c391130503360668a5b01c60b4c52b818113c2478c4be890d023a293a0c0c90d14b2038c52e8a4f0562033452d82d305aa295a071c0cd14b6070452b80dd8312045a066c2eb14ae151c52e80cd12fa2964486823301b903361758a57019a03764f09027149d03361758a57121a072c407880b029a071c38c871b0c9a3c94050c18101ba038c05c80b5019a089204fc14d0063184c2da8d21111600c404f80a105810bae48681c114ba0bac4f091e312fa105c1c9839114aa29441c38a5285fb0744223855a85d7293c52c890d05620b568ef839114a507c60408a9a82fb151c023c11702fa29ac02389f108623e4c15482ab0ad2296a08bc047022e05f453489e304ee25fa08bc117131a011c4f89039075207c47de8a5a822f011c08b896b02fa045c4c58c3d050e0aac5f481f112f90626169804705aa27bc53487e10e321d3c0c48a4908a23eec52c42d582fa0b5485687210d761c643a781cb09320004552857914c60f9c52f42d580c622e41fc42d382fa02045368a99022e263c1438c3d04ea293415389f305ce0bf2153c2a905561be452e42778862065a0bec91d0102247c487804711f205f448581f11f7624320bec1cd0aaa09d4274408181022474487817d00de09e43f4417d810205f427388f882fb0204813890e8103020454b82a7046602045358a97054e0a1c61e83a9055a0b3c52d408185d602044c5811714d1020617582d512fe43a438a86a10e321bec40982a7039618241638277148210bc8fd8329099e132c26384f90a3a026c18480db077a0eec5ea8081149e28ac0be82391c05020617b82d3034602042b8813f14010c26163845f00fe026c10e81f9049a3774220822d149e1a740c8829485d70a9c175823385ce08cc092868a85fb040c11942eb94d2072c1758a49020608cc04e837485d7072c2aa827520590b9e04e8556854f0a9c4f889ef13c60b5616881cb0c1245842179039187a0ca48fd87150ae216b428e8178854f0a9c8138a68854f409c53588b9204e10cc7e3871b1e4a072c52f838f0eae29820becfc70e2a1c1c38c870314d61c740e58609065247ec2d6851d02fa29048b2865114c6025c5324289855a477a118c853128907661588435061d003e012800e834f0c841f9842f05fe18242d5837900fe01543da90a11a363d0440a892b1906124c25a802f1e722ddc64e87d303b23c6c2b786650ece458438c87150daa0e0436b83250b7e147417384f90e46161c804828901020ed45f040bb9a36097c140824d06f201fc86c8c830a9242842a382d500021ff405d8055102a24ac0178297054a12d418a83ab0ef60e245bb8c9d034e015c0ec81d50cca19ac65386ad084205342a88357088208c48d7848d09f20d2c14482ed05f90a266f08f070512361a118cb15162215641598b0f054e426a05dc5430a92346c1ca839b01760f0c1c690c501e602c205dcd1b067a093412f82b722ba08c400080bb0562470a15bc07f174e0fcc201889705360adc10e42d580fe252c08a87fb1602088453742c3a352102c4268b16857329f44f3828f14a50a7e7ff888085230e341ca428982a60d141a041cf86ee073c10e428592ca241c4b088b708cd09a62f885e707bd094e129874a84cb01fc03e42618146155a085c0e10369041e083810b0a2e05d212fd0df049909662888f2e844b027c89d41918322155a0dac1c303031a2408c4151942609d44fe407d892e0e5203cc07900f9005e68d8395217e1b044678017137a14940a890ba8277016c02f84c10256051c8e7824c826b0e4453e40ad8256050204bc5530fa101be03788ef0276060430d80970732224c47640978302070447b88e7012e02b403788ef11be04d42278f74830323c409d88e7012e237c813854711ed04ee47a88e700de23bc04b88df027623dc0e088f10fc21c643818fbb0302239447683b903e2) (q (ReplayFast.packedGroup 6 0x8c02380310312025406189ed1a5e1acc39c82b1084205e406685ab089a19442e58a468187139c018c0a9018a008c01889888153030c0e080c50046263454d91e313e20ac405440c38726038c06280950186039c2bd857900de1d548f186bb0a55039e07180c5130224440b191e309d203cc2aa8a42818709d40718023012a030c1d480ed23c6133c07e89de8187038c0628095021a01bc4c084cf01fa25ac06189870852039c4c2855304a60d7a07ec6151a5e0ac407e410d81c6478c07940fd8d6a1acc3a787390aea176437b40f381e623e407e8d2e81e7043414680f2821b025430a86b50d6e1d3c3a080fd080e279207ec6b30e720a3c079c0cd047227640eb40e38382031404a8615131e247c8f181c913e6038c09b84cf0af609d452682a71fbe3f5c35a85df0331038e0e080c500c6263a062c0c501c6070448f8023023a2a6a071c023022600c407140c58046044c01880c501c7246408e8046818b031401180e31a5e463c1c8825b14f9038e06280e3023a008c4f880c31519038e04a80c50046185407189f101e63fcc52540f38046039c54280f3059e0332079c5912461039e8b28f4d019a08b41568d090519038e21481c504f2208414984e9019a155446189e922ca277a062c1c50046247413c918f11f2030c48b858908520b7c15688c3121902a60e08023123a2a6c20e8134808f2a4c02381808143060454a4031822e0602011c0a1004603142a3809f057a0b3c07e80e3039a025405484670e321c0c073845f00fe026c10e80f307e604340188160821b25ec1dc898481e70814120810b01e63e7c27980550219042e2af813d078e0af412681750a9209748a9829b08f612042c082cc8063008c050814d006103f607180a10046151c04f80e7012a185448b89870b6a3fcc06d8ddd1489038e062802308be02842a3809f01fa0e52054c023085e02840118547013e039c04a8615123e263c81c85b504e6036c6ee8a4c8143008c2a380a1015210bc4f940a9804610c4050c0230a8e04cc0548023039a025423387210d7602847c984990552080c08589df13d609cc2d3922b01c625aa085c0a10406008c2a39027149a2a3c13985a72456263c071cac5016b08fc01640a98046073404a84670e2e1ce4050854704060aec054891f051623e2054c3fd0e321c0c05080950c2a02d44ef83b91fe627a4054896a816b008c1fe871b1e4a1c64381864d204e042c526898f07722a1c054cc0907d2454c865833f1f120a8a050c0230a8e027a011c0a9012a047c0118615016a20bc41580e3131202840668ff30406291a050c14d051a1ae432180a10d69038e27380a8816b02a408f8023012a478c05a83911186260c14480cc816b02a404a811f0046230c06682ad051a477c35c8643012a047c30a80a9004602d404280e3036a193435a828d23ce0334154844281c702140e8814d01b642740c840a9815227b40718549023e02540118d2f0d661ce435c86430d6a193415891df14f2072421a81d9021605e45448989019a0d1c10982bb0292068491488410549038e08f8095004634bc35987390d721b6415891df14f2038c4c483e915023dbc21a8a89068e05e406682bb245105e62c58f868153008c054818f032a05f40bc4195831e025408f802302fa03341448190831f02a404a811f0046031430a83e101c627944f48ff3070e277c101819081c7047c0e480231a5e03840ad86b5031e193408c40a9812a047c01180a907da25ac15891df01c502a6054817d8c36006c2a18549047a0d9c15d82a5040e08740cf836b112902a604a811f0046031406682ad072202a48ef89e6823f008c06280951232047c47c817d00de0fb40e98213015105f647c914d04e6242c10181798b0a033208fc0c5122219cc4618417088e026c1c882c7019a24545c589131a460ab41808bdb122e10a476540238a8e05e40628095123e2a5409b81c91fbe008c35a86b9131e1934321811f021627ca0bcc0c5012a18542a3891f152a04dc011898f023e27cc15580cd04063fcc526411f923e105c1c88a87070e29fa062c0c5023e151c19c8179013e018c0ca90271f1221bc0be896b235a232484c419580c6151c0bc809f018a02540ca898e82f3018c0bc8393131105e61c98339023e05e406d80e1000227b41398a47020f041c06f4179823e151c54a8339012a03140e483210ade1854168800104e6291c37c80cd0b160ab41468883002a306c358851d094212dc0bc4195850e080c16e417da04e00c604a828704e6201c4018030814319340e480a0818b151c48f83931232027c140817d07de0f940378915038e1c6438186950406242c13980c482fb151c1c98919013e018c037816184060004139890a826707c448f411f812a18541548547023e247c16382bb11f2033403181330b162044037411f858e0e4c0b08547023e025430a82a923ce1ae432b81c913da10d4031898901c2345415d80cc823f05841c98a94812b025454c81c1152203762a380dd02f902560d181bf13de06544c5860b1236072404a8a9704f2047c066858b055a0b7c21480c31515047e54b8001023e036c41190f314924594541411f83a211ac6e94095837e27bc0d181d1032a072c5248561023e3cfc04a89a90c5619dc86b41cb832a262c3058ff31235068e0df89ef032a262c2d58a91013e) (ReplayFast.packedGroup 6 0x25c47d4079872a01fc260809d071247140b88453209203b417a84150b52235417c86588007016c02f811309ca19b41ca807f06e212f410e80791346000c04a800101da03248ae808d1b05025602d81d71ffe314c29d4003849a01fc10e833f09ca19a40f48c8307ea232c132883116ee000c2d5854b0766140c26b83b0800701fc10e853700061f4c2f8829b02120c7a03cc07f043a12f412684e50cd207a43328f3719060e541bc813b03ce01e41c2838903ea035c11f904709ae445c2d5850309fa03b46c091111dca3c241da8dde806301ac013805b00be044c27286651e6e01fc6418395000a085c10682bb058e0b241238fab00620cfc4d18feb005a040405e80ff0fa6014c00080ed22ba360c32387b90bba1cec1ab887d1dc5014e4658265063e0f440a1816c8063091c7d5861d06e2016c02f8395024a04b41f8805300ee122c01885f90716034482b4031824a0fc403b82c30c3a00dc154811300fe320c0dd802d02863dfc8a181b9079605c422980ed0062133c0a88095187a2b847f48b1c812b2b3413a8b1480ef445c87b847a80a7232c029833080d7009c02d805f000a15242a38b6f00ee093412a8095067e3e24001808506d60d6c2f2840d05b601ac46a8097940e2fe432c400380fe087400188310a4e0dda04acb6f072a0e6c02f807f07d21604201857f075614fc260874901620e141c4823f08b640d422682db043a01ac04288d5140e1d7c32c40778a860e541cd854700fe15242b7802700be044c64180050552085c10682bb058e091c1b8803700b2268c7c4816f0f8206e412e860307860994210800104560b847d886b90d66190c39c86bd1266258c0bc895e80b30e541f485810806014c1e18269071a170c21e4053872a0e2413282670981009e1ca8d1b214201dc02c824d0a6e0fec06a8095007a0dac1ad809b1256019424880530bf217cc181813907b6009c0a7881701d90256126800500fe0dc410e8039011e14dc11c83ad0416314c88b85ab016d016603b8005058e0b2412383fb01aa000402c808f92420f4c130877680b30e54136826b0bf206c402c81f306ae0b6c40b8828810339a476f81671d1101de68d84e50cce18941ca839b00ee0204047803d06b60192047c24d072a0e6c03f85490ade320c0028371043a07e4011820305320a9405d84b5078614641c083ab016e069c08a84d50b9d008e8508d1b107a082c62980df212207ac0114081872a346c1cd80771f1215bc272866b0d36001403f8217041a0b1c12383710f820754183825d078614641c48381221616f42928131016e02045ea817281031d9c0d38551014602e402b863b0c861c347b58745021e275203bc07f0a921604201857f07e60a7c28c825d0a660d94275825f042e0b1c8a1837680af0b5c0518504808f30f43488550806308ac17086b90e3a190c35e8284805f01044ff40238362062a002c023000a00bc1c98a5e805f00bc0028023038229b4534890f006229ac0238a6306be1d4c3a6864f0db21bf439c8057017e10d47b7828f077629940668397216d015e0e18ff8808f0014534803114d6243c023814d017e1e448488a40808f00140188a6b0046070453689e3086a011c082802307c6074c0028a69099e0c8401781c114da181c02d805f00ae1d4c2ba854f0aaa3f447c28a41062e01dc04780d080af1abc37e832707760bfc1cb83d6808f001448789e3037a29a45358023038200bc536897f0f2229048b28f4d10e60332018c005004600c433b8a6280630014487804712fe070c011802f0061011e011861b06420014534890f07da00641c8805b1482006c530831b0baa15dc531403181f604643258031014a0dfa017c0050046070453680db005e29ac02b897f07da3c3400c86e902fa10e45208a63019a1194532402f800a00bc52f8023038229b45348057017e25fc023843507c6298c1af87530e9a1c1436c8739012e0a3c53280cd08720aec31e405781b6001401180e11182278a023c00514d200bc52f84cf01b6008c4bf81d320c62904374812f0aaa298c07b86d300630e44530402f8726008e011802f01ba0602017c005005e151c536402f804600bc2d582bb013d00be023809b000a008c0188047121e021430489e300ae00bc4bf40578062008c00289e320561c643818081008e16ac04f820f000a080c5208a09054229946048056808f008c01885ab013e080c01180310b56027c0118031008e087c002809501b625fc52080f91f86071a04ac02300620204023807f000a243c534897f148208740e387190e0609dc4f1844114ca042c02bc3b914c5011e01180310b5601fc04f821d040a085405a824c8063008c00280dd14d900be21880e102b9008e53380058152008c02380310312031405080c3000a038c3e340058152008c02380310312031405082c9018627b448c81c908321ae435886570d420014544842b097e036c126822d030a15a40664005804602a402380310312025406189ed018a0284164807f01ce033421f859b000a412413a854b148e040c40282e3097200bc04c84d712ee18c444d40059c263a6402b84ab0cd207a400284d90a05039e05480230062031405080e3859215a2062c0a90046011c0188189018627b448c81c91a5e0ac43598739018a076421a828f1512033432882bb148e09d474b40c58152))) (q (q (ReplayFast.packedGroup 6 0x380471a885503b612ec26e813e8133066c25980050aca003a04bc03714222b7c58c8943155a028c0c640958006393a047c00301c9022e08a88ff0442282a044c0031c5102060af800480f308fc0ee406b80fe010c3ef40658d460a9441e403981da0002019c0ed007100ae4d58fb11371000e01580630066266400140338056018c032821b03ca19b431b850b000600ac28482e304e201fc10c804302560484077805b042a019c0028369072240542f38f190bb6432c26187ed225e03b46c180c900661de40448a070b5207ec0de857c80cb000c015804f824e03a4090824b005a012617483d4805700ac1c9802b06422f5402e833900060cd4024814d09e6026c03387791af50126015838f0182000a015c00505ae000c843808700a2015403281c1072200ac027804902d205ac04d81d11a46230c86580710a12142c23d83f708ea000430181ad0eee248406583dd0a26162c03540718136348c8658999039d01ae27b85090a1617040d2847b0386103a027c02b00ca000c8438051010e3cfc84885e9009205ac2514049867a000a015c06507220704001908700aa014402480872142346c002803f01b615bc26f89db0c36253c22a833d0bde104c858814d03a2348c869835d03ca073c09886650cd613dc284850b06b219c434d8483096a0f0c287806b009a00ac0ff8bd5136e013a035c01b00d21e6421d823700ae095c0fb401b84fe09ec07c801b127613fc362893e80d31854502873f0e8a1cf432686430e721af4037854d237e06dc2d880fb158501968508d1b0006421c002807f00760194034809b05ca00e40fc877712420bc41e94069a13e000a032c39500fe021c01f89d909221164122835b0692411a01dc39500aa014401f839b036607ac247835700c9000e001839300060cd400180630006066c002803b011e000c1908bd5065e139433286710672093c46d403b80060c845ea83390ade0cbc0458eee80072abc001401b8386015a00cc60d0a2642d2003c5a911aa281c2cf84048007000c46081c100d6093429b80070dd2005c63487df07560e4402d84890032024c03880cf0059006602d805f03a60e440e0821d039e1e7c0f1843908da11ac01491cf08ee33240c3401783a6186c1f680190a920cfc3fb8c8704be006c22b400780d6000c460839109ca199433881c1000e005c5ea804d01da093c6ee8317035e397433e8ebe802f001c0018391214202cc035824d038231a47ad8489002e083c1b586a502e2346c03c847108e60fdc0d5803a802f000c0e0824d0a6e1f7c88b90a10722411c10e8ddd052e07b400b8000807707b412f400780060e4485080b31a3601ac126856f0c3619dc16c912f007a0264003836d041e00ea003c003118201ac1268391214202cc01e8677225e346c30d82d90a9215bc00280750a6e139433386250cd61ab434d86650ce207041b881cf09ee0844284836706b20d8c25a84c50506143c2f9847306f60254256806908a602047c684d104be14940638097050204c404f809d140a001c055874521f2138204ac4f71a36000c33b861b05b2001485080b309ca19b431b86650ce23cd40e082f30102097c29280c7050204c44578095000e309445a40818ade01d427286670c4a19ac34d824f040609ec22984a709a218548e482310b82235201ec46b08de05f4315849c8077320c00188c1072219dc8978d1b00d6186c16c856f000a01d4850824d09ca19ac356869b0cca19c479a81c1043a00f41b5835b1256137c024825f02360a040be847306ba04c414e84030a1e025401d806908a6031c7c6809f010202742648798813f0acc13f82b5086a22ca04ec08100de08a423e8e6c810308dc0408056812b01d4026814508a614e412b805700de08a413981a91dd1020612b853880d7000c1c88219041a01ac374912f010202545ea804d044e03b204ac219041a020437482170722070402f805b222e02141bb807b06a61304014801323ae01e604a8078810b074c2358357068604ba040c61b07da1524786858306ae27dc1b1406b841a085c15d82190552000c46084e50cca19c40e0800500d6091c0428bd5009a003c848875107ee0202042cd1b000623041c884e50cca19c40e087d320fe0214848800f009a00042358068801f1ddc0d683dd1242181c2c58691001d021668d822322160fdc8ae8081076a39bc7878e8f02ce3bea040c0811ddd01ae00188c1072242840598d1b05760aa42b78677225e091c2a183071e7201ac1bb808501332f54229808b879e1282042c0030cee346c2a18f39060e44bc30d856f214202cc00283711906139433386250cd61a6c0e0808b08a601a47c6809508e615fc29284eb0262097404b8099096a02142684099845609ec2dd80e11b5a09446d240979b12354a04ac7e3076e205a045d12f214202cc00280751a360dc427286670c4a19ac34d81c1009a114c45a83cf09a201e4239852502620214115827b0b76038407c8dab00ae43b2042c6150d2201bc2a6815b011501e63f1885b1dd901ae21c846f02961492032c07f04ca0ddc1e1834904b9000e86c8002806316a45038cc30cb1009e02083951a36428403284910736023a001c395000a01fc6418027022601ac018824d000602141b5835b0136024c01680bd03ea035c069823f1ffa01e409487e32346191c05b81570b56) (ReplayFast.packedGroup 6 0xe5401380d506f20c2c05240178026002c01840138012005c005c011001200ac86c800b010e421c02a80510bde47cc82880fa8017008c00880090056436400e8005049a022401b800b041e1a9407c400b822a151c2b783c500161fec00981830842126c037893b04e6248a009c137022a011424d8012806f151c00886f9020e06ba011c011001200ac86c8549190e00748508d1b00fe03dc02a892b210e0874126802300ca0e5428c802da21603e2011c6f900460c5a015c01d0022002468d802b0076485a015c011005a346c126825f056e0e6c1ca401d8012001415482bb058e0b24015801d006e091c021800f0001010e008824f0ea20294069879d061500de00e802b0063004400480050002009c06a80f6804f0d54013401d803a00ae16482c70576085c154801100120014018824721b20c1c015807f000203dc03e8421006d00c600482c705920aec1548011006200ae3d88115008a01740158b01032e24ea018c011015a00440048031009a0bdc07983f300730f2407e403180620b2416382bb042e0aa403f80050012004486980370842171416d40378ece00dc3cc8f211e4a1c6c23191af162900de01b86130c0e185458c40378a26011c04b849b129223f47f4892e80630044016c561053d0076004801780220fea005c04d02ca16cc0544009801600240088271009d004e47f82b11275002e005800901e203bc008812b00b611e40438127009201fc02184b10a12142c404839106d240542f38f190bb6432c1d0912f01ee03b40d780c08017092c004c011002609340048547002e01fc00e83e90afe0eac047805f00b604940968629006e002a00ec01300120934008833f1f12017c017805b16de007487780f8803b01e48d840098026093429b811300222abc00e85ab0382152c2b4886900ce04b400483f1113e12741219167015e003428c826f059600b426b837900fe320c03d83890f82038c281820f0e6a0dc40848b89011a028a00ec05b00be004c1268537002200740358125025a00c4004803700c6002e126849d218a002a01bc07900e60872005c49d0cb223541738a06801304b4092824d0a6e005404d8395006e0c8c04f8cd5071213040058008806f030404786e301d900c6009824d003a2abc37483ab08d60382016c0ed01f900a6191809e803b2abc009824d000a00443458089005200b40d78ddd003900b6345805b00be03dc17f8039006208fc049802c806300dc018403980fe004410e807d00f2108432c88d50936281a00ec07f000a004409b80ed2366012c045801d08660dac43b40298026268c557824d0a6e074c374802920c60024102880d01f1007e07680f4803b0014008801f018a054c04540138022083410b82c70072091c017805f00a6004c02f85430a920e541cd80588027004410c820d042e00e416382c9048e00bc02f80531346018407b807d089a007400980ff00590076000856f0226102404a80bb016602ac072869f0039018619f89a30432004415482c7059200e41238fc1005e085c106805f00a6016c1e2856f022a04dc303806104ca1134009802d020203640a184091e820c6425a83790002025403a817b017901d600880050172033c06680a104a247fc3488aa680c3268c2a1854905060a42029c0851e1900e616482bb058e00440308039024a04b402f805b048e434c3e98053219e41fc21e84c1028e450c0704053a22e1f4c1f8861d00ee0e5402991c501c217c42934053891603441e5822f016206e41d28f7e807301841648217041a00444d1833f048e3eac86c87d3007203dc7a0810501f241fc02d80531fd600b2031c1f51ffe0fd401685f903750186164801103a61ba403090d90fa6445c238846b0722038428d81e080c3074c3748217041a00444d1833f03de04bc8318083155e00e45c880f680bb00dc08a8137008a3f7c7d886b315ce1ce40bc4011846a018419c8c870132018c02e8075002203ac2798517043a0824438825c80230e4c0084075846a0272033c24d10d203e2030c33900c2019c048819b000a08d40318099103207d403a4067846a0264030819b000a018c0a68321066a01d464181f51032019c05989ad0175018611a80608007000c0ac410980061682081c003047503f600182c481f7000c3e140f98006327207bc0030f4503d600187a081e7000c3d240e980061e32073c0030f250396001817681c7000c72140e1800638da06ec0031b39035e0018dfe81a7000c6fb40cf800637ca066c0031c09032e0018e1e8193000c70e40c7800638e2062c0031ab5030e0018e3a8183000c70940bf800638ca05ec0031c9902ee0018e348173000c6af40b78006388205ac0031bf902ce0018d628157000c72240a9800637ba052c0031c7d028e0018d9a8143000c718409f8006389204dc0030a8901d604d832d03f2027c1c9876680c30184031809d01ea066c0028075038200460ea838f0021027e3bb826312410276001833506720264126809d041e1a9464e407580ea248443d81ad1e423c9438d839320560f4a04ec003049a0cd419c832d119221a464e40998496018c106821705ca0e4c0ea8099066a000c19c8c87065e0f0c17d825d00f60d3413e841f19390266001824700c60aec106821705ca0b2419c819b05520c8404c8c83000a003c1368531075a39347278df71ac6)) (q (ReplayFast.packedGroup 5 0x4c006800700160044076800501d609244ec851705f900160088007002a03b4009800d0006001408a85130016070409b800904923d3404481af0ada14d4915827915fa064c57f40158026000c0058009002219cc19e401380060004006824d0006001c0058011002603b46ee801101da09340e09091011206bc0bf8b9501f1004e33b83ab01f10036125800300020034008800701da000c005824711ae09ac0d08439014e03e2006c0030022002c00486771a3600b2001c0110016070400381370012000c00683110496223402680cb0192004c2528211043602d4062843520d9003600180090016001c235800c8027030406485af016d003600887cf003d000e00880092142346c003811500160704002856f0cee007406d80ad010e4144188833d129e037c6918391039e47c404084f704221424124825d0206000c25a800d019600d40bd400d822a144c0348251154d001e003800d0022002c017800f93320704036400d802200140058007001a002415d82c7055200bc0e091490002003c12389d8801b434c003c00b000a0024008800d002a070468d800101ee0154009892b210e005c044824d047233540ba8006802b003400580050012004415d82c70552070400080f70026003c1c883168027186c225400d801a002c0e080050012004468d90a10026006c90b8bdb01e611cc177801507ee0cf409190911a4604f40d683dd0eee432c303858b055a4504012854f003226d200ac09b0052005200dc0110012346c00d80f3142a03f200dc0130022002468d800d00161f3c00bc19d04bd004e00880092142003400581c1000a0aa415d82c7002600fc1228bdb02aa003c07940138022002400582c705760aa400681c1000a0fdc848800f007203ca006c00b0cee004400b8013002200248508d1b001619dc30d856f03820014010800d09ee008c06d803f06222f6c19e905109be14242858d230722230c0e8837306c613bc1218131057e040c287801b00d21e640e4805701d22b1c4e3401b8036039c07483050d2d008e010800d0022002468d800b0cee442c1b480e0804300240088d1b129e00760048011001619dc68d846b22160382006c01300220024005800d062201c419e400d8012002c30d80111a364284009821d003a152433b825f221609342bf8543053606e4006803d039d00762b086f901be3cfc27690350221004e008800b0cee004c00bc8cd01e5004e00480111a36002c123867722160864641820d0026030c06380cf01ae02fc06684bb03b61374176852f04a20082009c0090022002c0a0846b01b9002e009800b0022002400280170066093c848832b01a6) (ReplayFast.packedGroup 1 0x22002c000802f001e0044000802f000e002412382f721420104026815501d900060018001002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25318 : (runProg 6 (evenMask 217) (s25318,get4 s25318 0) p25318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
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
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h42 h44 h68 h84 h86 h88 h90 h102 h104 h106 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25318 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4186,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1046 u22 22),Z5128,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2317,(R Z6182 u82 82),Z2317,Z2317⟩,⟨(R u127 Z3263 127),(R (R Z7197 u44 44) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4532 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,(R Z5495 u87 87),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6419,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3536,(R Z7567 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z543 79),(R Z4763 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1770,(R Z5713 u96 96),Z1770,Z1770⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6610 u44 44),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3718,(R Z7787 u44 44),Z3718,Z3718⟩⟩,⟨⟨Z721,(R Z4956 u87 87),Z721,Z721⟩,⟨(R u104 Z2004 104),(R Z6040 u83 83),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 Z3109 122),Z6999,(R u122 Z3109 122),(R u122 Z3109 122)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4340 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1142,Z5155,Z1142,Z1142⟩,⟨Z2348,(R Z6218 u82 82),Z2348,Z2348⟩,⟨Z3318,(R (R Z7236 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z305 15),(R Z4580 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1495,(R Z5595 u120 120),Z1495,Z1495⟩,⟨Z2541,(R Z6478 u92 92),Z2541,Z2541⟩,⟨Z3589,(R Z7648 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4827 u72 72) u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1818,Z5762,Z1818,Z1818⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6662 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3764⟩,⟨⟨(R u79 Z743 79),Z4989,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u42 Z2093 42),(R Z6082 u44 44),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u127 Z3163 127),(R Z7049 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4368 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u90 Z1268 90),(R (R Z5432 u87 87) u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u102 Z2383 102),(R Z6256 u83 83),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3395,(R Z7261 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u1 Z415 1),Z4690,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u86 Z1534 86),Z5630,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2632 113),Z6527,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3633,Z7691,Z3633,Z3633⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4854 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),Z5788,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),Z6695,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3829⟩,⟨⟨(R u15 Z762 15),Z5030,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2209,Z6112,Z2209,Z2209⟩,⟨(R u122 Z3210 122),Z7118,(R u122 Z3210 122),(R u122 Z3210 122)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4476,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1357,(R (R Z5456 u87 87) u96 96),Z1357,Z1357⟩,⟨(R (R Z2475 u40 40) u44 44),Z6310,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3465,(R Z7349 u83 83),Z3465,Z3465⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4736 u72 72) u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1630 u24 24),(R (R Z5660 u96 96) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6558 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7738 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z695,(R Z4899 u72 72),Z695,Z695⟩,⟨(R u102 Z1958 102),(R Z5869 u120 120),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z3051 127),(R Z6908 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3876⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5090 u87 87),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2274,(R Z6149 u44 44),Z2274,Z2274⟩,⟨(R u63 Z3242 63),(R Z7158 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4320 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),Z5136,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,(R Z6194 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R Z7219 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4540 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1456,(R Z5499 u87 87),Z1456,Z1456⟩,⟨(R u113 Z2526 113),(R Z6438 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,(R Z7592 u44 44),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z551 79),(R Z4767 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1786,(R Z5728 u96 96),Z1786,Z1786⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6616,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3735,Z7806,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z727 15),(R Z4962 u87 87),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u104 Z2010 104),Z6058,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3127 63),Z7023,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4352 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),Z5171,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2354 42),(R (R Z6223 u82 82) u116 116),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3324,(R (R Z7243 u44 44) u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z315 15),Z4632,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1500,(R Z5600 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2547 49),Z6494,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3596,(R (R Z7655 u44 44) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z604,(R (R Z4835 u72 72) u120 120),Z604,Z604⟩,⟨(R u104 Z1845 104),Z5775,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2927 49),Z6668,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3774⟩,⟨⟨(R u79 Z747 79),Z5001,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),Z6087,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,Z7071,Z3175,Z3175⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4428 u96 96),Z88,Z88⟩,⟨(R u122 (R u90 Z1324 90) 122),(R (R Z5440 u87 87) u120 120),(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2390,(R Z6264 u83 83),Z2390,Z2390⟩,⟨Z3418,(R Z7279 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z437 65),(R Z4700 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5643,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2653,Z6538,Z2653,Z2653⟩,⟨Z3642,(R Z7700 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4858 u72 72) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1900 102),Z5828,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z6704 u116 116),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩,Z3854⟩,⟨⟨(R u15 Z766 15),Z5034,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2217,Z6128,Z2217,Z2217⟩,⟨(R u122 Z3216 122),(R Z7123 u44 44),(R u122 Z3216 122),(R u122 Z3216 122)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4496,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1383,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6330 u44 44),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3491,(R (R Z7357 u44 44) u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z488 90),(R Z4741 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5669 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),Z6563,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,Z7755,Z3680,Z3680⟩⟩,⟨⟨Z703,(R Z4903 u72 72),Z703,Z703⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5887 u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z3062 127),(R Z6972 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3881⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5096 u87 87),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2278,Z6154,Z2278,Z2278⟩,⟨(R u127 Z3249 127),(R Z7165 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4324 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5144 u96 96),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2338,(R Z6202 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3271 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4548 u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1470,(R (R Z5503 u87 87) u120 120),Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6453 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3561,(R (R Z7624 u44 44) u116 116),Z3561,Z3561⟩⟩,⟨⟨Z562,(R (R Z4803 u72 72) u87 87),Z562,Z562⟩,⟨Z1799,(R Z5743 u96 96),Z1799,Z1799⟩,⟨(R u63 Z2814 63),Z6622,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3747,(R Z7835 u44 44),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z732 15),Z4979,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6066,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u63 Z3138 63),(R Z7034 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z3992 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4356 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1257 u26 26),(R Z5184 u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u42 Z2361 42),(R Z6228 u82 82),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3328,(R Z7249 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z344 79),(R Z4640 u120 120),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1516,(R Z5606 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6503,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3614,(R (R Z7673 u44 44) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z618,(R Z4839 u72 72),Z618,Z618⟩,⟨(R u68 Z1853 68),(R Z5780 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R Z6679 u44 44) u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3810⟩,⟨⟨(R u79 Z751 79),(R Z5008 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u42 Z2141 42),(R Z6092 u116 116),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3198 u58 58),(R Z7108 u92 92),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4452,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1343,(R Z5444 u87 87),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6276 u44 44) u83 83),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3451,(R (R Z7290 u82 82) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z447 65),(R Z4712 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5649,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2669 u20 20),Z6547,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3651,Z7719,Z3651,Z3651⟩⟩,⟨⟨Z682,(R Z4867 u72 72),Z682,Z682⟩,⟨Z1911,Z5834,Z1911,Z1911⟩,⟨(R u63 Z3023 63),Z6891,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3861⟩,⟨⟨(R u79 Z788 79),Z5045,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2229,Z6134,Z2229,Z2229⟩,⟨Z3227,Z7129,Z3227,Z3227⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4504 u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5470 u87 87) u120 120),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u104 Z2497 104),(R Z6340 u116 116),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3498,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u90 Z499 90),(R Z4747 u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5683,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),Z6586,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,(R Z7761 u44 44),Z3701,Z3701⟩⟩,⟨⟨Z709,(R Z4910 u96 96),Z709,Z709⟩,⟨(R u102 Z1968 102),(R Z5943 u116 116),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3080,(R (R Z6979 u92 92) u116 116),Z3080,Z3080⟩,Z3885⟩,⟨⟨Z935,(R Z5100 u87 87),Z935,Z935⟩,⟨(R Z2289 u106 106),(R Z6159 u116 116),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7177 u82 82) u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4330 u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5149,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2343,(R Z6212 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3293 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4568,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1490,(R (R Z5507 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6462 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3582,(R Z7641 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4809 u72 72) u87 87),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1813,(R Z5749 u96 96),Z1813,Z1813⟩,⟨(R u127 Z2849 127),(R Z6656 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u15 Z737 15),Z4985,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u42 Z2084 42),Z6071,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u127 Z3152 127),(R Z7043 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4364 u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1262 90),Z5188,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u102 Z2376 102),(R (R Z6246 u83 83) u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3380,(R (R Z7254 u82 82) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4678,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5614 u120 120),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2597 49),Z6518,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3618,(R (R (R Z7679 u44 44) u92 92) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z645 79),(R Z4848 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5784,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u113 Z2952 113),(R Z6684 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩,⟨⟨(R u79 Z757 79),Z5017,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u58 58),(R Z6104 u82 82),(R (R (R u42 Z2157 42) u44 44) u58 58),(R (R (R u42 Z2157 42) u44 44) u58 58)⟩,⟨(R Z3202 u58 58),(R (R Z7113 u44 44) u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩,(R Z4062 u87 87)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4464,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1350,(R (R Z5451 u87 87) u120 120),Z1350,Z1350⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6286 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R (R Z7332 u83 83) u92 92),Z3458,Z3458⟩⟩,⟨⟨Z455,(R Z4724 u120 120),Z455,Z455⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5653 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6552 u44 44),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3658,(R Z7727 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z691,(R Z4893 u72 72),Z691,Z691⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5864,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z3037 63),(R Z6904 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5053,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2238,Z6140,Z2238,Z2238⟩,⟨(R u63 Z3237 63),(R Z7140 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4516 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R Z5484 u87 87),Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3517,(R (R Z7429 u44 44) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4753 u72 72) u87 87),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u42 Z1726 42),Z5707,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2755,Z6594,Z2755,Z2755⟩,⟨Z3708,(R Z7771 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z715,Z4920,Z715,Z715⟩,⟨Z1977,(R Z6034 u82 82),Z1977,Z1977⟩,⟨(R (R Z3095 u44 44) u58 58),Z6995,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩,(R Z3914 u87 87)⟩,⟨⟨Z1023,Z5117,Z1023,Z1023⟩,⟨Z2293,Z6164,Z2293,Z2293⟩,⟨(R u127 Z3257 127),(R (R Z7184 u82 82) u83 83),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4178 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4317 u87 87),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1048 u22 22),Z5130,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,(R (R Z6186 u82 82) u92 92),Z2318,Z2318⟩,⟨Z3264,(R Z7216 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z244,(R Z4534 u96 96),Z244,Z244⟩,⟨Z1452,(R (R Z5496 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2521 49),(R Z6430 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3540,(R Z7568 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z544 79),(R Z4764 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1771,(R (R Z5714 u96 96) u120 120),Z1771,Z1771⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6611 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3719,(R Z7789 u44 44),Z3719,Z3719⟩⟩,⟨⟨Z722,(R Z4958 u87 87),Z722,Z722⟩,⟨(R u104 Z2006 104),Z6042,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7004 u44 44),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩,(R Z3973 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4346 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,Z5156,Z1145,Z1145⟩,⟨(R u42 Z2349 42),(R Z6219 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3319,(R Z7238 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z308 15),Z4584,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,Z5596,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R (R Z6482 u92 92) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3591,(R (R Z7649 u92 92) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z595,(R Z4828 u72 72),Z595,Z595⟩,⟨Z1821,Z5763,Z1821,Z1821⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6664 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3765⟩,⟨⟨(R u79 Z744 79),Z4990,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2109,(R Z6083 u44 44),Z2109,Z2109⟩,⟨(R u127 Z3164 127),(R Z7057 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1287,(R Z5433 u87 87),Z1287,Z1287⟩,⟨Z2384,(R Z6258 u83 83),Z2384,Z2384⟩,⟨Z3397,(R Z7263 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u1 Z420 1),Z4692,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u86 Z1535 86),Z5638,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2634 113),Z6534,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3635,(R Z7692 u44 44),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4855 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),Z5823,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u122 (R u90 Z2995 90) 122),Z6696,(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,Z3830⟩,⟨⟨(R u15 Z763 15),Z5031,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2210 u44 44),(R Z6122 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3213,Z7119,Z3213,Z3213⟩,(R Z4080 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4482,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1361,(R (R Z5458 u87 87) u96 96),Z1361,Z1361⟩,⟨(R (R Z2476 u40 40) u44 44),Z6312,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3467,(R Z7351 u83 83),Z3467,Z3467⟩⟩,⟨⟨(R u42 Z474 42),(R Z4738 u72 72),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R Z1631 u24 24),(R Z5661 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6559 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3666,(R Z7743 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z696,(R Z4900 u72 72),Z696,Z696⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5870 u120 120),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3056 127),(R (R Z6912 u44 44) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3878⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5091 u87 87) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2275,(R Z6150 u44 44),Z2275,Z2275⟩,⟨(R u63 Z3244 63),(R Z7160 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4148 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4321 u87 87),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1075 u87 87),(R Z5138 u96 96),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2327,(R Z6195 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3268 63),(R Z7221 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4542 u96 96) u120 120),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1464,(R (R Z5500 u87 87) u120 120),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6442,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3555,Z7599,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4800 u72 72) u87 87),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,(R Z5730 u96 96),Z1788,Z1788⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6618 u116 116),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3738,(R (R Z7809 u44 44) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4963 u87 87) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 Z2013 104),Z6062,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3128 63),(R Z7027 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4353 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,Z5178,Z1155,Z1155⟩,⟨(R u42 Z2355 42),(R (R Z6224 u82 82) u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3325,(R Z7244 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z317 15),Z4634,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1503,(R Z5603 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2548 49),Z6495,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3598,(R Z7656 u92 92),Z3598,Z3598⟩⟩,⟨⟨(R u68 Z606 68),(R Z4836 u72 72),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u68 Z1848 68),(R Z5776 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2929 49),(R Z6674 u44 44),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3794⟩,⟨⟨(R u79 Z748 79),(R Z5002 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),Z6088,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,Z7072,Z3177,Z3177⟩,(R Z4034 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4432,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R Z5441 u87 87),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u102 Z2394 102),(R Z6270 u83 83),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3432,(R (R Z7283 u44 44) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z440 65),Z4704,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1545 90),Z5645,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2658,Z6539,Z2658,Z2658⟩,⟨Z3644,Z7701,Z3644,Z3644⟩⟩,⟨⟨Z669,(R Z4864 u72 72),Z669,Z669⟩,⟨(R u102 Z1901 102),Z5831,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z6884 u82 82),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩,Z3858⟩,⟨⟨(R u15 Z767 15),Z5042,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨Z3219,Z7124,Z3219,Z3219⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4498,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5462 u87 87) u96 96),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u104 Z2491 104),(R Z6331 u44 44),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3493,(R (R Z7365 u44 44) u83 83),Z3493,Z3493⟩⟩,⟨⟨(R u90 Z491 90),(R Z4743 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5670,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),Z6570,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3683,(R Z7756 u116 116),Z3683,Z3683⟩⟩,⟨⟨Z704,(R Z4906 u87 87),Z704,Z704⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5891 u83 83),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6973 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3882⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5097 u87 87),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2285,Z6155,Z2285,Z2285⟩,⟨(R u127 Z3250 127),(R Z7167 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4325 u87 87) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1111 86),(R (R Z5145 u96 96) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2339,(R Z6203 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3272 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4550 u96 96),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1471,(R Z5504 u87 87),Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6454 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3572,(R Z7633 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z565,(R (R Z4805 u72 72) u87 87),Z565,Z565⟩,⟨Z1800,(R Z5745 u96 96),Z1800,Z1800⟩,⟨(R u63 Z2815 63),Z6623,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R Z7837 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z733 15),(R Z4980 u96 96),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6067,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3139 63),(R Z7040 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4358 u87 87) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1259 u26 26),Z5185,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z6234 u83 83),Z2364,Z2364⟩,⟨Z3372,(R Z7251 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4644,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5607 u96 96),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6510,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3615,(R Z7674 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z621 15),(R Z4845 u72 72),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z1855 104),Z5781,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),(R (R Z6680 u44 44) u116 116),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3813⟩,⟨⟨(R u79 Z752 79),(R (R Z5009 u96 96) u120 120),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u42 Z2143 42),Z6095,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3199 u58 58),(R Z7109 u92 92),(R Z3199 u58 58),(R Z3199 u58 58)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4456,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1344,(R Z5446 u87 87),Z1344,Z1344⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6278 u83 83),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R Z7296 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z449 65),Z4714,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5650 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u20 20),Z6548,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3652,(R Z7720 u116 116),Z3652,Z3652⟩⟩,⟨⟨Z688,(R Z4878 u72 72),Z688,Z688⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u63 Z3024 63),Z6892,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3863⟩,⟨⟨(R u79 Z791 79),Z5047,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2235,Z6135,Z2235,Z2235⟩,⟨(R u63 Z3232 63),(R Z7132 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,(R Z5471 u87 87),Z1400,Z1400⟩,⟨(R u104 Z2498 104),Z6342,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3500,Z7412,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4748 u72 72) u120 120),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5686,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),Z6587,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R Z7763 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z710,Z4911,Z710,Z710⟩,⟨(R u102 Z1969 102),Z6030,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3089,(R Z6987 u44 44),Z3089,Z3089⟩,Z3886⟩,⟨⟨(R Z939 u20 20),(R Z5101 u87 87),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z2290 u106 106),(R Z6160 u116 116),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z7178 u82 82) u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4173⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4332 u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5152,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2344,(R (R Z6214 u44 44) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3296 127),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4572,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1491,(R Z5508 u87 87),Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R Z6470 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,(R Z7644 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1814,(R (R Z5750 u96 96) u120 120),Z1814,Z1814⟩,⟨(R (R Z2855 u87 87) u120 120),Z6658,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3761⟩,⟨⟨(R u15 Z739 15),Z4986,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u42 Z2086 42),Z6078,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u127 Z3153 127),(R Z7045 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4365 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1264 90),Z5189,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2377,(R Z6250 u83 83),Z2377,Z2377⟩,⟨Z3392,(R Z7255 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4680,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5615,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2598 49),Z6519,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3619,(R (R Z7680 u44 44) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4849 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1871,Z5785,Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R Z6691 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3826⟩,⟨⟨(R u15 Z759 15),(R Z5018 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u58 58),(R Z6106 u83 83),(R (R (R u42 Z2159 42) u44 44) u58 58),(R (R (R u42 Z2159 42) u44 44) u58 58)⟩,⟨(R Z3203 u58 58),(R Z7114 u92 92),(R Z3203 u58 58),(R Z3203 u58 58)⟩,Z4072⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4466,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1351,(R Z5452 u87 87),Z1351,Z1351⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6288 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R (R Z7333 u83 83) u92 92),Z3460,Z3460⟩⟩,⟨⟨Z459,(R Z4726 u120 120),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5655 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6554,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3660,Z7728,Z3660,Z3660⟩⟩,⟨⟨Z692,(R Z4894 u72 72),Z692,Z692⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5865,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3045 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5054 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2240,Z6146,Z2240,Z2240⟩,⟨(R u63 Z3238 63),Z7141,(R u63 Z3238 63),(R u63 Z3238 63)⟩,Z4140⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4522 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5485 u87 87) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z6411,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3521,(R Z7441 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z519 15),(R Z4756 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1735 u38 38),(R Z5709 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2764,Z6595,Z2764,Z2764⟩,⟨Z3710,(R Z7782 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z718,(R Z4953 u87 87),Z718,Z718⟩,⟨Z1990,(R Z6035 u82 82),Z1990,Z1990⟩,⟨(R Z3096 u44 44),(R Z6996 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z3926⟩,⟨⟨Z1037,Z5123,Z1037,Z1037⟩,⟨(R Z2294 u106 106),(R (R Z6170 u82 82) u83 83),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3258 127),(R Z7189 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4180 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4318 u87 87),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1057 86),Z5134,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2319,(R Z6190 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3265 63),(R Z7217 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z247,(R Z4536 u96 96),Z247,Z247⟩,⟨Z1454,(R Z5497 u87 87),Z1454,Z1454⟩,⟨(R u49 Z2524 49),(R Z6431 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,(R (R Z7573 u44 44) u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4765 u72 72) u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1772,(R Z5715 u96 96),Z1772,Z1772⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6612 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3722,(R Z7791 u116 116),Z3722,Z3722⟩⟩,⟨⟨Z723,(R Z4960 u87 87),Z723,Z723⟩,⟨(R u104 Z2007 104),Z6050,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3124,Z7007,Z3124,Z3124⟩,(R Z3974 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4348 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),Z5166,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2351,(R Z6220 u82 82),Z2351,Z2351⟩,⟨Z3320,(R Z7239 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z309 15),Z4588,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,Z5597,Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6486 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3594,(R Z7650 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z600 68),(R Z4830 u72 72),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),Z5764,(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨Z2912,Z6666,Z2912,Z2912⟩,Z3769⟩,⟨⟨(R u79 Z745 79),(R Z4991 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2122,(R Z6084 u44 44),Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R Z7059 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1320 90),(R Z5438 u87 87),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u102 Z2388 102),(R Z6260 u83 83),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3399,(R (R Z7267 u44 44) u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u1 Z426 1),Z4696,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,Z5639,Z1536,Z1536⟩,⟨(R (R Z2645 u83 83) u116 116),Z6535,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3639,Z7693,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z6702 u116 116),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,Z3831⟩,⟨⟨(R u15 Z764 15),Z5032,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2212 u44 44),Z6126,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u122 Z3214 122),Z7120,(R u122 Z3214 122),(R u122 Z3214 122)⟩,Z4084⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4492,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1364,(R (R Z5459 u87 87) u96 96),Z1364,Z1364⟩,⟨(R Z2477 u44 44),Z6314,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3488,(R Z7353 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R Z480 u26 26),(R Z4739 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1659,(R Z5662 u96 96),Z1659,Z1659⟩,⟨(R u113 Z2731 113),(R Z6560 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3668,Z7746,Z3668,Z3668⟩⟩,⟨⟨Z697,(R (R Z4901 u72 72) u120 120),Z697,Z697⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5871,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3057 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3879⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5092 u87 87),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2276,(R Z6151 u44 44),Z2276,Z2276⟩,⟨(R u63 Z3247 63),(R Z7163 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4322 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5140 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2328,(R Z6196 u82 82),Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R (R Z7222 u44 44) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4544 u96 96) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1465,(R Z5501 u87 87),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6444,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3557,(R Z7600 u44 44),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4801 u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,(R Z5731 u96 96),Z1789,Z1789⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6619 u116 116),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3739,(R Z7833 u44 44),Z3739,Z3739⟩⟩,⟨⟨(R u15 Z730 15),(R Z4964 u87 87),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2029,Z6063,Z2029,Z2029⟩,⟨(R u63 Z3136 63),(R (R Z7028 u44 44) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1235,Z5179,Z1235,Z1235⟩,⟨Z2358,(R Z6226 u82 82),Z2358,Z2358⟩,⟨Z3326,(R (R Z7245 u82 82) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z320 15),Z4636,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1504,(R Z5604 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6498,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3602,(R (R Z7662 u44 44) u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u68 Z609 68),(R Z4837 u72 72),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R u104 Z1849 104),Z5778,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u49 Z2930 49),(R Z6675 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3795⟩,⟨⟨(R u79 Z749 79),(R Z5004 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2134 u106 106),(R Z6090 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3186,Z7098,Z3186,Z3186⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4440,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5442 u87 87),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R Z2397 u106 106),(R Z6272 u83 83),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3434,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z441 65),Z4706,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1546 86),(R Z5647 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2659,Z6540,Z2659,Z2659⟩,⟨Z3645,(R Z7709 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z671,(R (R Z4865 u72 72) u120 120),Z671,Z671⟩,⟨(R u102 Z1905 102),(R Z5832 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u122 (R Z3012 u106 106) 122),(R Z6889 u92 92),(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩,Z3859⟩,⟨⟨(R u15 Z768 15),Z5043,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2219,Z6131,Z2219,Z2219⟩,⟨(R u122 Z3220 122),(R Z7125 u116 116),(R u122 Z3220 122),(R u122 Z3220 122)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4500,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5463 u87 87) u96 96),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u104 Z2494 104),Z6334,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3495,(R Z7366 u83 83),Z3495,Z3495⟩⟩,⟨⟨Z496,(R Z4745 u72 72),Z496,Z496⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5671,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),Z6571,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3684,(R Z7759 u44 44),Z3684,Z3684⟩⟩,⟨⟨Z707,Z4908,Z707,Z707⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5915,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3068,(R (R Z6977 u44 44) u92 92),Z3068,Z3068⟩,Z3883⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5098 u87 87),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2287,Z6156,Z2287,Z2287⟩,⟨(R u127 Z3251 127),Z7168,(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4326 u87 87) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1112 86),(R Z5146 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2340,(R Z6210 u82 82),Z2340,Z2340⟩,⟨(R u63 Z3273 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4552 u96 96),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1473,(R Z5505 u87 87),Z1473,Z1473⟩,⟨(R u113 Z2532 113),(R Z6455 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3575,(R (R Z7638 u44 44) u92 92),Z3575,Z3575⟩⟩,⟨⟨Z577,(R (R Z4807 u72 72) u87 87),Z577,Z577⟩,⟨Z1808,(R (R Z5747 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R Z6654 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R (R Z7843 u44 44) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z734 15),Z4981,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),Z6068,(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3140 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4360 u87 87) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1260 u26 26),Z5186,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u42 Z2367 42),(R Z6242 u83 83),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3375,(R (R Z7252 u44 44) u82 82),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4674,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5612,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,(R Z6514 u44 44),Z2594,Z2594⟩,⟨Z3616,(R Z7676 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4846 u72 72) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5782,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6682 u44 44),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3816⟩,⟨⟨(R u79 Z753 79),(R Z5010 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u42 Z2145 42),(R Z6102 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3200 u58 58),(R Z7110 u92 92),(R Z3200 u58 58),(R Z3200 u58 58)⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4458 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1345,(R Z5448 u87 87),Z1345,Z1345⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6282 u83 83) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z7297 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z450 65),Z4716,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5651 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u20 20),(R Z6550 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3654,(R Z7723 u44 44),Z3654,Z3654⟩⟩,⟨⟨Z689,(R Z4879 u72 72),Z689,Z689⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5856,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3025 63),(R Z6896 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3864⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R Z5051 u120 120),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2236,Z6136,Z2236,Z2236⟩,⟨(R u63 Z3233 63),Z7133,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4508,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,(R Z5472 u87 87),Z1401,Z1401⟩,⟨Z2503,(R Z6402 u92 92),Z2503,Z2503⟩,⟨Z3505,(R Z7423 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R Z507 u106 106),(R Z4749 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5704,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,Z6588,Z2750,Z2750⟩,⟨Z3704,(R Z7766 u116 116),Z3704,Z3704⟩⟩,⟨⟨Z713,Z4917,Z713,Z713⟩,⟨(R u102 Z1970 102),Z6031,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6989 u116 116),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩,(R Z3895 u72 72)⟩,⟨⟨(R Z940 u20 20),Z5115,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2291 u106 106),Z6162,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u127 Z3255 127),(R (R Z7182 u82 82) u83 83),(R u127 Z3255 127),(R u127 Z3255 127)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4337 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5153,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2345,(R (R Z6215 u44 44) u82 82),Z2345,Z2345⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R Z7234 u82 82) u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z300,Z4574,Z300,Z300⟩,⟨Z1492,(R Z5587 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R (R Z6474 u44 44) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3586,(R Z7646 u92 92),Z3586,Z3586⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4811 u72 72) u87 87),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1815,(R (R Z5751 u96 96) u120 120),Z1815,Z1815⟩,⟨Z2860,Z6659,Z2860,Z2860⟩,Z3762⟩,⟨⟨(R u15 Z741 15),Z4987,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u42 Z2089 42),Z6079,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u127 Z3154 127),(R Z7047 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4366 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u90 Z1265 90),(R Z5191 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2378,(R Z6254 u83 83),Z2378,Z2378⟩,⟨Z3393,(R Z7259 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z406,(R Z4684 u120 120),Z406,Z406⟩,⟨(R u90 Z1532 90),Z5616,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2609 49),(R Z6522 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3620,(R (R Z7682 u92 92) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4851 u72 72) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1892 u38 38),(R Z5786 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6692 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3827⟩,⟨⟨(R u15 Z760 15),Z5019,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u42 Z2162 42) u44 44) u58 58),(R Z6108 u83 83),(R (R (R u42 Z2162 42) u44 44) u58 58),(R (R (R u42 Z2162 42) u44 44) u58 58)⟩,⟨(R u122 Z3208 122),(R (R Z7115 u92 92) u116 116),(R u122 Z3208 122),(R u122 Z3208 122)⟩,Z4074⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4470 u96 96),(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1355,(R Z5453 u87 87),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6298,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z7343 u83 83),Z3462,Z3462⟩⟩,⟨⟨(R u42 Z463 42),Z4732,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R Z1628 u24 24),(R Z5658 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),Z6555,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3661,(R Z7730 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z693,(R Z4897 u72 72),Z693,Z693⟩,⟨(R u102 Z1955 102),(R Z5867 u120 120),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3049 127),(R Z6906 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3874⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5056,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2241,Z6147,Z2241,Z2241⟩,⟨(R u63 Z3239 63),(R Z7147 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4524 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5486 u87 87),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2514 49),Z6414,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3524,(R Z7448 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4757 u72 72) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1762 u106 106),(R Z5711 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2775 u22 22),Z6607,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3713,Z7783,Z3713,Z3713⟩⟩,⟨⟨Z719,(R Z4954 u87 87),Z719,Z719⟩,⟨(R Z2001 u40 40),(R Z6036 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3097 u44 44) u58 58),Z6997,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩,Z3950⟩,⟨⟨Z1038,(R Z5124 u120 120),Z1038,Z1038⟩,⟨Z2295,(R (R Z6172 u82 82) u83 83),Z2295,Z2295⟩,⟨(R u127 Z3259 127),(R (R Z7190 u82 82) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4319 u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),(R Z5135 u120 120),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2321,(R Z6191 u82 82),Z2321,Z2321⟩,⟨(R u63 Z3266 63),(R Z7218 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4538 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1455,(R Z5498 u87 87),Z1455,Z1455⟩,⟨(R u113 Z2525 113),Z6436,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3543,Z7586,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z550 79),(R Z4766 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1774,(R Z5716 u96 96),Z1774,Z1774⟩,⟨(R u102 Z2787 102),Z6615,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3733,(R Z7803 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z726 15),(R Z4961 u87 87),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z2009 104),(R Z6054 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3125 63),(R Z7022 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z3975 u72 72)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4350 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2352,(R (R Z6222 u82 82) u116 116),Z2352,Z2352⟩,⟨Z3321,(R Z7242 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z314 15),Z4628,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1499,(R Z5598 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6488 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,(R Z7652 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z602 68),(R Z4834 u72 72),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z5765 u120 120),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u49 Z2926 49),Z6667,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3773⟩,⟨⟨(R u79 Z746 79),Z5000,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),Z6086,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),(R Z7070 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4426 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u122 (R u90 Z1321 90) 122),(R Z5439 u87 87),(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨(R u102 Z2389 102),(R Z6262 u83 83),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3417,(R (R Z7278 u44 44) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z434 65),(R Z4698 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5640 u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2652,Z6536,Z2652,Z2652⟩,⟨Z3641,(R Z7694 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4857 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1899 102),Z5827,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z6703 u116 116),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,Z3832⟩,⟨⟨(R u15 Z765 15),(R Z5033 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2214 u44 44),Z6127,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u122 Z3215 122),Z7122,(R u122 Z3215 122),(R u122 Z3215 122)⟩,Z4092⟩⟩,⟨⟨⟨Z194,Z4494,Z194,Z194⟩,⟨Z1366,(R (R Z5460 u87 87) u96 96),Z1366,Z1366⟩,⟨(R Z2478 u40 40),Z6318,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3489,(R Z7354 u83 83),Z3489,Z3489⟩⟩,⟨⟨Z486,(R (R Z4740 u72 72) u96 96),Z486,Z486⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5668,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2732 113),Z6562,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3670,(R Z7754 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z702,(R (R Z4902 u72 72) u120 120),Z702,Z702⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5872 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3061 127),(R Z6971 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3880⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5094 u87 87),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2277,(R Z6152 u44 44),Z2277,Z2277⟩,⟨(R u127 Z3248 127),(R (R Z7164 u44 44) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4323 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5142 u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2331,(R Z6198 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3270 63),(R Z7223 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4546 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1467,(R Z5502 u87 87),Z1467,Z1467⟩,⟨(R u113 Z2529 113),(R Z6450 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3559,(R Z7618 u44 44),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1791,(R Z5739 u96 96),Z1791,Z1791⟩,⟨Z2806,(R Z6620 u116 116),Z2806,Z2806⟩,⟨Z3746,(R (R Z7834 u44 44) u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u15 Z731 15),(R Z4965 u87 87),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6064,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u63 Z3137 63),Z7032,(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z3991 u72 72) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z4355 u87 87),Z35,Z35⟩,⟨(R Z1256 u26 26),Z5183,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u42 Z2360 42),(R Z6227 u82 82),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3327,(R Z7248 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z341 79),(R Z4638 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1510,(R (R Z5605 u96 96) u120 120),Z1510,Z1510⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6502,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3613,(R (R Z7664 u92 92) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4838 u72 72) u96 96),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5779,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u49 Z2932 49),(R Z6676 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3800⟩,⟨⟨(R u79 Z750 79),(R Z5007 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2135,(R Z6091 u116 116),Z2135,Z2135⟩,⟨Z3197,(R Z7107 u92 92),Z3197,Z3197⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4448,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R (R Z5443 u87 87) u96 96),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6274 u44 44) u83 83),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3437,(R (R Z7285 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z446 65),(R Z4710 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z5648,Z1553,Z1553⟩,⟨Z2664,Z6546,Z2664,Z2664⟩,⟨Z3649,(R Z7718 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z676,(R Z4866 u72 72),Z676,Z676⟩,⟨(R u102 Z1906 102),Z5833,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩,Z3860⟩,⟨⟨(R u79 Z785 79),(R Z5044 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2223,Z6132,Z2223,Z2223⟩,⟨(R u122 Z3222 122),Z7126,(R u122 Z3222 122),(R u122 Z3222 122)⟩,Z4108⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4502 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1390 u92 92),(R Z5469 u87 87),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u104 Z2495 104),(R Z6338 u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3496,(R (R Z7383 u44 44) u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u90 Z497 90),(R Z4746 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5681,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),Z6580,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3686,(R (R Z7760 u44 44) u116 116),Z3686,Z3686⟩⟩,⟨⟨Z708,Z4909,Z708,Z708⟩,⟨(R u102 Z1967 102),(R Z5935 u44 44),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3071,(R Z6978 u92 92),Z3071,Z3071⟩,Z3884⟩,⟨⟨Z934,(R (R Z5099 u87 87) u120 120),Z934,Z934⟩,⟨Z2288,(R Z6158 u116 116),Z2288,Z2288⟩,⟨(R u127 Z3252 127),(R (R (R Z7176 u82 82) u83 83) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4328 u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5147 u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2342,(R Z6211 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R (R Z7229 u82 82) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4560,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1479,(R (R Z5506 u87 87) u120 120),Z1479,Z1479⟩,⟨(R u113 Z2534 113),(R Z6458 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3581,(R Z7639 u92 92),Z3581,Z3581⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4808 u72 72) u87 87),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1812,(R Z5748 u96 96),Z1812,Z1812⟩,⟨(R u127 Z2846 127),(R Z6655 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R (R Z7846 u44 44) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z735 15),Z4983,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨(R u127 Z3151 127),(R Z7042 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4362 u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1261,(R Z5187 u120 120),Z1261,Z1261⟩,⟨(R Z2372 u38 38),(R Z6244 u83 83),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3378,(R Z7253 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4676,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5613,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2596 49),(R Z6515 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3617,(R (R Z7678 u44 44) u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z634 15),(R Z4847 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u68 Z1859 68),(R Z5783 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6683 u44 44),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩,Z3817⟩,⟨⟨(R u79 Z754 79),(R Z5011 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u42 Z2154 42),(R Z6103 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3201,(R Z7112 u92 92),Z3201,Z3201⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4460 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1349,(R Z5450 u87 87),Z1349,Z1349⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6283 u83 83) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R Z7321 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z452 65),Z4718,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5652,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6551 u44 44),Z2700,Z2700⟩,⟨Z3656,(R (R Z7724 u44 44) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z690,(R Z4882 u72 72),Z690,Z690⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5863 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3031 63),Z6899,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3866⟩,⟨⟨Z811,Z5052,Z811,Z811⟩,⟨Z2237,Z6139,Z2237,Z2237⟩,⟨(R u63 Z3235 63),(R Z7134 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4130 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4510,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R Z5483 u87 87),Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z6403 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,(R Z7424 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z512,(R Z4750 u72 72),Z512,Z512⟩,⟨Z1712,(R Z5706 u120 120),Z1712,Z1712⟩,⟨Z2753,(R Z6591 u116 116),Z2753,Z2753⟩,⟨Z3706,Z7770,Z3706,Z3706⟩⟩,⟨⟨Z714,Z4919,Z714,Z714⟩,⟨(R u102 Z1975 102),Z6032,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z3094 u44 44) u58 58),Z6990,(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩,Z3903⟩,⟨⟨(R Z941 u20 20),(R Z5116 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2292 u106 106),Z6163,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3256 127),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4339 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,(R Z5154 u120 120),Z1141,Z1141⟩,⟨Z2347,(R (R Z6216 u44 44) u82 82),Z2347,Z2347⟩,⟨Z3317,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z302 15),Z4576,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1494,Z5588,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R (R Z6476 u44 44) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3587,(R (R Z7647 u44 44) u92 92),Z3587,Z3587⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4812 u72 72) u87 87),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1817,(R Z5752 u96 96),Z1817,Z1817⟩,⟨Z2870,Z6660,Z2870,Z2870⟩,Z3763⟩,⟨⟨(R u79 Z742 79),(R Z4988 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u42 Z2090 42),Z6080,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u127 Z3162 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4367 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u90 Z1267 90),Z5192,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u102 Z2382 102),(R Z6255 u83 83),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3394,(R (R Z7260 u44 44) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z414 1),Z4688,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1533 90),Z5628,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2610 49),Z6526,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3632,Z7688,Z3632,Z3632⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4853 u72 72) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1893 u38 38),(R Z5787 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),Z6694,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3828⟩,⟨⟨(R u15 Z761 15),Z5020,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u122 Z3209 122),(R Z7116 u92 92),(R u122 Z3209 122),(R u122 Z3209 122)⟩,Z4076⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z4472 u96 96),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1356,(R (R Z5454 u87 87) u96 96),Z1356,Z1356⟩,⟨Z2454,(R Z6302 u92 92),Z2454,Z2454⟩,⟨Z3464,(R Z7345 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R u42 Z466 42),(R Z4733 u72 72),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1629,(R Z5659 u96 96),Z1629,Z1629⟩,⟨(R u49 Z2717 49),Z6556,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3663,(R Z7736 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z694,(R (R Z4898 u72 72) u120 120),Z694,Z694⟩,⟨(R u102 Z1957 102),Z5868,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z3050 127),(R Z6907 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5089 u87 87),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2273,Z6148,Z2273,Z2273⟩,⟨(R u63 Z3241 63),Z7150,(R u63 Z3241 63),(R u63 Z3241 63)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4530 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5487 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u49 Z2515 49),Z6418,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3525,(R Z7479 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z539 79),(R Z4758 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1765,(R Z5712 u96 96),Z1765,Z1765⟩,⟨(R (R Z2776 u22 22) u38 38),Z6608,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3716,(R Z7784 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z720,(R (R Z4955 u87 87) u96 96),Z720,Z720⟩,⟨(R Z2002 u40 40),(R Z6038 u83 83),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 Z3100 122),(R Z6998 u116 116),(R u122 Z3100 122),(R u122 Z3100 122)⟩,Z3954⟩,⟨⟨(R Z1044 u22 22),Z5125,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2300,(R Z6174 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3261 127),(R Z7192 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4184⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25318 ok25318)
