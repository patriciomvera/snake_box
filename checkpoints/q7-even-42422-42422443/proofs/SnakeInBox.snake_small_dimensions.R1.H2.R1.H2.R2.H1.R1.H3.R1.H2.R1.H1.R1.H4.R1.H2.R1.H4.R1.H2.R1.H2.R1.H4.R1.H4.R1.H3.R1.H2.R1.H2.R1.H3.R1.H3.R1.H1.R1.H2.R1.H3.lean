import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s19356 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13825064984) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 990885382885965866) (lf 125355399856260) (lf 125355399856260)) (node (lf 14832787605) (lf 6936777505910978658346) (lf 14832787605) (lf 14832787605)) (lf 139104127525053)) (node (node (lf 9731907717) (lf 131952670539872) (lf 9731907717) (lf 9731907717)) (node (lf 4094058533) (lf 936859779543466058) (lf 4094058533) (lf 4094058533)) (node (lf 1892581) (lf 114356189265988) (lf 1892581) (lf 1892581)) (lf 3195173)) (node (node (lf 82209907429036952849072136) (lf 138546787385430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 139100906021021) (lf 666609713886167052) (lf 139100906021021) (lf 139100906021021)) (lf 15772246187) (lf 3318163)) (node (node (lf 51129505521677) (lf 1004393986301149204) (lf 51129505521677) (lf 51129505521677)) (node (lf 14832771275) (lf 1062930883168206868) (lf 14832771275) (lf 14832771275)) (lf 16846315731) (lf 14631067738))) (node (node (node (lf 1204363) (lf 1135012667535654936) (lf 1204363) (lf 1204363)) (node (lf 92919873962120) (lf 129749620351024) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133398212635) (lf 909830483788398640) (lf 51133398212635) (lf 51133398212635)) (lf 2056415)) (node (node (lf 11476787339) (lf 12483231802) (lf 11476787339) (lf 11476787339)) (node (lf 3691405351) (lf 1062963868517261392) (lf 3691405351) (lf 3691405351)) (lf 7315726437) (lf 3178801)) (node (node (lf 5570256915) (lf 666607518017028104) (lf 5570256915) (lf 5570256915)) (node (lf 4362575921) (lf 936825693676109836) (lf 4362575921) (lf 4362575921)) (lf 7584211023) (lf 3506539)) (node (node (lf 103914386137229) (lf 1004423673115541524) (lf 103914386137229) (lf 103914386137229)) (node (lf 1695823) (lf 765702103586127908) (lf 1695823) (lf 1695823)) (lf 7986798679) (lf 10939727968))) (node (node (node (lf 10000343173) (lf 10469769244) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 1062952873400983612) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567320846489067610) (lf 114356189265968) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304157569216)) (node (node (lf 10537279629) (lf 16107110512) (lf 10537279629) (lf 10537279629)) (node (lf 532505) (lf 134148204068959) (lf 532505) (lf 532505)) (lf 7986815079) (lf 3342661)) (node (node (lf 10537312389) (lf 1004423672310235144) (lf 10537312389) (lf 10537312389)) (node (lf 1459221259480481796) (lf 9002947933666353479692) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 62129856946257) (lf 3187075)) (node (node (lf 1826971) (lf 1004411579561197604) (lf 1826971) (lf 1826971)) (node (lf 1712209) (lf 846766896878944292) (lf 1712209) (lf 1712209)) (lf 8255266907) (lf 9664659472))) (node (node (node (lf 11208302727) (lf 12215189558) (lf 11208302727) (lf 11208302727)) (node (lf 1369155863667154990) (lf 129749620613188) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1827023) (lf 1098981670956597308) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 11745222791) (lf 1080969471202164800) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 936823494652854280) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742795) (lf 3244369)) (node (node (lf 6107144219) (lf 122604942295052) (lf 6107144219) (lf 6107144219)) (node (lf 1712265) (lf 9002776801278559600660) (lf 1712265) (lf 1712265)) (lf 132507124990160) (lf 1335320)) (node (node (lf 12953329809) (lf 122606686961702) (lf 12953329809) (lf 12953329809)) (node (lf 1728595) (lf 9003074047650059616292) (lf 1728595) (lf 1728595)) (lf 68727329366077) (lf 10469212184)))) (node (node (node (node (lf 548869) (lf 16107044888) (lf 548869) (lf 548869)) (node (lf 10847144912192639614982) (lf 1099000916034355242) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2007189) (lf 936842186350690346) (lf 2007189) (lf 2007189)) (lf 9445872513899808129212)) (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (node (lf 7852154917) (lf 1004423676739420234) (lf 7852154917) (lf 7852154917)) (node (lf 1876131) (lf 134148204068932) (lf 1876131) (lf 1876131)) (lf 3162407)) (node (node (lf 114909770817677) (lf 1135039055815114848) (lf 114909770817677) (lf 114909770817677)) (node (lf 1135012671898730652) (lf 9002677717688710758412) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 68727060930661) (lf 3473761)) (node (node (lf 51131384569869) (lf 122605479002132) (lf 51131384569869) (lf 51131384569869)) (node (lf 14832722061) (lf 936830093333495828) (lf 14832722061) (lf 14832722061)) (lf 8389566579) (lf 1335416))) (node (node (node (lf 1089541) (lf 1135026961187029016) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 1004406082942500914) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961242) (lf 1062952873400696880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1958079)) (node (node (lf 7453250302387237781643) (lf 138551351017536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 115455701016658) (lf 100617327796375) (lf 100617327796375)) (lf 7852630117) (lf 3359035)) (node (node (lf 12013707411) (lf 1004393985495842824) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231151776) (lf 801717706465624076) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16175194347) (lf 3309933)) (node (node (lf 8117414157133615939724) (lf 1062972117538930708) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 61028197556295) (lf 891802890870849572) (lf 61028197556295) (lf 61028197556295)) (lf 16577781943) (lf 79172890460176))) (node (node (node (lf 11074183301) (lf 783712105122873372) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 122608834625604) (lf 131403384971407) (lf 131403384971407)) (node (lf 16980353243) (lf 134148204068912) (lf 16980353243) (lf 16980353243)) (lf 3285391)) (node (node (lf 1140973579) (lf 837765196256067630) (lf 1140973579) (lf 1140973579)) (node (lf 1531963) (lf 630578719186059272) (lf 1531963) (lf 1531963)) (lf 6912794663) (lf 3293511)) (node (node (lf 5838675991) (lf 1062972116733624328) (lf 5838675991) (lf 5838675991)) (node (lf 47834057990151) (lf 738671705970737172) (lf 47834057990151) (lf 47834057990151)) (lf 62129722695761) (lf 3416479)) (node (node (lf 8191210140627507527822) (lf 936838888822538276) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62128917192721) (lf 90166933356580) (lf 62128917192721) (lf 62128917192721)) (lf 16846315739) (lf 837748703581650960))) (node (node (node (lf 11208417415) (lf 14631108698) (lf 11208417415) (lf 11208417415)) (node (lf 3959840787) (lf 909835982755938374) (lf 3959840787) (lf 3959840787)) (node (lf 12987084341976450596896) (lf 8707800054874742849596) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3457297)) (node (node (lf 1187857) (lf 113256140816462) (lf 1187857) (lf 1187857)) (node (lf 4362575931) (lf 9002812823478508863496) (lf 4362575931) (lf 4362575931)) (lf 8255266891) (lf 3195219)) (node (node (lf 10537361555) (lf 936825694683004940) (lf 10537361555) (lf 10537361555)) (node (lf 12175328519692063694914) (lf 909808493555744788) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1990771) (lf 85769960316956)) (node (node (lf 352291) (lf 1004411579695415334) (lf 352291) (lf 352291)) (node (lf 12470404365078690807826) (lf 1062940778772693030) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 114852675792889672658288700) (lf 1080949679992307736)))) (node (node (node (node (lf 286739) (lf 95665565057048) (lf 286739) (lf 286739)) (node (lf 100616656707719) (lf 108858027065392) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834326425623) (lf 8707800044979138199594) (lf 47834326425623) (lf 47834326425623)) (lf 1007727)) (node (node (lf 2885804043) (lf 113261912113206) (lf 2885804043) (lf 2885804043)) (node (lf 958525) (lf 1099000918181838922) (lf 958525) (lf 958525)) (node (lf 1892515) (lf 1098992666073170000) (lf 1892515) (lf 1892515)) (lf 3162411)) (node (node (lf 936836693155233932) (lf 14965833791) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 516155) (lf 738667311682322444) (lf 516155) (lf 516155)) (lf 16175177963) (lf 3228003)) (node (node (lf 86322065875085) (lf 122605479165972) (lf 86322065875085) (lf 86322065875085)) (node (lf 15906513037) (lf 1098959680724336660) (lf 15906513037) (lf 15906513037)) (lf 13724936103172250681444) (lf 100066497658934))) (node (node (node (lf 4630585349) (lf 131949449314328) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 122607492726834) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224371956933029675162) (lf 129749620391984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658034801)) (node (node (lf 9887580933094851559428) (lf 13825409102) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1107989974220161174) (lf 1098993765584724050) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7852564517) (lf 3375425)) (node (node (lf 14161436819) (lf 74773166587912) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 936825693676273676) (lf 614467) (lf 614467)) (lf 16040943823) (lf 3457393)) (node (node (lf 86441664369572614215221262) (lf 1004396186398179364) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967755) (lf 1062939679261065252) (lf 131405666967755) (lf 131405666967755)) (lf 70926621122665) (lf 92368641196048))) (node (node (node (lf 2617319431) (lf 9297996768450533867548) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260750) (lf 114355585286212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810589) (lf 936846584397201458) (lf 1810589) (lf 1810589)) (lf 3350935)) (node (node (lf 5301723143) (lf 837769594302578742) (lf 5301723143) (lf 5301723143)) (node (lf 94905178124558541550665754) (lf 9002677715489687502856) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16577781927) (lf 3260747)) (node (node (lf 12282159251) (lf 1004384090159480844) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 7674584206371291693076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926084153425) (lf 3473791)) (node (node (lf 6509830173) (lf 990882084351082532) (lf 6509830173) (lf 6509830173)) (node (lf 12396716473473078771728) (lf 8117504231320823922724) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16846119099) (lf 927820696129224720))) (node (node (node (lf 1188959098322862084) (lf 16912810108) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837769598262853778) (lf 990900776048754758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876647) (lf 1098981670956892220) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 26939175837705) (lf 113257751511118) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107771) (lf 1062924286098440200) (lf 8389107771) (lf 8389107771)) (lf 16040960235) (lf 3359063)) (node (node (lf 12550627475) (lf 1004423672578670604) (lf 12550627475) (lf 12550627475)) (node (lf 99740291233317385788735498) (lf 1062930883168043028) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8255332435) (lf 102265857007674)) (node (node (lf 1400995) (lf 1004423674323501094) (lf 1400995) (lf 1400995)) (node (lf 16309248211) (lf 9002857875967457067046) (lf 16309248211) (lf 16309248211)) (lf 139105067245757) (lf 100066832859160)))) (node (node (node (node (lf 1204357) (lf 102262634922008) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 115455096930352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51133398278219) (lf 1062947375842476080) (lf 51133398278219) (lf 51133398278219)) (lf 2105583)) (node (node (lf 9597722763) (lf 131953610063926) (lf 9597722763) (lf 9597722763)) (node (lf 4093943829) (lf 1004423677142073424) (lf 4093943829) (lf 4093943829)) (lf 1990851) (lf 3408175)) (node (node (lf 1543675923) (lf 122610311200831) (lf 1543675923) (lf 1543675923)) (node (lf 1564859) (lf 747674510937079820) (lf 1564859) (lf 1564859)) (lf 16980484325) (lf 3211625)) (node (node (lf 103914654638229) (lf 936830092729516052) (lf 103914654638229) (lf 103914654638229)) (node (lf 129756332376204) (lf 7674593222366639472676) (lf 129756332376204) (lf 129756332376204)) (lf 2023543) (lf 1080977167783411747))) (node (node (node (lf 2483200005) (lf 92369446699036) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 1004411581171810364) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725987057755) (lf 1062958370958917680) (lf 68725987057755) (lf 68725987057755)) (lf 8657838145)) (node (node (lf 1206980094371930116) (lf 138553095848026) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 450585) (lf 1062972122370768988) (lf 450585) (lf 450585)) (lf 16443547813) (lf 3195205)) (node (node (lf 1946329107) (lf 909801897895477256) (lf 1946329107) (lf 1946329107)) (node (lf 1728707) (lf 891789699013197836) (lf 1728707) (lf 1728707)) (lf 16040714415) (lf 3252619)) (node (node (lf 1564833) (lf 1004406082002976804) (lf 1564833) (lf 1564833)) (node (lf 8191291231262545068174) (lf 8117369123332002562084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389615723) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 981870488727535644) (lf 4764917767) (lf 4764917767)) (node (lf 62126769446959) (lf 120952655151172) (lf 62126769446959) (lf 62126769446959)) (node (lf 778331) (lf 1062947375842918450) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 11745239183) (lf 9298023806540972556346) (lf 11745239183) (lf 11745239183)) (node (lf 138001394393267) (lf 765686708007419912) (lf 138001394393267) (lf 138001394393267)) (lf 1621361843598311524) (lf 3490127)) (node (node (lf 1677893641) (lf 76972189679628) (lf 1677893641) (lf 1677893641)) (node (lf 1035941177349128326) (lf 747678905225494548) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 111225898279995991998988336) (lf 927831143100301328)) (node (node (lf 6509830161) (lf 1062972118612672548) (lf 6509830161) (lf 6509830161)) (node (lf 16174948559) (lf 990882084955062308) (lf 16174948559) (lf 16174948559)) (lf 70926889558109) (lf 1134986279256850448))) (node (node (node (lf 92918464454791) (lf 102265856655418) (lf 92918464454791) (lf 92918464454791)) (node (lf 499763) (lf 1062958370959122502) (lf 499763) (lf 499763)) (node (lf 942187) (lf 1062958370958917700) (lf 942187) (lf 942187)) (lf 3473695)) (node (node (lf 44532435656713) (lf 119853210615894) (lf 44532435656713) (lf 44532435656713)) (node (lf 68723839311901) (lf 1062924286098735112) (lf 68723839311901) (lf 68723839311901)) (lf 16040943819) (lf 3490139)) (node (node (lf 1286173) (lf 1062972117002059788) (lf 1286173) (lf 1286173)) (node (lf 15772377291) (lf 9002812830075578630164) (lf 15772377291) (lf 15772377291)) (lf 16443662547) (lf 12215148598)) (node (node (lf 125905424130181) (lf 93464864260138) (lf 125905424130181) (lf 125905424130181)) (node (lf 1810643) (lf 9003074048749571244070) (lf 1810643) (lf 1810643)) (lf 141304224653501) (lf 11677319192))))) (node (node (node (node (node (lf 90117) (lf 704536) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 1004423674591936554) (lf 1368103) (lf 1368103)) (node (lf 16443400341) (lf 9002812842170206535722) (lf 16443400341) (lf 16443400341)) (lf 9445872513900345131228)) (node (node (lf 11342520453) (lf 11275272288) (lf 11342520453) (lf 11342520453)) (node (lf 4094058517) (lf 945866978798223434) (lf 4094058517) (lf 4094058517)) (node (lf 1925349) (lf 1062963868517138500) (lf 1925349) (lf 1925349)) (lf 3227941)) (node (node (lf 79724190736521) (lf 1080983764853325914) (lf 79724190736521) (lf 79724190736521)) (node (lf 139101174472861) (lf 666609715228344332) (lf 139101174472861) (lf 139101174472861)) (lf 9224444023324234301610) (lf 3375457)) (node (node (lf 33537050976269) (lf 765693306889125908) (lf 33537050976269) (lf 33537050976269)) (node (lf 15906513099) (lf 1098959680724041748) (lf 15906513099) (lf 15906513099)) (lf 16846315699) (lf 1335392))) (node (node (node (lf 1335435) (lf 119853210615832) (lf 1335435) (lf 1335435)) (node (lf 92919873962120) (lf 134148203733040) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033349713947) (lf 936852081955274800) (lf 50033349713947) (lf 50033349713947)) (lf 2023663)) (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (node (lf 7986405415) (lf 1098992666073096272) (lf 7986405415) (lf 7986405415)) (lf 7852597349) (lf 3211569)) (node (node (lf 5570453523) (lf 1004384089891045384) (lf 5570453523) (lf 5570453523)) (node (lf 96718788228421268288176160) (lf 990868890009862156) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7584210991) (lf 3178861)) (node (node (lf 121508719730829) (lf 81370840555540) (lf 121508719730829) (lf 121508719730829)) (node (lf 44535523139655) (lf 801730896981262372) (lf 44535523139655) (lf 44535523139655)) (lf 7986798647) (lf 9663873040))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 1062972120223285308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1567305453124927516) (lf 1062963868517138480) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3162371)) (node (node (lf 10537246853) (lf 138554572243056) (lf 10537246853) (lf 10537246853)) (node (lf 991297) (lf 134155384815720) (lf 991297) (lf 991297)) (lf 7047274567) (lf 3162439)) (node (node (lf 85771907383428) (lf 74773770788872) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459221259480481796) (lf 1062926485121990668) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 62129856946225) (lf 3219847)) (node (node (lf 1237135) (lf 909817291058266148) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 8707709969688055742500) (lf 62128917192783) (lf 62128917192783)) (lf 8255135803) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 12886278208) (lf 13355786375) (lf 13355786375)) (node (lf 1369155863667154960) (lf 129757338239044) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 70925010313297) (lf 909830485801779260) (lf 70925010313297) (lf 70925010313297)) (lf 3326221)) (node (node (lf 13892706439) (lf 1080969471739166784) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 1062924286098276360) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7315742763) (lf 3260753)) (node (node (lf 3959644179) (lf 891789698409218060) (lf 3959644179) (lf 3959644179)) (node (lf 13960265864) (lf 846758097833033748) (lf 13960265864) (lf 13960265864)) (lf 1153054011731837136) (lf 1597464)) (node (node (lf 105563922071696) (lf 1004400584578973734) (lf 105563922071696) (lf 105563922071696)) (node (lf 63228026216531) (lf 846767993437683750) (lf 63228026216531) (lf 63228026216531)) (lf 68727329235005) (lf 864776894657298456)))) (node (node (node (node (lf 90119) (lf 983064) (lf 90119) (lf 90119)) (node (lf 100617059377319) (lf 103360468844592) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443482261) (lf 93465468239914) (lf 16443482261) (lf 16443482261)) (lf 9335178535360133824700)) (node (node (lf 1812045835) (lf 11677925422) (lf 1812045835) (lf 1812045835)) (node (lf 7852154901) (lf 111057654505546) (lf 7852154901) (lf 7852154901)) (node (lf 1925351) (lf 1099008059235991620) (lf 1925351) (lf 1925351)) (lf 3211559)) (node (node (lf 720655664502898824) (lf 1135039055815180400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138551150198940) (lf 6567779557548658819084) (lf 138551150198940) (lf 138551150198940)) (lf 13429788193594314408036) (lf 3490145)) (node (node (lf 85837127663781805736280084) (lf 1004400583371014164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463885) (lf 8707800032884510294036) (lf 15906463885) (lf 15906463885)) (lf 68727597867109) (lf 983107))) (node (node (node (lf 872488965) (lf 131948912312344) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 122607492431922) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357895706) (lf 1098981670956531760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445859000902036996286)) (node (node (lf 1155085) (lf 119860592590926) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 122609640210514) (lf 135801968418983) (lf 135801968418983)) (lf 7315693637) (lf 3391803)) (node (node (lf 14161191059) (lf 74773166424072) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922720) (lf 9002812825677532119052) (lf 140750441922720) (lf 140750441922720)) (lf 16175194343) (lf 3342701)) (node (node (lf 8117414155484147122316) (lf 1098959680724262932) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 43435743043599) (lf 909817289648767012) (lf 43435743043599) (lf 43435743043599)) (lf 135805928259766) (lf 702640714760290320))) (node (node (node (lf 738671712145571973) (lf 819740902141902876) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 131403384938639) (lf 111057050353732) (lf 131403384938639) (lf 131403384938639)) (node (lf 16980353243) (lf 1099008059235991600) (lf 16980353243) (lf 16980353243)) (lf 3293443)) (node (node (lf 3154255887) (lf 864786792409727022) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 7674476113383164837896) (lf 32439015923739) (lf 32439015923739)) (lf 16040911047) (lf 3162443)) (node (node (lf 5838659603) (lf 1098953083654496264) (lf 5838659603) (lf 5838659603)) (node (lf 56630687883271) (lf 6567779561946705330196) (lf 56630687883271) (lf 56630687883271)) (lf 62129722695729) (lf 3359103)) (node (node (lf 1318945) (lf 1004417077119418404) (lf 1318945) (lf 1318945)) (node (lf 1513271053890756686) (lf 1098968476817063972) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16846315707) (lf 864770299735310352))) (node (node (node (lf 13355901063) (lf 1376352) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 1004413780866187334) (lf 102816619585683) (lf 102816619585683)) (node (lf 843877) (lf 9002947960054632546364) (lf 843877) (lf 843877)) (lf 3490065)) (node (node (lf 9346855575561) (lf 981897974907617358) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738222026781) (lf 7674692286165279014920) (lf 35738222026781) (lf 35738222026781)) (lf 8255266859) (lf 3227987)) (node (node (lf 10537361547) (lf 945832893937762316) (lf 10537361547) (lf 10537361547)) (node (lf 12175256455500754599946) (lf 936830091722620948) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7852679251) (lf 85769960579100)) (node (node (lf 417827) (lf 1004413778718703654) (lf 417827) (lf 417827)) (node (lf 12470512451469747699730) (lf 1098969576328527910) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 114852675792889672121417788) (lf 85769960259608)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864791188308672536) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 122608834625584) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248672278) (lf 1062942977796407338) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457138689183988937637950)) (node (node (lf 2885902347) (lf 12214517814) (lf 2885902347) (lf 2885902347)) (node (lf 303125) (lf 945870277333106768) (lf 303125) (lf 303125)) (node (lf 1990891) (lf 9003074071839315427408) (lf 1990891) (lf 1990891)) (lf 3244331)) (node (node (lf 936836693155233928) (lf 122608834625599) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 516151) (lf 8707601870102859120652) (lf 516151) (lf 516151)) (lf 16980484331) (lf 3309923)) (node (node (lf 103914386186381) (lf 1004411578487455764) (lf 103914386186381) (lf 103914386186381)) (node (lf 15906611341) (lf 9003074038853966594068) (lf 15906611341) (lf 15906611341)) (lf 16980549875) (lf 102262634922019))) (node (node (node (lf 1409392645) (lf 138546787581976) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649227) (lf 1098976173398679602) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 134148203774000) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658034785)) (node (node (lf 1206973497100812292) (lf 983126) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1107989974220062870) (lf 1099000918718709842) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6778560549) (lf 3506497)) (node (node (lf 7748434236364146507923) (lf 122604673859592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 76972793823244) (lf 680003) (lf 680003)) (lf 16040943791) (lf 3482023)) (node (node (lf 1319067) (lf 90166329212964) (lf 1319067) (lf 1319067)) (node (lf 131405532717255) (lf 1098968476816900132) (lf 131405532717255) (lf 131405532717255)) (lf 8121131113) (lf 1080956279210246160))) (node (node (node (lf 4764803079) (lf 864776898415689756) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664227982) (lf 122609505796164) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353181) (lf 1098976173398458418) (lf 16980353181) (lf 16980353181)) (lf 3178761)) (node (node (lf 5301985295) (lf 864791192066850870) (lf 5301985295) (lf 5301985295)) (node (lf 94905178124558541550600218) (lf 7674584199774221926408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15503777959) (lf 3293515)) (node (node (lf 12282159239) (lf 738667311078342668) (lf 12282159239) (lf 12282159239)) (node (lf 12027736550504384708614) (lf 738671709728833556) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 70926084153393) (lf 3506559)) (node (node (lf 2214797329) (lf 1004423674189283364) (lf 2214797329) (lf 2214797329)) (node (lf 1712335) (lf 936838889426518052) (lf 1712335) (lf 1712335)) (lf 2072701) (lf 9298086833846011674640))) (node (node (node (lf 1188963496369373188) (lf 864791195288076342) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1089973376620322978) (lf 1004423676470984774) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 942183) (lf 9003074060844199149628) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 44531361882121) (lf 1135020364117311566) (lf 44531361882121) (lf 44531361882121)) (node (lf 68723570860061) (lf 936823496263729160) (lf 68723570860061) (lf 68723570860061)) (lf 16846266603) (lf 3424599)) (node (node (lf 12550627467) (lf 76972794044428) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 1098959680723877908) (lf 14698537163) (lf 14698537163)) (lf 7718199347) (lf 11275624544)) (node (node (lf 1466531) (lf 122606687420454) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 936839987327434790) (lf 14698569875) (lf 14698569875)) (lf 139105067180221) (lf 11274993688)))) (node (node (node (node (lf 1335429) (lf 927847081589604376) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 122609640030256) (lf 92919941079177) (lf 92919941079177)) (node (lf 67626206978131) (lf 1098976173398310960) (lf 67626206978131) (lf 67626206978131)) (lf 2105567)) (node (node (lf 10403029131) (lf 12214796342) (lf 10403029131) (lf 10403029131)) (node (lf 7852236837) (lf 114356189388880) (lf 7852236837) (lf 7852236837)) (lf 1990819) (lf 3457327)) (node (node (lf 3422724115) (lf 14966128703) (lf 3422724115) (lf 3422724115)) (node (lf 1564855) (lf 765688905688498188) (lf 1564855) (lf 1564855)) (lf 1135039063399416036) (lf 3228009)) (node (node (lf 121506840682645) (lf 1004417076045676564) (lf 121506840682645) (lf 121506840682645)) (node (lf 1062970472298791052) (lf 765702099828031524) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 8121147507) (lf 1080977171206242382))) (node (node (node (lf 4630683653) (lf 100066027552796) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 936852082962071612) (lf 1433647) (lf 1433647)) (node (lf 53332555816989) (lf 1098987168514752560) (lf 53332555816989) (lf 53332555816989)) (lf 17249050865)) (node (node (lf 9731940491) (lf 16107044960) (lf 9731940491) (lf 9731940491)) (node (lf 991287) (lf 1099000919389798492) (lf 991287) (lf 991287)) (lf 134156258156708) (lf 3227973)) (node (node (lf 1946361877) (lf 1004413776705437704) (lf 1946361877) (lf 1946361877)) (node (lf 178127595151426) (lf 8117504218126684389388) (lf 178127595151426) (lf 178127595151426)) (lf 8855513644349823500462) (lf 3375481)) (node (node (lf 1826977) (lf 90166329376804) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297806) (lf 801730900605157412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389615707) (lf 113259361976336))) (node (node (node (lf 4765048839) (lf 1080949679992864796) (lf 4765048839) (lf 4765048839)) (node (lf 62125695688721) (lf 122610311200836) (lf 62125695688721) (lf 62125695688721)) (node (lf 778327) (lf 1098976173398753330) (lf 778327) (lf 778327)) (lf 3326217)) (node (node (lf 13892722831) (lf 927843785873408058) (lf 13892722831) (lf 13892722831)) (node (lf 103916399583387) (lf 765686710423339016) (lf 103916399583387) (lf 103916399583387)) (lf 1621361844068098150) (lf 3539279)) (node (node (lf 1269787) (lf 1004400582834143244) (lf 1269787) (lf 1269787)) (node (lf 1712327) (lf 6936723450620822208532) (lf 1712327) (lf 1712327)) (lf 111225898279995991730552880) (lf 89619862126608)) (node (node (lf 6510092321) (lf 1098968476817285156) (lf 6510092321) (lf 6510092321)) (node (lf 1974481) (lf 9003001990056021557284) (lf 1974481) (lf 1974481)) (lf 70926889492573) (lf 1080943083460100112))) (node (node (node (lf 9731907719) (lf 105564391538752) (lf 9731907719) (lf 9731907719)) (node (lf 417829) (lf 1062972120894373958) (lf 417829) (lf 417829)) (node (lf 876579) (lf 111057654333508) (lf 876579) (lf 876579)) (lf 3490079)) (node (node (lf 44533509398537) (lf 1080983764853276758) (lf 44533509398537) (lf 44533509398537)) (node (lf 8389107741) (lf 1098953083654569992) (lf 8389107741) (lf 8389107741)) (lf 16040943787) (lf 3178845)) (node (node (lf 51129237069845) (lf 1098955282677751820) (lf 51129237069845) (lf 51129237069845)) (node (lf 14698504331) (lf 7674692292762348781588) (lf 14698504331) (lf 14698504331)) (lf 16443662515) (lf 12483584058)) (node (node (lf 92370051022980) (lf 122606955561002) (lf 92370051022980) (lf 92370051022980)) (node (lf 2007251) (lf 846770192460939306) (lf 2007251) (lf 2007251)) (lf 139104664527069) (lf 12214255640))))) (node (node (node (node (node (lf 155653) (lf 14630469656) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 122606955855914) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 2007261) (lf 9002857878166480322602) (lf 2007261) (lf 2007261)) (lf 9445872513900345131196)) (node (node (lf 11342585993) (lf 105564793733166) (lf 11342585993) (lf 11342585993)) (node (lf 7852236851) (lf 1004418179181199434) (lf 7852236851) (lf 7852236851)) (node (lf 1990885) (lf 1098992666072973380) (lf 1990885) (lf 1990885)) (lf 3309861)) (node (node (lf 114908697059469) (lf 1080983765390327898) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565801365660) (lf 7674512144379207122956) (lf 105565801365660) (lf 105565801365660)) (lf 1941613) (lf 3408225)) (node (node (lf 51129237020685) (lf 1004396185324437524) (lf 51129237020685) (lf 51129237020685)) (node (lf 14027415693) (lf 9002920916466635718676) (lf 14027415693) (lf 14027415693)) (lf 16309182643) (lf 16107462768))) (node (node (node (lf 1335443) (lf 1080983764853276696) (lf 1335443) (lf 1335443)) (node (lf 11342758024) (lf 134148203995184) (lf 11342758024) (lf 11342758024)) (node (lf 67626072694811) (lf 990895278289027120) (lf 67626072694811) (lf 67626072694811)) (lf 2023647)) (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (node (lf 30239992635415) (lf 1099000918584492112) (lf 30239992635415) (lf 30239992635415)) (lf 7047258181) (lf 3244337)) (node (node (lf 10134659219) (lf 738665112055087112) (lf 10134659219) (lf 10134659219)) (node (lf 106115624304800) (lf 1062926485121531916) (lf 106115624304800) (lf 106115624304800)) (lf 7449960527) (lf 3195245)) (node (node (lf 8117288054694580748428) (lf 122605479460884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 61028331806795) (lf 846766893926055972) (lf 61028331806795) (lf 61028331806795)) (lf 7986667575) (lf 819734300642705424))) (node (node (node (lf 10000375941) (lf 10469965852) (lf 10000375941) (lf 10000375941)) (node (lf 91277957943850287122137102) (lf 1099000917242314812) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1567320846287716380) (lf 1098992666072973360) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3187075)) (node (node (lf 702640716170477700) (lf 16912449656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 991257) (lf 1099008066416705644) (lf 991257) (lf 991257)) (lf 7047274535) (lf 3211591)) (node (node (lf 1237015) (lf 122604674154504) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 1098955282677825548) (lf 1630279) (lf 1630279)) (lf 62129856913457) (lf 3375485)) (node (node (lf 1826967) (lf 1004413778584485924) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 9002857874867945439268) (lf 53331750412305) (lf 53331750412305)) (lf 16980599003) (lf 783705506442493968))) (node (node (node (lf 11208351879) (lf 13825802318) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 134148203995204) (lf 1466419) (lf 1466419)) (node (lf 12987084341976450695200) (lf 8117504244514963456060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3375377)) (node (node (lf 13892968591) (lf 1135012667536113728) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 1098953083654111240) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449960523) (lf 3293521)) (node (node (lf 3959644171) (lf 1004411577950584844) (lf 3959644171) (lf 3959644171)) (node (lf 1663051) (lf 81368424251412) (lf 1663051) (lf 1663051)) (lf 140753663541456) (lf 92369916755996)) (node (node (lf 303139) (lf 1004406082137194534) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 936839987327270950) (lf 50033618214931) (lf 50033618214931)) (lf 68726792364093) (lf 981870486713761816)))) (node (node (node (node (lf 155655) (lf 16912449560) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 6375899184) (lf 96218610196615) (lf 96218610196615)) (node (lf 134155184259220) (lf 1062942977796112426) (lf 134155184259220) (lf 134155184259220)) (lf 9445872510601273245884)) (node (node (lf 2885787659) (lf 138550143057966) (lf 2885787659) (lf 2885787659)) (node (lf 499749) (lf 122609103339594) (lf 499749) (lf 499749)) (node (lf 1990887) (lf 9003074068540780544074) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 7674566190327676371080) (lf 122605479125012) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138551351550108) (lf 738667309266403340) (lf 138551351550108) (lf 138551351550108)) (lf 1639371844329750628) (lf 3514795)) (node (node (lf 85837127663781805736280076) (lf 1004406080929234964) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15906611409) (lf 9002947938064399990804) (lf 15906611409) (lf 15906611409)) (lf 8389599349) (lf 1597560))) (node (node (node (lf 1409359877) (lf 8053850136) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 1004411580500721714) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510733439179) (lf 114354578554928) (lf 121510733439179) (lf 121510733439179)) (lf 8658067569)) (node (node (lf 15944059559947) (lf 13825212494) (lf 15944059559947) (lf 15944059559947)) (node (lf 855784546461073558) (lf 1062964968028889170) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315693605) (lf 3506491)) (node (node (lf 12013723795) (lf 122604673695752) (lf 12013723795) (lf 12013723795)) (node (lf 565315) (lf 7674692288364302270476) (lf 565315) (lf 565315)) (lf 16175194319) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 1099000914557960212) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 100949364644900102929465358) (lf 936838887815643172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528440393833) (lf 11275468816))) (node (node (node (lf 1006706695) (lf 7084387479601361141788) (lf 1006706695) (lf 1006706695)) (node (lf 855780147877691534) (lf 122609103093828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103053766813) (lf 7674692309255023198258) (lf 139103053766813) (lf 139103053766813)) (lf 3318163)) (node (node (lf 5301739535) (lf 1080959575597514798) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 666607514862911496) (lf 67623924949035) (lf 67623924949035)) (lf 16040911015) (lf 3195211)) (node (node (lf 3691175943) (lf 1099000913752653832) (lf 3691175943) (lf 3691175943)) (node (lf 12027736550504854511682) (lf 6936714443421567451156) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 70926084186193) (lf 3383707)) (node (node (lf 2214830105) (lf 945846088077295652) (lf 2214830105) (lf 2214830105)) (node (lf 1513262256791076880) (lf 7674737337554715590692) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16846250203) (lf 864770301345923088))) (node (node (node (lf 13356032135) (lf 16107503728) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 936857580520210502) (lf 133603213631667) (lf 133603213631667)) (node (lf 876645) (lf 990895279094595644) (lf 876645) (lf 876645)) (lf 3522833)) (node (node (lf 26939175854093) (lf 8855419053356566134862) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723839311931) (lf 936823494653018120) (lf 68723839311931) (lf 68723839311931)) (lf 7181262891) (lf 3277139)) (node (node (lf 12550643867) (lf 1004418175020449804) (lf 12550643867) (lf 12550643867)) (node (lf 12175328513094792527882) (lf 990873288056373268) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7852679219) (lf 1376419)) (node (node (lf 1351843) (lf 1004417077253636134) (lf 1351843) (lf 1351843)) (node (lf 12470512453668770955282) (lf 6936777503711955402790) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 114852675792886373586534460) (lf 1134992876326060056)))) (node (node (node (node (lf 1106053) (lf 1080963973643681816) (lf 1106053) (lf 1106053)) (node (lf 8486285992611741450374) (lf 111057050353712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12618104422856248573974) (lf 846774590507466800) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2105595)) (node (node (lf 5033385995) (lf 119858981978166) (lf 5033385995) (lf 5033385995)) (node (lf 958501) (lf 1004418179583852624) (lf 958501) (lf 958501)) (node (lf 1925315) (lf 1099008059235991656) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 936836693155217544) (lf 122609103093823) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 516143) (lf 9002749775282748817420) (lf 516143) (lf 516143)) (lf 16175177957) (lf 3342691)) (node (node (lf 121506572230797) (lf 909808494965243924) (lf 121506572230797) (lf 121506572230797)) (node (lf 129757137731786) (lf 747687701318516772) (lf 129757137731786) (lf 129757137731786)) (lf 16980549861) (lf 102262634995770))) (node (node (node (lf 2483134469) (lf 11275567132) (lf 2483134469) (lf 2483134469)) (node (lf 1053944579064422562) (lf 1099000916571226162) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9224371956382669815962) (lf 936857579513495600) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8657969249)) (node (node (lf 1206980094371930122) (lf 14630518874) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 122610311299164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16443613413) (lf 3547567)) (node (node (lf 1220629) (lf 891787499385962504) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1062926485121695756) (lf 1630403) (lf 1630403)) (lf 16040911055) (lf 3506545)) (node (node (lf 1319063) (lf 122606552743972) (lf 1319063) (lf 1319063)) (node (lf 113813078204559) (lf 6936777502612443775012) (lf 113813078204559) (lf 113813078204559)) (lf 13872528070710259515496) (lf 95667175669776))) (node (node (node (lf 2617368583) (lf 9298023790048298139676) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 115455096930372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 9002920932959310135346) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 9731956875) (lf 1080963974181027894) (lf 9731956875) (lf 9731956875)) (node (lf 103916399648939) (lf 738665112659066888) (lf 103916399648939) (lf 103916399648939)) (lf 66528037642343) (lf 3359055)) (node (node (lf 13745439023113) (lf 1004392886252634124) (lf 13745439023113) (lf 13745439023113)) (node (lf 15503843527) (lf 8707601874500905631764) (lf 15503843527) (lf 15503843527)) (lf 62129454063665) (lf 3539327)) (node (node (lf 6509830169) (lf 90166933577764) (lf 6509830169) (lf 6509830169)) (node (lf 16174948559) (lf 8707800041680603316260) (lf 16174948559) (lf 16174948559)) (lf 68727732084829) (lf 1080943082923098128))) (node (node (node (lf 1188963496839159814) (lf 100066833203254) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1089971177395601554) (lf 108858631249990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 843843) (lf 936857579513495620) (lf 843843) (lf 843843)) (lf 3359007)) (node (node (lf 26940249612301) (lf 1080977168320561230) (lf 26940249612301) (lf 26940249612301)) (node (lf 4362575901) (lf 8707800026287440527368) (lf 4362575901) (lf 4362575901)) (lf 15906726091) (lf 3490135)) (node (node (lf 14698111115) (lf 122604942589964) (lf 14698111115) (lf 14698111115)) (node (lf 15772278987) (lf 7674647256766074994708) (lf 15772278987) (lf 15772278987)) (lf 16577896691) (lf 11275624568)) (node (node (lf 1351717) (lf 1062972118746890278) (lf 1351717) (lf 1351717)) (node (lf 16309182611) (lf 91266444984358) (lf 16309182611) (lf 16309182611)) (lf 141304224719085) (lf 119858042454040)))) (node (node (node (node (lf 1138823) (lf 105559559241752) (lf 1138823) (lf 1138823)) (node (lf 92919873962120) (lf 122610311200816) (lf 92919873962120) (lf 92919873962120)) (node (lf 51133398278171) (lf 103358656905264) (lf 51133398278171) (lf 51133398278171)) (lf 2056439)) (node (node (lf 11476770955) (lf 105565599039546) (lf 11476770955) (lf 11476770955)) (node (lf 7852236821) (lf 122609505992784) (lf 7852236821) (lf 7852236821)) (lf 8929278100447367282850) (lf 3506479)) (node (node (lf 5570207763) (lf 129757338239039) (lf 5570207763) (lf 5570207763)) (node (lf 1564847) (lf 846753699786522636) (lf 1564847) (lf 1564847)) (lf 1957999) (lf 3309929)) (node (node (lf 103914654638221) (lf 1004418175557320724) (lf 103914654638221) (lf 103914654638221)) (node (lf 129757137682572) (lf 6936741473815424745508) (lf 129757137682572) (lf 129757137682572)) (lf 8121147479) (lf 10939531350))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 26941189349415) (lf 1004423675799896124) (lf 26941189349415) (lf 26941189349415)) (node (lf 68725718605853) (lf 1098989367538040880) (lf 68725718605853) (lf 68725718605853)) (lf 17249050817)) (node (node (lf 10537246859) (lf 983136) (lf 10537246859) (lf 10537246859)) (node (lf 4362526745) (lf 129749620686943) (lf 4362526745) (lf 4362526745)) (lf 1892455) (lf 3260741)) (node (node (lf 10182728842672787832836) (lf 936823495659749384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 178125514752004) (lf 936825695286984716) (lf 178125514752004) (lf 178125514752004)) (lf 1974385) (lf 3424633)) (node (node (lf 1269911) (lf 122606552907812) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125265038) (lf 9002812838871671652388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389615675) (lf 9664462864))) (node (node (node (lf 9597689991) (lf 1080949680529866780) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446929) (lf 6980100164) (lf 62126769446929) (lf 62126769446929)) (node (lf 778319) (lf 9003074055346641010738) (lf 778319) (lf 778319)) (lf 3178765)) (node (node (lf 11745222795) (lf 981886981401952314) (lf 11745222795) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 8707628889501600137224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1621361844068098148) (lf 3178833)) (node (node (lf 1946378259) (lf 1004406080392364044) (lf 1946378259) (lf 1946378259)) (node (lf 14027382921) (lf 9002758786880050085908) (lf 14027382921) (lf 14027382921)) (lf 1153054011731837136) (lf 1080953530431176720)) (node (node (lf 10805813393) (lf 1099000915631702052) (lf 10805813393) (lf 10805813393)) (node (lf 1712273) (lf 1062939679261524004) (lf 1712273) (lf 1712273)) (lf 70926889492541) (lf 9298239956233342550032))) (node (node (node (lf 11342520455) (lf 113260972736590) (lf 11342520455) (lf 11342520455)) (node (lf 417813) (lf 1098987168514957382) (lf 417813) (lf 417813)) (node (lf 942115) (lf 1062960569982206020) (lf 942115) (lf 942115)) (lf 3522847)) (node (node (lf 82209907356971112272592904) (lf 131948912312406) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 106115557187741) (lf 9003074032256896827400) (lf 106115557187741) (lf 106115557187741)) (lf 16846250187) (lf 3244381)) (node (node (lf 51129237069837) (lf 1099000914021089292) (lf 51129237069837) (lf 51129237069837)) (node (lf 129207314800843) (lf 9002857866071852417044) (lf 129207314800843) (lf 129207314800843)) (lf 16577880275) (lf 12886237248)) (node (node (lf 125355601207458) (lf 1004411579963850794) (lf 125355601207458) (lf 125355601207458)) (node (lf 1728661) (lf 1062942977795948586) (lf 1728661) (lf 1728661)) (lf 139104664527037) (lf 12482723864))))) (node (node (node (node (node (lf 286725) (lf 786456) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 1062972119015325738) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1810581) (lf 909820588183814186) (lf 1810581) (lf 1810581)) (lf 9445872513900345000124)) (node (node (lf 756683911430455428) (lf 11677728814) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3422855189) (lf 990902975072010314) (lf 3422855189) (lf 3422855189)) (node (lf 1876163) (lf 129749620686916) (lf 1876163) (lf 1876163)) (lf 3326245)) (node (node (lf 88520417976457) (lf 131949449314400) (lf 88520417976457) (lf 88520417976457)) (node (lf 138551351550138) (lf 666609717644263436) (lf 138551351550138) (lf 138551351550138)) (lf 68727060930667) (lf 3440993)) (node (node (lf 51131384569877) (lf 81368088707092) (lf 51131384569877) (lf 51131384569877)) (node (lf 15906611403) (lf 8117504222524730900500) (lf 15906611403) (lf 15906611403)) (lf 2007157) (lf 983075))) (node (node (node (lf 7158066364012550996100) (lf 119854821228568) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342741640) (lf 134155384815664) (lf 11342741640) (lf 11342741640)) (node (lf 67626072629275) (lf 103361072824368) (lf 67626072629275) (lf 67626072629275)) (lf 1958111)) (node (node (lf 13624500363) (lf 12885884992) (lf 13624500363) (lf 13624500363)) (node (lf 65424633258023) (lf 1004423677276291154) (lf 65424633258023) (lf 65424633258023)) (lf 7047258149) (lf 3326257)) (node (node (lf 10403094675) (lf 1004392885984198664) (lf 10403094675) (lf 10403094675)) (node (lf 140750441922748) (lf 1098955282677366796) (lf 140750441922748) (lf 140750441922748)) (lf 7449731119) (lf 3244397)) (node (node (lf 8117414157133615939732) (lf 1062930883168428052) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 61028331806791) (lf 90164517273636) (lf 61028331806791) (lf 61028331806791)) (lf 16577880247) (lf 864770297587499024))) (node (node (node (lf 11074117765) (lf 138548935098396) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 108858027065412) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810651) (lf 129749620686896) (lf 1810651) (lf 1810651)) (lf 3219847)) (node (node (lf 1171471) (lf 819750797746552878) (lf 1171471) (lf 1171471)) (node (lf 8120705049) (lf 6936606350433440595976) (lf 8120705049) (lf 8120705049)) (lf 7449927751) (lf 3227975)) (node (node (lf 3691192343) (lf 1062924286098661384) (lf 3691192343) (lf 3691192343)) (node (lf 56630687948871) (lf 9003074034455920082956) (lf 56630687948871) (lf 56630687948871)) (lf 70926084186217) (lf 3391869)) (node (node (lf 1826959) (lf 936838887815766052) (lf 1826959) (lf 1826959)) (node (lf 62127843434513) (lf 936838887815807012) (lf 62127843434513) (lf 62127843434513)) (lf 16980598971) (lf 819734305072136208))) (node (node (node (lf 13355835527) (lf 1376342) (lf 13355835527) (lf 13355835527)) (node (lf 3959873587) (lf 134155384815684) (lf 3959873587) (lf 3959873587)) (node (lf 106390194929471084095471648) (lf 936852083566051388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408145)) (node (node (lf 7600842263877932630150) (lf 981897974504931406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 801715507442368520) (lf 1548349) (lf 1548349)) (lf 7449960491) (lf 3162451)) (node (node (lf 6107389979) (lf 909804096918732812) (lf 6107389979) (lf 6107389979)) (node (lf 58829979639883) (lf 891794094777827348) (lf 58829979639883) (lf 58829979639883)) (lf 140753663525072) (lf 10940022812)) (node (node (lf 319523) (lf 122606687125542) (lf 319523) (lf 319523)) (node (lf 12470512453668972421186) (lf 91266444820518) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 114852675792889672658419772) (lf 85768349646872)))) (node (node (node (node (lf 155659) (lf 819750793317302296) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 14965833776) (lf 127005338443943) (lf 127005338443943)) (node (lf 65426781003847) (lf 9002920928561263624234) (lf 65426781003847) (lf 65426781003847)) (lf 1056891)) (node (node (lf 5033271307) (lf 105565330604086) (lf 5033271307) (lf 5033271307)) (node (lf 499733) (lf 1098989367538212938) (lf 499733) (lf 499733)) (node (lf 1892547) (lf 1062963868517335120) (lf 1892547) (lf 1892547)) (lf 3326247)) (node (node (lf 936828446616682632) (lf 122606687084582) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 532543) (lf 7674584201973245181964) (lf 532543) (lf 532543)) (lf 1639378441399517284) (lf 3162467)) (node (node (lf 85837127663781805736230924) (lf 81370236354580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14832771213) (lf 1062930883168501780) (lf 14832771213) (lf 14832771213)) (lf 8389566565) (lf 16912769148))) (node (node (node (lf 2483101701) (lf 138546787385368) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 1004423675128807474) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 9224371956933029675210) (lf 6979878960) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067553)) (node (node (lf 15944059559941) (lf 131955220676686) (lf 15944059559941) (lf 15944059559941)) (node (lf 1107989974220161190) (lf 1062972121699680338) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7852564549) (lf 3350935)) (node (node (lf 12013756563) (lf 1004400582565707784) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 846753702739410956) (lf 581699) (lf 581699)) (lf 16175194287) (lf 3375473)) (node (node (lf 221199) (lf 1004393987374891044) (lf 221199) (lf 221199)) (node (lf 100949364644900102929432590) (lf 90166933192740) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147497) (lf 927833891879370768))) (node (node (node (lf 1543577607) (lf 837755300651417628) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260774) (lf 114354578554943) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 2072797) (lf 9002857882564526833714) (lf 2072797) (lf 2072797)) (lf 3326211)) (node (node (lf 5301723147) (lf 1080959576134516782) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550665770) (lf 666607518621007880) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16577781959) (lf 3244363)) (node (node (lf 5838921751) (lf 666609717040283660) (lf 5838921751) (lf 5838921751)) (node (lf 12027664488512300269574) (lf 738671707312914452) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129722499121) (lf 3441023)) (node (node (lf 2214830097) (lf 1004418176631062564) (lf 2214830097) (lf 2214830097)) (node (lf 1513271052884099088) (lf 7748569349845961801764) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 16846250171) (lf 8855364976076177129488))) (node (node (node (lf 1122313) (lf 1376376) (lf 1122313) (lf 1122313)) (node (lf 133602945163411) (lf 1004418178912763974) (lf 133602945163411) (lf 133602945163411)) (node (lf 942181) (lf 1062952873401057340) (lf 942181) (lf 942181)) (lf 3277077)) (node (node (lf 18143082815497) (lf 981897976518230094) (lf 18143082815497) (lf 18143082815497)) (node (lf 4094124061) (lf 74773770567688) (lf 4094124061) (lf 4094124061)) (lf 109412288176133265261412394) (lf 3342675)) (node (node (lf 14698127515) (lf 990868890211549196) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519691862294538) (lf 81370840170516) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986896979) (lf 100066833752118)) (node (node (lf 1368227) (lf 1004418176765280294) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 9002812839971183280166) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 139105067245805) (lf 1376280)))) (node (node (node (node (lf 1138821) (lf 100063611633688) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 122609505796144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1794139) (lf 936846584397054000) (lf 1794139) (lf 1794139)) (lf 2105591)) (node (node (lf 5033517067) (lf 12214599734) (lf 5033517067) (lf 5033517067)) (node (lf 958485) (lf 990906273606893648) (lf 958485) (lf 958485)) (lf 1925283) (lf 3359023)) (node (node (lf 1204243) (lf 122609640030271) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 7674593209172499939340) (lf 1581247) (lf 1581247)) (lf 16980517101) (lf 3178857)) (node (node (lf 88521223348365) (lf 1004413777510744084) (lf 88521223348365) (lf 88521223348365)) (node (lf 120960239353996) (lf 6936723459416915230756) (lf 120960239353996) (lf 120960239353996)) (lf 138554908754148) (lf 113260637192270))) (node (node (node (lf 4630618117) (lf 819747501627588636) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 122608163520572) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810525) (lf 108858631045168) (lf 1810525) (lf 1810525)) (lf 8657969217)) (node (node (lf 1206980094170578948) (lf 14630715482) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 532535) (lf 1062970465587028060) (lf 532535) (lf 532535)) (lf 15906676901) (lf 3178821)) (node (node (lf 1677893651) (lf 1004411577682149384) (lf 1677893651) (lf 1677893651)) (node (lf 1663171) (lf 7674737324360576057356) (lf 1663171) (lf 1663171)) (lf 16040911023) (lf 3277173)) (node (node (lf 1319055) (lf 1004400584444756004) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 7674647265562168016932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389615731) (lf 100065222246416))) (node (node (node (lf 4764852231) (lf 927827293198991388) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622097) (lf 122609640030276) (lf 35737416622097) (lf 35737416622097)) (node (lf 794719) (lf 9002947954557074407474) (lf 794719) (lf 794719)) (lf 3260681)) (node (node (lf 9731956871) (lf 864793391090106426) (lf 9731956871) (lf 9731956871)) (node (lf 103916399648923) (lf 8707601867903835865096) (lf 103916399648923) (lf 103916399648923)) (lf 1621357445551800420) (lf 3457359)) (node (node (lf 18143619751945) (lf 1004393985764278284) (lf 18143619751945) (lf 18143619751945)) (node (lf 13893165191) (lf 9002749779680795328532) (lf 13893165191) (lf 13893165191)) (lf 111225898279995991999184976) (lf 10939924496)) (node (node (lf 4362346513) (lf 122606553202724) (lf 4362346513) (lf 4362346513)) (node (lf 14027448465) (lf 9002947946860493013028) (lf 14027448465) (lf 14027448465)) (lf 68727732019293) (lf 79172891050000))) (node (node (node (lf 1188963496839159812) (lf 100066833399862) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1089973376418857106) (lf 122608834904134) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 843811) (lf 108858631045188) (lf 843811) (lf 843811)) (lf 3440927)) (node (node (lf 44533509398541) (lf 9298239990318203011150) (lf 44533509398541) (lf 44533509398541)) (node (lf 8389140541) (lf 9002947931467330224136) (lf 8389140541) (lf 8389140541)) (lf 15906726059) (lf 3539287)) (node (node (lf 14698373275) (lf 1062926485121916940) (lf 14698373275) (lf 14698373275)) (node (lf 13893197963) (lf 801722104512135188) (lf 13893197963) (lf 13893197963)) (lf 16846332147) (lf 11678277678)) (node (node (lf 1315106069256880132) (lf 1099000915765919782) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1089990970752647314) (lf 1062940778772856870) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 141304224719037) (lf 11275075608)))) (node (node (node (node (lf 1204359) (lf 105561169854488) (lf 1204359) (lf 1204359)) (node (lf 11342758052) (lf 6980100144) (lf 11342758052) (lf 11342758052)) (node (lf 67626206978123) (lf 891816085010481200) (lf 67626206978123) (lf 67626206978123)) (lf 2056431)) (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (node (lf 7852040213) (lf 1062963868517138495) (lf 7852040213) (lf 7852040213)) (lf 1876069) (lf 3522863)) (node (node (lf 5570224147) (lf 1004379691844468744) (lf 5570224147) (lf 5570224147)) (node (lf 1581121) (lf 76970377740300) (lf 1581121) (lf 1581121)) (lf 7584211047) (lf 3342697)) (node (node (lf 121506840682637) (lf 990873288258060308) (lf 121506840682637) (lf 121506840682637)) (node (lf 129757137731724) (lf 7674611236765148987428) (lf 129757137731724) (lf 129757137731724)) (lf 8121147447) (lf 13087014998))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 122608163815484) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725987057693) (lf 990906273405468720) (lf 68725987057693) (lf 68725987057693)) (lf 17248952513)) (node (node (lf 9731940485) (lf 16912449632) (lf 9731940485) (lf 9731940485)) (node (lf 8120623129) (lf 129757338239080) (lf 8120623129) (lf 8120623129)) (lf 7449944167) (lf 3293509)) (node (node (lf 10537312403) (lf 1004418174752014344) (lf 10537312403) (lf 10537312403)) (node (lf 1459221259480481796) (lf 8707800028486463782924) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 62129856946281) (lf 3449251)) (node (node (lf 1269903) (lf 891802892548751396) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 7674692301558441803812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8255332443) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 11678318638) (lf 10134560903) (lf 10134560903)) (node (lf 1369129474381430800) (lf 14966128708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1827035) (lf 103361072889916) (lf 1827035) (lf 1827035)) (lf 3195149)) (node (node (lf 13892706443) (lf 1080966173204283450) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029098) (lf 846751500763267080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1925227) (lf 3211601)) (node (node (lf 3959660571) (lf 76972189843468) (lf 3959660571) (lf 3959660571)) (node (lf 1630345) (lf 6936741465019331723284) (lf 1630345) (lf 1630345)) (lf 140753663541484) (lf 11275624472)) (node (node (lf 12953329821) (lf 1004396186532397094) (lf 12953329821) (lf 12953329821)) (node (lf 16174948497) (lf 1098968476817358884) (lf 16174948497) (lf 16174948497)) (lf 68727329366109) (lf 92369445945368))) (node (node (node (lf 92918464454789) (lf 1080977171541786702) (lf 92918464454789) (lf 92918464454789)) (node (lf 958515) (lf 1099000917913403462) (lf 958515) (lf 958515)) (node (lf 106994141370981130044981282) (lf 990906273405468740) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178789)) (node (node (lf 82209907429036952849072140) (lf 8053850198) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 139101174472891) (lf 6051198665889813790732) (lf 139101174472891) (lf 139101174472891)) (lf 16846250155) (lf 3277149)) (node (node (lf 51129505521685) (lf 1004392886789505044) (lf 51129505521685) (lf 51129505521685)) (node (lf 8634058124478159274122) (lf 936830091722784788) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 13825761358)) (node (node (lf 1026913085091496068) (lf 936842187357421610) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 16443482323) (lf 1098971775351783466) (lf 16443482323) (lf 16443482323)) (lf 139104664395965) (lf 12885426200))))))
set_option maxRecDepth 524288 in
private def p19356 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ad433b469f8d6a1a7a336c6b50cd906c638681b08db31c3436c46af8e1a1be2335c70d0cd5004e35780128d4f1abc35346878d5e1a1a331c6af0cc5196e357865a8c971c0432546e58e021b92330c7010cc11cc639987308daf1ccc36b469b8e661a6a379c73f0de51cde3a487468d571d2435547118e9a1c42327c74d0c9d1bc63a686f08dab1d3436a46a98e9a1aa2396c72d0e6d1bfe39686fe8dfb1ce437e46e18e721b82367c7390d9d1a9639c86a48dbf1d0c36f46a38e861a8a387c7410e1d190e3a086428dcf1d0437346138ea2184a390c7550c251c563a986128e271d3c30947118e96184a277c72109dd11fe388847e8e1f1c3c23f467d8e2a11fa33dc71308fd06c633d81b08cf319e40d846778cfa06c233ac6770361193e33a81b08027193c009464b8c96004a321c643002519ce0e8845708ce1c143a4867302be062c3a385bd0bd21c0c3a686a905160b4618882d085a70c44169442988b210a2209c45b0825105622d8414875f11741d7436b86620daa1b7c33106dd0da6198836887db0ccc1f6446588ae119210bc21b042d0b7e18c82de9a43086c6904cb3863232ca685c1ed1a1533f60ec8cfc9a0707846814cf78b0a33da660c32d198132fe0f98cbe8b870c442e14cdd88be337265cc31d1971093e18e824e84ab0c7412a41fb83da07ea0fec1ed03f90efe23083be846f07c411b423583e208d2217c45f085d0dfe19b837e903f07cc40f43b988c20ee21dbc461076d0ef623083bc855f0c6c15742b386360aca15ac31b05690b9618c82e485bb0c6416e421983de086211cc1f1047109c60f9827084eb07cc13a43f786720fda156c31b05590ac618d82b086470c64191427383e609ca13bc1f304ed0d6619a8358864f0c5c1934325862e0c9221ac45f086910c622f84308867117c2194b6d866a2db268cc1f11a3134060ef8d00835b07cc0d64d2b8a5e1592694c3dd021d349e01d83428deb1c3437a4c2583be0ca2125c62b049607225b6c06d09a60d62070c0e101ba009a591cb6d184a060c591421783da010c10b848103fd0b7e2e382de88d3115c2344d258a5614a424e473d8e7e1cf2691c6170c3a180a170c31905c134860218061010d347e00f8086842f018410b44d189a213343154cb38b8e0b8232cc71d0e02196261dcc3b187a0e8c622469799661a5a68ec0cb04890b8e18c82e29a3705b40d44d198a02029c11c4253863a094a68bc31703be0c92100c1ed0972080229bc4a509b114ce29b8533093908be0f4808d045d0d0625283409a2b07b415882189a270dfc1d8839e9a2301240a14d0f8c5a17a219fc037067d34260f68d088c8b12ac271832d03d2023401b86448d7f1c0435f4d0d8972165a685c04703f5342602382009a0f12d42fe85969a0b1b04338c6af0ce121ce26988728487148c18a825b0196090a681c0d9022134061818cff8c7a0ca267ec4570c6a0f242334cfb865a0cfe255833e99af023466b4cf9866a11841ac4115812e08b2087c115036e043a67bc13107ed33d632a86b899e700c419f4cf1866a019c072835884df009c43b826f056133be02381fe99db1d3434b4ceb8e9219ca674c1e119cf03640894ce589f214ea0ffc1ed03fd08560f7821490e707bc439432b862e0caa671c1af01fd33862e2844d0c11337e19a81e10226019c06d83588857058421543bb88c203941dd4cdd8b920fc4218470b8e1a1c2a66dc1e10225170e2e1816705a1334618c85cf0a5218aa0d6c585026209d20d5c1ab036606b2287c47f19a2143a32ac7430ca933662ef850e99af00ac07980b299ab1b0c35b464d86761afc3268cd38d0a313a19dc32d0675334639187410e1d333e2a5850c999b13842864343865a0d0a665c4e30a1933262a584d6998f03140c881970391331619f850f0e4f1aec348c7390e4d041e0ce81070189191611786910c8a1adc1a14cc38912121416a82768d971b2c3a086b683ef00dc0f484b303ed3306257803b068532fe2c185d104ed32f60e881b108ca19d43a687028cdf1cb4337456387aa14b42b14cbb836e06d41298623056532e62978252996f027406245678c1a050a2b0c5610c32159a65ac4e10a1d1836093812503910eee29c83ba84a30c74128460b8c161854306468f88c20eea328c6510d1d1b2634687010d9132ce3a6872e99631d0436546c38c8a1b0a003c007000213141034caf8d861d0438b4cad8e821a42655c6c50d99301e003800309c608b2376c4e309c2301a324c6490dd9002600480010e33130c1a846478c8e1c62654c4d908e61642362c6470d89329e287850d0c5a156a345c7430d15093618e824c8da7193436946898e821a22349c7390d2532960f68200994718bc31a850a91a7131426c487b8e1219a6399866890ef054c0a8802686530c5c194487380da085a191c2fd03be0ca2187c30f0645207e094827480ff01e403f8026856f207c16182b710ed207e43d82bb10e5204e651881f058a0aec409481f9946234c15c881e99470b0c40bc2b70582205a650c3d306b1327e0da81bd0351313e0f281f6976b07bc246826d043109e613c8bb5178a09ec6274279852209e41468bbc993b0a441468bb2976b09fc14a8bb499372e941448c14993304a4013849904ed309e64c854f0a92309a64ccc290aaa31ba64bc06500d2072219ec32d0679) (ReplayFast.packedGroup 6 0x238c46b8853079210fc33940c78c5e08a442e87ab109e16f40638437087221640b288490a46096c065884f018e10e442c84370b7a0c440ec862f08ae0cac30b861502c633b43888719040606bc151884a835f0b3c0ad8cdd08621d44157416384b60f243b587690cca058c41c41659a82215c29080cd109e07641e4832b0c2a05944258267035e35e20b2c32b0c32185c33e8838818f16f418881d907921dac3b4862f08ae33f40b28cd90e061c1438485090a0e1cdc3988589018e147c42480cb1b1d08a6317843f04521f240af81d10f5204ec0c5822b99d61c142324229887e18bc11588df0b7a19cc1e288f50452233c06588df0b7a057c21f81d10c5e115c195861705a61c0c23242d38d520b3c168826711a90b3e18886a90c9e0b440a28265056108a60af83bb1a260d941b98229120a0b4c21586af0d5908ae21f862f079219cc450414d829a2112106c1bf086506be35486d505a20eb40ad8365086505962de83111072076412d862f08ae119c1068cd90e061c1438885090a0e1aa439b85890b3221243b58769065608ac30c82d1059e19f40b2822d10961a4c2d1847e829b1f0446085b7029a229a0c6c20b049e0934311865c829b10fc106825b03a20f046ad870519d606340a6886f11160cac30b86190cfa226c30a83c103a2356c38186d5035e0c4c0e88d5b0e0618bc22b87110b4a22ca106c6110a8633620d7c5bb116e05dc223820d08663544458414d878218bc21f867310f207446ad870519d606340a6832a831b06bc076818c829b0f04317843f0ce6096c46486170c3219f446887930f2a07446ad87050e6e162438487310cd233ac38186d5029a18442dc85bb11ba0c742f685570b1e083446d83ad0d320254056818c841b1864072837304a60efc107820d0d691a661d783ad0986357c1b7431d8b7623743088505063a03c40c7813b10310c7622383c101fa02ac1e983c11a6a236a0a6c43f078207446ad87050e6e1624384866919d61c0c317867319b2343c18e85430a0e053233ec20b04a619760e182b2829b1e4c3ca81d102721b5422b83130e22168c23f867d0d9e05340788297031d053618987930f2a07441e080fd015a02bc009814d0e860f4c0b088db06de0eb22dbc5b7108909a61398271025e3372115c26504ce212c10582ae82c7148c06585bd03b2040407f802b0d321cbc67686a904860914653822b00a21974321826902c60b4234cc1d9019603fc080802b0a4616f4188862f08ae35dc2ac855b0d321a6c28486ab0c26329c2608d3c818f076431784670e121cc438287370e061aa43b5876908ae0c442de8cd9063a141c28f8d8f019a031c29c88569b1f1c2433487030d52040407f802b194f02dc0b2808d05a5147e32e86610e1e1ca428f8ca709821c422dbc3c10c5e074421f8d5b0e061c1438486d519d61cdc334873102721e1c3e0878b1182338c05680af0b1216dc6c74d1381ca344a2dbc0cd0a420eb41d781010ab2156c27084c300a6142432545898b1216dc6874d958686364e0598d918cc61b020aec6c1068504e609c815c9b1f0f4c4584d8d89b2362e32386b89aef032c29181010e3201bc6bb4d89808232840134d879942021a6c2c1bf0225350e2e28d429b070d5c1dc41fd897207f26c0c0431aff12dc6524d7d8de61c1a6bdc0cd01fd1bc63788d798e0611a20b5c16902d6009a6bbc203044935d60b881c899ff078467f4d7382de06a26b8c2a904e919e633486789adf1cbc2ac41a782d204fc0d3466b8cd610ca6b6c6170c3a18226b5c527075915fe2bf862a9ad318fc1944d1b83be346a6b3c049040135960248ca49ac7191c3404d618c32094a6afc6d30cf535762e782e29ab710fc31784669ab318fc2b245638c76158a6abc6d90e29355638986f3082934f626c86470cbd031e06381af1a79354e0b78d4287e7185430c8433086234641f980e104a1030e06181410349336631a8cd919f935461b283ac9a9f21dc1594d4d810a33a20aec15d031534be2d2814f082919ae1b285211a5d0c3e187866b01fd352e1aa849c99c7338c0c64d49896e07f26a3c505073d35161e983949a870dcc2194d359a6a0eb26a0c373077534fe0bb85d1086534f6169822904a134ee31b830e8cd719ac3594d398c720c3a69bc04303fd34d61b2839c9a671464698c5950c05158e28b85629a5f03341d64d2d8b8a10ca39ac70b0e69347629782509a2714e41284cf38c921af266cc5eb198f1cdc3824cc587b6158265ec6bf0cf532ee32787029953077c1954ca180ba017c0e4464b8c9619ea64cc1b10e291d5600e80868ea7010c0fd4751826209da3a7cba7095e2eca06eccb7018a0374126474d8a5e093a3a5c1310b0a09da18ec5e9095217aa125c31d04951d260228cc68e8f0cdc689426f863609ba3a1c45719791d061968cc48e7f128c654473989523362399c1f319310d0601883408e330c5468e470d865a33ca08ac4ed022910ae22c842a837306e465d4701865e1c62083c03f020d1be62538c4e846307a4118422d83d208b21b8c33106e1119e22b8466869b0cbc1a64353865e0d4a104c1e7041108160f38204840f079c1034245862a09121b6c33106d90b3e18882ce8d6b0cd465043eb86660faa1a7c32f069d0d46197835087cf0ccc1f343ef86660fba1f4c33307d10eb622e83ac8cef)) (q (ReplayFast.packedGroup 6 0x34161d384630e410d4602d84c906a12b0e52f8ac31a0a00ec4d283fd155615ac01b8975000a12bc0d48407156a0cec35b86bd0dce1cb41f68419151a0e2c6a88abe9a0b2b0c14b8d05058a06a2682c9a51586357c2b58d05095e0d0c35e872d0d82198c2c88d5308be118420c843d0bbe2a3455f838b09ea0dfc4ba8089016d357e561845f1abd3416561845f1a0a357e555833919ee28c41fe828b134919d637986749a0b2b0c25783430d6e1b9c2b583ed023a26946828d53880e2ad2682c1a9158612bc1a186bd0e5a15ac6a98abf095e0d0c35b86e70ad60fb408e8d051349354e2578d518bbe0b142c84d4b8d9633ea6a1c06319f1350608e813c8e531ca435f833e99a719846694d3d88be118451fc0a70a020dfa417c129105b15ec13b44118d7a0cf21d5c411081e0eac1d48c989053007406241a98352101441440cf819e034432148299052269414b8ac29053101c0d4482399c61b5c0d24821897234223f5c2d5060d1f8e2db840c8bd30d6c53b45b788be343a181cd670c0506a60d4830315860a5c69e89a4860706a45618ab508be0c0c2db858d0c3606ec161832b10410c0e417858d10590c062f48301104610fc4144301887610f441741a9956a117c0d48807100a10e440641a9956a06a418089d7052610244d243018c3606ec25c8d0912ea359c4d281850fd60b0c19587e28353188430d81bb03820c0451f81a90c120a3436b89d686030c0c18081c50c4a16542c988131a820ac409f82769a8306ec0e089a5034a342414989d69a7b188430d85870c06341614a8ce313ad1aae01b86aa8e6b341409e455b8e6a156a47accfb1b2223d247dc45f08c223e447d83c311cd34e61c88abe9a6714f428d495b92ea256c4ae8d33051e2542699cd3312e934d60948d109a1f0ce467b4cd9896e34da4adcd0f094a0d0c35c864719b234cc4a885b312fa341c2bd827d12b534ce68784a506861b043438ce3189e25524b2c96516da255a687c03d007625544a88ce3896e359266cc4a508c21a6c4b28b6d11a6255a663c4a50cf11f9e27084ab0e4d1f960f781ed043d17a63f285e90fcd32ee6c584d6996b016c10340b381ee02ca655c47907d9329e1f5800d06a52b2625088571ac6313a47ac08f016523c62628051040d237e04788de91c7130c029835091bf13841b648dd898a0c7246dc4c309b1234601a802f15911a2e34586808247048c46848d7896619e2468c57307d9233e259803d068501560f3809100aa004a464c34319ea01ca328c6510d811c9e1a187270a1922e6360887b8d0e1be2376c6ed0a1921e6271873890bb023c20c836e90b3130c02984d700e20f1c1a848578986152426b4853816e10f465a484f8aaa135a425c4d70e3a197e35f833a8cab197c32a80709093130c26b47cf8aca04442aa80f70f9d20fe655836c904f06840b1481980620d0c67a80708fdb00c436086b90cb6191c03982bf0a6d1a5e2d9869a848b096c12286970e311f5e02980728fa3124c2cb47c980a6056403947ab811a02ca3cac687189d1e4e37a87148f17138c387478789da0db23b5c45d01a606c23b4c4d300da08623a8c4c306991cde2a4850c8e5f128466746db8af609ca36bc4b71a111ad604680b6845f138c11746ab8d7e0d0a34fc4c300a60d4a34dc4c30a6d1a6618d831710251a4e02184b903fd091629182448cfb0c442de8710861f18dc0eb825d061d19e601e864c8ce707c40f7824e8aff160c2bf466d8b26165429942cf83b2033416784688cd70144018807319ea0cf206bc1770ba210c206ac0d501ae009a32ec1d9078a35ea179c2f3113d192e0a4859d082517b666385ec8c23184445c843b108d184621c843f107d17a621c87ec8b730c640b681c885c705b417145b7906610e441345a3976a35c20b4c451018605a4013458f8b1e241c3ed83c511e9163e2c783c9078e23c22c7c7d707861f422c4c53901ca0ef228fc51f1181155e05e8377072d150e13882788a43027423f451f917a0f243e045099b1a0d0a283c085022511fe27b823683b7076c69c4467889e17141b98d431a6610bc1ca81bf07e2144c6a583b888571c446b740ff90f603fa1f9c67901fd0efe01f80c486f7115c0a48cbb08d10c76028820885a709340e182b4848b096c2ac40ad815a0914453415182a20ab2167c3ad0dae1c220b4c169027e0692138c12904e109163e0824511810a8e0708252848b0a8c45e832b064a0bf40ec83c9087211443c68789116e05bc12280c307e61b6c445866d0d3e096c6bb886e854722f467e87050e6e1c0c36a86a9079218b4192832b05fa22842de85e9048a22dc13f85c2848b1e243c6861508a205bc6a9843301860fcc4588365111603346b542438776346468940ad815a22f20bac37b02ea10ca00fc01f028506be1b98138829b19dc36d41398c2a18642198101837e1a3a063c32b0c2e186433e40ad908a02b43e040af894a0d0a056c0c7029a230421f8cfd0e0a1cdc2c481d119d604e438487310cd21c0c67683c90c5e06bc1148ce3015a02bc3c3878b1116032c2918243020209142ad80510ab2138c25084c50c9508a612d888a835f10fc67e87030daa0f2411488b70ba206ba114c43f19fa1c140e88ceb02c2062c09d880a835f05dc6a084470cd622c20b2c045196d058e02280c4818f053431780c70f9a) (ReplayFast.packedGroup 6 0x3c006811f0242033c29281a901de0534075c0eb103105360a683ac81df00dc0c080ef016106a605583c1072d033e47183488027245401b84a506861ae432386b70d121b0c238845508c2170420e801311c629ac5b689eb00a22374103866b09b2206426b859f0a46051c2d880eb01de3262009c5c1006e12941a186b70dce1b0c360847b065a02ac26383e50026033c04681a8898f16841a4c4c714d5004e23083e50692004c535805116da27aa0d4c0ab0a4a0e741cb8505078206a22d0c47908e2329a1a4c3e50692190a2c3c41b00b2004401b8055094a0d0c35b86e7196211e4238808f08320dac1f6800d0b0e16844a6835f06c229fc1d18aa48b431ae432386c10cb600dc29b82c500e5161e02c841b002200dc02a84a506861ae432384710a9b16cc29b45418156118a0a5cce3073900461fe80ab00aa29345338a57094615ac2a684630af20044270814b0a81004620c833110ba1b4436986490cf600441f6457988c21314261856f93ce2db4524414b922201542d685b1006a15ac251893302961e54377414b89ca115427487150dea1c2c20c808f08be11841f383ed001a052c0908415068a0d8c1e0856f08d20eac475456f830203bc32a80b08a9b299c1fe8a5700aa153414a89bc8a9b023c25184190ad60cc448884550ade0f9c1f680110296153442e86d10da61cb433d8591097e130426185d50bb235522b7c6eb0d9e0dbc2a6c4e119c6298a2a0ca6309df338c4de44218842107c64c447d88c227dc5b68a7e8837016402a8abb0836296c25183430d72191c2d9847c898f0d6c1cb447d80aa103c25184d888c70d841cb441b806e296a207c461098a130c1d3c9f116da29ca1a5c46116da27c41ae80511281057601b80b70cc605720e0c4f70a3506a61d686d909dd016605580550376070420489a1132e0694047805913522644252803706861adc3608663016e06240d4898c868f106409141a98bfa1b9c658830b0352267420c885d024613b44c582d5130906a62bc8d0680b3023c02a84a109c2264401b83430d6e1b0435d8cb10cc61a4402c417b825209da02cc36f011e214a02aca5f00aa235c4eb4055958610140bd8a5f00aa25d401b833d00aa06a455a89a514be25d401b86c10cc6016405b8a05011e35420d4c409158505ee0bd8a5f00aa25d401b8ac302f206a44d284031a222aac0948a31067a33cc09141a980aa25d45618185035105ee561817b0351073625c805682f705ec561845f08322aac19c8cf7080615e451889a507ee00646a9417b951a2b0c0bd81a9880a2ad20bdc05512ea34f4502808d14be00dc19e86c10cc601644d2817b157e12ac27180b7087a1d020bdc05512ea34f4502808d14be00dc22f846109ea0dfc05b8017004205e40a1405980aa25d452f8037030a1ad202bc043194901565618405156a0fec5558055153a0e14546841900aa2a741c28a8d0bd22b0c1fd8aab14be10244d2803b080a2ad419e86b70dce04741f6847d065a1b0402b80590692004c2b8846f08f2015454e81a91236115404a8d3901271aec34886bd0dfe024c2218441039a176c1d5409383aa328c1d5405995860fec5558a5f0812269401d833d0d6e1b9c08e83ed08f2015454e8cb106d20e14546405594be2b0c20489a50076101455a833d0d6e1b9c65883fb1556047402a8059151a10641d183ed08f20da202cca5f158610244d2803b080a2ad419e80550d721b7c35b86e70d8206a402b814907f62aac08e832d1236115469e8a0503d2024c02c847306960d1c1f68013083a024433b81d503a60f3202cc09314be117c1c58abf095634f450284e303d2189c1e0861b0aba2b0c1fd8aab00ae10244d2803b080a2ad419e8055081e1af437f86b70352052408e832d0b0e246c22a846100b21c3c2b883a70836110c47581cd02f6033c33b441b88aa117c23084630e221cec2da8905078623ba1d3c45f08c20e9c263409394be117c1c58abf095634f450284e303d2189c1e0861b0aba2b0c1fd8aab00ae10244d2803b080a2ad419e8055081e1ae436f86bd0dfe1adc373811d065a246c22a84610126016438785710836118c6828721098f1504476441b88aa117c22089030bb615043904093881e11cc263834707da106c39084630a9a0f2a02ac6c10d6e06a402b81491586101455a83fb1556118453b8b6d13e6079c049841900b22a342d080550dee1052049c46114ee2db44f981e70d7a1bfc35b86e719621b040d480570292297c5618409134a00ec2028ab507f62aac08e832d123611541f684790ae215bc20a86f70dea0154546836906de033c1d280950e2a19dc23181cd088501562308b6d13e6079c0d480570292297c5618409134a00ec1fd8aab023a0cb448d84551a7a28141af8055128a055c02886770126004a02cc0571586101455a83fb1556297c196841907c62a3469e838b140a2afc27184ab0e1d015e52f8ac30812269401d8405156a0fec555811d0b0e06a448d86270c36117c2308d5f151a0e2c04f8385157e0dfc54e855d19f6122c47d86b7083a106c36186e707d611cc2b7805714ee33e403181591289015e22a8353069a016402b83a71ac623fc47e854d0b6a1cf43894d6383aa19dc6824d5f94be2b0c20489a50076101455a83fb1556047420c83e90c9210426a9c2870402275a6a8cd3d1519))) (q (q (ReplayFast.packedGroup 6 0x79620380b2828f02cc008840712a1048e0f484a10f1502ce310861b0166048c1818123016600440a381e512e225e42ef8d6712f90796024861b037608040f2861b03760b220f2c32903ca2b1455d85e514890b260d0822f86560c320f2c22f0bbe178c4bc81e5148508be4b88ab90bc228f40f2c1a1061906a613a82e4828f048c05986270c36157c0248055037608041958147144e16cc47282c11065051e461854b158a16cc4624123934202cc4d48123135a177c310861b0c0626a402a86270c3626242af854b1185048e008882112a102ce00880b30dae2582059c6d712b5004602a80111a7a02cc0918383035207940a38ce31361079601b84ee828f0e0c0a38ce31395051e02a84ef015e1b0433187ab01ee051a0d4c98513362644252803706861b0433187ab01ee2622091c0111a7a01540d484a10246033c4c281e909c607941fc8405133a26b44c88333079d079609181a9002234f44c28055019e12841b289a1132200dc1178508824706a405980111a7a01540f289b106ce274c4de83a913ba00dc271808d09421d041a186450d6e1b0416486e70cc620bc05b89b7087a048c20189ce86cf34f44d884e3094226f401b83430d761a441c087371395079600881a9080e0792188cd8b0a6d079602a8d3d062207944fd8037094211841a186b90c8e142434d84c5045727f45b689de83cb07a402a84a11a7a0ff41b383e3074a295c199822b0e46079450743a580aa0ff41b383e309420e942b48409156615cc3228a35059205ea1f1c055098a130c204847c874b0cb427181e907490d9e27181e909420d9c19683a9081e2a9c1e7c56b074b32f419f436789c607a42508a570af20d9c52d431180aa128469e83fd08120c444fd8a570af2296c53381e909c60d9e19985df0ad6143a188c4a11a7a0d9401b83430d821aec33186910622280c504845f08c21ce426f837f0112008405b81791a210c4601b83cf074a08be271808d006e128422a845f08c21d041b383430bb6175c2cd86b70d821aec65686630d2208bc11686b50f561cdc2868311087a10fc065853f11d6355c6b543a5874a2aea1e7c03707fa0ea4553856b06cd0ea6196872910f10e9627184a10e820d9c2e985691a190d9e27181e909420cb41a186b70d761c3c34884d50a1906a602a81a9094a298a0d4c1a9006e298a0d4c055002202cc0d489a913b2359c5628a630d72191c35b83fd155e0ccc69e8a07011a07a41a4891d015611542b5870f09ce13ac26c84d70c6216b42038613073e1cc41b083c1129201642ac434988c21314261811e8457138c656870f045e15cc2b582c9145620bc53340b3806a0154253822b0d820d0c059422b806a21ec02a40b3941e00d402a84a70022117c230817d0d0a198435f822b09ea0e0c1bf8343011202cc529422b802234f402a817d0d061a4434286bf006a129c1a181e594c627ec2718cce83530d0c53141818252050a0bec0350df1052e1d18350828f338c4da4059894a03c46ca40118022101c02c411f94f62db44fa40ef89ee08e2069c4c5098603464d78b6d13810166008899700b203444cd83a3133602ac02a8627038e186c0dd84610f9e2622068c991006e015425283430d761a441c689a909c2333c4c44059932200442278997006e015425283430d6e32c435f8993002201642308b6d1302079c19880cf121a02ac22a80d3131a03bc4d4839909c2237c1e0867b0e821f9c2df85dd0a7e0342077c6b90c8e033c1c6899b09ae15544c440d3932e00dc02a84a506861adc65886bf1326004402c846116da26040f3808f0662033c077867b06da047c4cb8055006e1f9c2a5898881a31ae432386b70d1213642cd87150db20ebc06880d3040d047e2df82e70d72191c3608663006e129404780cf121a10dc22a89a9071a266c1d284d909ae18c42cd83c70e2a1c4405886af0e8a058421485eb07c60f0c48040ef85ce00dc02a84a5068601644c9808f086e1184270836713520e34456899b0d721b7c360866300aa03bc05883cf02c207440c58551045503be079835f1245016602a846113262db44c080cf121a11541af89231322016420289ac80b3128c028802b011e0d0c35b86c10d721a24658865b0c8e0824103836f06d601c426c84d70b3e034c29184e901e616c46ab83ae8023015402c8011135a128c4c8803706861ae4323854d019f118426284c31302004e5b689928023106c02c80ab00aa0ff4008832d094a00dc00980cf150a2a442b583430d6e03ac38781e502962712075c461098a130c4f58b6d14d5033e01b8055094a0cb41fe845508c2023c0be8917156603ac1a080cf0d6e1b0435c86c30d1232c432d86630c8e0dbc1b680ef083e047c5378b6d13de131402888dd040e19ac26c84d70b3e148c0a385b10841047e26180530752047c1a9417d806e2174090c6cb068503ae02a84a507fa24fc1af834314de1adc658812106d9004e20d8059002201541fe80ab08e2004c5428ab3011e139427480eb08c624fa090c3a306c22a52075c3fd01d603c450d411f89b201cc2d685b10f26192a075c0cf006e12941a186c10cc603bc35c8647122e1154058817d0a6e20642d685b1009e3262067c4a5009a03aa009c47908360164008803700aa1294055845506861adc36086c30dce198c2c389151522150449d801307da) (ReplayFast.packedGroup 6 0x4dc08b80cf094a024c0488013019200ec08e83430d821ae4338865b0c8e1f2426c891f080a034c0c28283858a04f20e7c40512aa06144e9417f85aa0ac209bc11707f625b40088033019e12941a186c10cb6024c01987c9127e0a4c06489ce822f033c08b8303007612941a186b90c8e0fec0498091026e05fc49f80c906c2273c1648a9482ff12941a186b90c8e1b0432d86b70d8602446648aaf10b20e4454a413787f6286a08bc303039e045c01d84a506861ae432386bd0dfe1b04343809109ae14f4141838b096a07ac09b857b0b2e174c2fd8c4f02fd0a0e252803b06861b043438c4f13b105fe4e289d302fe106422241eb896a341c2fe84930a35073e08b80cf094a024c009803b06861b0432d80c90dae1f244a4417f93a6061c4dc4137826e26dc14c8a28826f0a1c14189b8822f033c2528091022e004c01d83430d821ae432d864709ae215c2a58a170f920d844964117894a024420480b300760d0c35c864709ae152c14989b48127024c059801112ae004c4d78045081227dc144829b13c627940948366812705fc4fa80cf13ce045c25283430d6e024c4f881cf13de10144fb856b026e27ac6588627038e0e4c1c6895713da0a7404783a313ca0db426f84ed13be07ac129823483d70b5414589e282ff073c4f780cf13ce045c25283430d6e024c4f8840513ee15ac09b89eb065e024427081230e1e277c0f589e3089e114414e89e505aa0c2a09bc0cf065e024469e838713be048c4fa4093839e04d421b840d019e279c08b84a506861aec34886c10cc619c435b86e71962073c4f78137121e1154199834113d610641f483ed08f215c41b78369012a0e8c4f6839113ea024c09e817f0756151c2ed850a8683073c4f789e7022e12941a186b719621b9c360866306661aec34883850716051c4f689f509be120c24985490a16174c2cb4333826e255c0c28341066627aa1a0c41919562172199cd3d0d6a277a0e7c45f067233dc4f183fb051627da09bc45f023a046c4f78d0f13c5047e01080190189045e01d803d002626ba075c0010685034e4a080d1805a1f22067c0cf094a0d22067c0cf07c60fec06783e308c203ac5b6833301a2004c20783f913e1033e19980d10026047c06780d3080a0ccc06884b906920cb409b83cf06821adc048811f019e07ac2b9870f09be11840758b6d0d82198c33886e7002600b422f89f1022e0d1c4f5837f028e0d6c09d8089074a27b407980b0823f11840758b6d06920cb409b83cf06821af437f86c10cc60ccc06883eb097215ec08f840513e2165c2e9835b13da111420c89eb1a7a277c6848cd70749047e09b83cf066603440098349065a0d04360867108c203ac5b684b90d72191c01680910276045c4f8841d039e060c1d28393023e33241f2441d866603442ff8d0c87d711f419980d1052e004a075c33301a2004c1f580ea881f11f409a845f086e103419c8cf70516033a1f5c349065a04dc1e783410d8219c419980d1002600b425c840514e6056408bc117027a061468483a481a3118406843a9805e129c664887b0e3d047e230811e86670ea41f18333026e0f3c017834911720d021f2c46114262db44f043a987520fec23e43a988be0ce467b8289019d0d26230856e822f047408d811707c61614067422b805e1be20e7c461083d04de0e781371382129c33c8a48826f073c09b411788be045c08e83f707c5073e2308b6d06ba27b40e7855513c1073e2308b6d13ce073c05984a500760d0c35c86470122135a0e7c1cf026a0c0a0e7c35f026e270414a847c826f27a409b801281a70a2c23e4091897a13142618091079e350c0e7801301a611ac33c8578839f13142618091079e27a414980d3026f0324075c29708f9032610d86928123130c262809108fa0324008801301660e94069804505120a6c0678129028606841d48a388193130c262809108fa15e40188421098211ac239845505160d0c35b86c10dce19c432d80cf0b6e0f8c064811d07d604f41f68161039d032626284c3012211f414580cf0b6e0f8c2bc803108d60d0c35b86e708e604dc1f68157098613142bc809108fa04dc064842102aa11542608473006211ac1a186b70dce0a2c06785b707c60fac20a86f70cee1bcc35c8647097e10742118425081e03ac38983870b620d242a384dc819f11841f240c9806211ac1a186b708ea11dc026864301922062048c4c3098a15e40188421098211ac239847508ee11542308409019e10141fd8343081e0f8c35b811d0dce0fac1f68419083a03ac69e842902ae055420a86f70cee01343218091045510a626284c307f60f8c202840f08e61024067811d0af200c423583430d6e1b9c1f6841d07d61b0432d86710842130422a813d039f01dc03981cf009e013433a8414884311844898b6d121d107e51c8b6d13c9106e35d86910a150f965168b6d13c50f8e23089ef16da29ba1e7c461126e2db449443a9808a11845b6836713c90e96230896481a7118406943678342050a198c09d046d0c0e20480b28593129c427414788be118404f837e8167004c4bf8055198e2642009c147008e08040f289ad03ca0b2402a84a3019e051c05986270c360e241c9838f132e26444d4855d13360cc42708549060611840f3879913020e8c00943038cbe19ea164c45f0ad615b44ce8d0f1315)) (q (ReplayFast.packedGroup 6 0x64c06245dd96aa1566022855889cb120c24084e48bb71eb412d885e8bb3176c2a785d88bb72f742aa8bd48bb3152c5e943b18f4607ee12d87f883f3229c12c888a80b316d402c84b90172121430c86230a1e0cac2d081b503f207ec16287a304b61fe415d856d0ff507ee2b8880b057215b444d41f983f6342c43780190092010c1d881f90f59143e28785d7858a0b0c3ff45d58582229a2e0c2c710c516fe2cd82c50aa116b6314862704ea09cc16b812d039115463ff825d0f450ec657d8acf0b1a0a2c4388ae706cf0bfc13b41f981e22d140fc858d04ee0bfc43841f9968a2c1c1458b28831f218c12c885e80b3016406ac54b0b6902a609d818e80b302e402c85b50972188c64a8487090a120c24085c103f2154413f829718b22e3c094817b01aa09d466182d706ce054c0c68143004e14ec0ee80a9076204422a8c4b9192a188c30c85c103f212142df8b430aa20cac0da85d50566086c2d68af901e20b143d145d584fe0a5c62c881f171d15462cd82c30aa116fe64a85590b7d17060fd80490b7f0a5c5c745678c52189c0d0856680b301642dac8c1058a2022272cce90226092e06d853a81bb196403840598172016406e8043010a07ea06ec0591a5212e430c80590b42155424284830902342c11285b501ba139430f86190416092c1c786028b6b229c12c888b0416205a2d0c1e10655016625c86230c32155428485a1065606d402c821b056616c41b080dc8b63168c40540ad898a11ea02cc4b9015a14242aa82250b6216b406e838100b116c625c80ad0a1208942d086190656077c0d98555090a120c240813d061616b406e85b10a760ec402cc5b300b116c630f820b048e0b941ce8275035a008406b84788b5b15c4405820b0b470ae444d45a1897215542cd80dd06c212e42cd80ad0b662d1c57e80f105861ee202ccc8b168e2bf402c8c8c8b37229c2c3c25d0f81142643782f3858a1fba056c4b90c3215542418481008e342c284821b015a0cac0db819d196e093429d857107a603762d98c92815b187c30c8321015a180c0d180dc815b1554173830d05e60674056857986c2324a292c2c30f81142630c84b91a16011c2aa8485090612041128509065606cc0ce8559018a008404f852504ea082c29d8d45071e324c14b8b8a8a4b011c65b84b90c3e186417285250615142630f86190642082c123824b0c06068c06283050042026c0d4424b848e187c31386190c460c1c186816d033a1424125457184521f022acc1a10286008406245518c3e1864453858d05e614962278602815b156412e858d0159142628482e486430c8412d82590f710c86442825d0f690bce454825d0f8502e630c82f30aa20c9c05c8525114a0c845e0456d84160aca292cbc10c320c9c30f83210a4a22a42ca86048a4b0c842a78bd30c320c9c241849f090217945ec838f17922c44431821f0a4a08ec12d853b07ae1ee2292c885048e2e841f586ab0d2902e630c83270c3e12e4302850b0c3202e41938321114e0b143ff40b9864e02e445482c3118902e625c8c710a9e02e412e85248173319c63885df18da0e3c597838118c615b462f40b58172000c05a456f878a22ba2b6c03711e915763d6825d10c515662c687c08aa30bcc6378551052232522a8c4b917b9151e06c824c8a4b163445342f38a4a0bca29fc257111114962a58619064e142e45282c311810bce30c832705e62f0c1908863114a089c2aa836117a90bce30c84b90c3e1814193850b0a4a0bcc2aa85310a7e151c1b082248a8f187c2a382f704b20bd44468847048e0b8a2a3c4830902187c45482fb107a0b8c1e98541848e14ea29fc291192514c629882f705d2228a298c89d05e222a2292cc730b66143e45382c11015142e30c84b9064e142c19088628a1731cc2d9886e8a1304b413a44ef81ee1efa274c03709cf32ec1a142f38c3e186425c860505e513961eb853a89ab131426b44c7809207ea02cc08f00b10bce46182f305ee0bec452832310850bce461889f05e60bb461288a4897b091c11a42f390860bcc4614059806e016223dc4a50a110dee0ea837a88f313e43a3426f893209ba23bc4a119910b3e1e282ce848b148c122447580d2168a199c1d1066503fe0ec80fe88c700d46274429894a349a212c0370685108618a876a8187114406143a58c7e0caa0a9c1530749107e01e88d0883b07446ad433f865a0cfa08ac1e90229079609a81e48127024c4f9440f89ae13141a18bf287db129438643eb811a138c11643e5895e0d0a1f1c37701be0ee21e7c09d013209421d5c16f08610ea60de81b50349019e03381c8874b0844159436f898a081a1a4c349050e0a7c62b4349971a0a245ba4347868e316c14f8b76868f0a241438b90868315fc13b433388761192197c6fd0dd50a0e298849c81ff096c06583c901fe33f20b2c09d047104f630c861f0c0504de31981d50de2192a08bc1a102c9034e18180d3026e298c25a8117137a0a6451b85fd050e28ac2bd8596826f034c08b89bd026e04f452941cf86c224ca09ec09106c224cc1d48a0e826f0c0c0698117137a033c01c8ac8822f004c25c80d307f6024c0678a57023a0324499802d02b21f2432b866f027a34244b08185080a296a069c30301a604dc08b84a5012200ec08e83430d821ae43388647052613640e7828281a7) (q (ReplayFast.packedGroup 6 0x13963c4878d0939118e0f881ef0a8d10763e082571115039e07381c8882b112c2194321814208da125c35f044d05fe16a823481031454662405980b2331428a805988c6202402c8081064215c42318059101618c425b87a304b61fe429c841510021fec1e3859f10021174282880702fe1464406417f8c3214742c6817f0fc2309419182e70ace1ff20bfc43f083a0bec2f640818a32186419081e10652016425b84b5090a02041ee84e50496040c0bf457188c61fba2b7c8bd057e225a2b3c5bd0cfa179a29fc2c511790d1e1e4834688c7118c286c2c50b45118e28684630a7e0b14460453f858a15c2231c059096e10542fd43af8c320caa1a4c56f0f7d0d1e1e187ba82ff16b430c81e10652092c0bf83490aaa0d1c1d7846317bd0d261a48bd716a20a2c5db450d8c32168419040818c3207841948489090e18a431383dd09ca092c03d8081020602ec0608877004e35d4185450b967a16cc5a044eb80c60ee2231c28b053e2eea20fc7bd04b6221a190c50b064221bc190835d8b821fba190c059096e0d742a8859b06420afc36584158416087a1aec08506ba17a2207c59d08290ebe1a38b52875b0c843df853f11490d7602c825f896e089a0e9c7ff0ff2096440440dd81ba21220bfc0450acd02a605f887680b31224284805903ea02a408ac085044d02a628480590c0a04540fa84870906120430c86230f7e0d7403e808301520f040bf823b04ae14ec452821f064e0cac10c81b503be0ac41cc839f06ee12ec2ff802704d60c2a0bfc8890a7203f637b88ae8153202403781f50c32097c29c888904ae032c452821f064e0cac45d81b503be05fc42180a907a6127c33c83ad08c61a0c3488ccb181102a617381d301fa199c3348ceb0e121074461869301510eb624f86791905097e1b08483090214ec11d88af1012074c12f820b0572226212fc06f093e147412f83ad006a118c34286810d7e191c20743ad819a03f458b8665098a1b5426b83af0e2e1a24369435d80b21bb4284424788e2143208ac1150dda1bc41e98722822b120c24f84810a7608ec20f81150a9e152c12f824706ba118c33f8685195a1afc1f5870e86bb19e4599425f893e097c231867f0d121be41ae867917ea1b4c63b425f893e2cf458c835d16721a8c34586d2822b107c24184810a7608ec30c85eb063e07d424f851d043e0cac12381cb0cbe00d4627867f0d061a0465686a50c8e097c07b80ed06c2323c5508a9f1822154c0468115045a11c427584d90b5e1c5438586d908d20eb4456465f968615541b08b3e883f120c240853b047607d420f45eb8d421c4c2f5835d0ddd17ae19086f5093e00d411d85eb189e1a1435f867f0d121c8432f8679190d197e32f834317ed1c861a18c788deb1bd42a7854b06c22cf237ac49f0cf22cd2351cc4f08c600f459946a183ea0c8411d841f8442091c24f8679083e313c33f8685195a1afc350854b0e1e0fac59946a1981a2cd457880f10d5d181628480590c0a1c8437686a10906120429d861907a60c9c195810706be0f8a350c31f093e186411d82610d421a9c35186790d121c7c3958681189e000401c87290dea143423884d7040e302c1238bf48e532e042ac83268e43142402c87210dd91c8e2a7854b0df11bb60fa82268c0b142402c86ed0e4222943df8257111220240fa8605043d1c8637887138a9e152c1b086f9893e19e464046ef893e19e437746f1893e19e41b086ef9906155464346ed8a1201640fa82210de222943df8257111214e412386ef0df21c4c24f83850e42313c34286830d7e1a4446786ec8e4300bc01e8ad88e2707d432882208df3127c37ac4e30a1a1c8c3958cad0d0e301c62746ef8df21efc4528257111214e437a88af0dde1bde1e288ba8de307d4110849f0642091c37b854b0de22b6c0178c4f0d0a1afc387c8cf18151bc637b854b064208ec378849f070a1c3c627802f007a2bba387c67f0d0a32b435f8115119e31ea37bc32103ea088412386f70df3304c56e822b0d0a1afc4678c0c8def0c8411d86f10deb127c1c286f5189e00f40178af08deb19fc3428cad0d7e04544678c7c8de31bc4377849f0aaa2be40178c4f0d0a1afc3868c868de3127c2a7854b15e600bc62786850d7e1c3464046ef893e2bd4647802f0df21a1435f870d19051b4e2648cb48d97223c12e87b685af04bc16b418f831e21b235ac3c310d51abe01a8cd30f551aae01a8cd301691a5632584328d27187c30c84371a61179e3a285e68bb7176c436455d8aba21b225ecb6d19e209320bfc4830902188c0308247097a05fc10c467b8cf60b1415d87a48cf71f1c15c87a88cef19dc16282bb102919de46a82b9106119d63d987af0cdf0f0c3d8424b89061204681824b0221197e02d836e8327026c0c9465982ca0bf465b465780da085232accf500ed19465b683628c9705dc0b7830a85af0b5c13b46458a96320a309c6130aaa153c5c746139716152c5c4405980b216d2302c20b057a22622eec06100be0ad205cc0151051016602c85dd01710ec62b882c5076117762ec83610bb917ee162886e8bbb17ec30c85a1044e1fbc25d85dd0a962b540ac840916a517761138ad70f5a03c40ac85dd162517ee2ec8361044e17a22f5c3210aa2082c160c2b90582223a2f4c863058621ba2f2c65b0fad178632884288327) (ReplayFast.packedGroup 6 0xdcc0fa406388ba115c2b94003893e117422c845706761adc35c8cb10dbe0f2c031855506ca0dac0018089012e1ab424f86a31432120c1fe86cb1a7e08e414f89828d97116422d845711f11ab622e8457093e12dc19d86b90dbe0f2c2aa89b280c712dc25d89c300c6155450a44bb88b2116c22b81f506e623e20fac45d08b6115c47440af8d4a002424f845d08ae02bc0fa80370d460d0c35c86df0796152435684b707f227320fac009093e07d435086490d7a0cea0fac6a5015e07d41c984ba8d6b1b1c36186cf0d6e0dac001834289770024352845d08ae12ec66086b90dbe0f2c2a486ad87f22ab225dc49f08ba115c19d86b90dbe0f2c2a48aad07fa269a0fac49f08ba115c4a984b712ee15242bb83ca815f1a940fa84bb015e018c2aa839312b102be24f803d068602bc35b80f71962197c1c38a148cbf117422c865e880310044b5442d88ba11642168a8b0e1a1adc658866706d62af4047839312e51a96004849f0d4a117422b833b0d721b7c1e5854f143d1a96352829f1346127c01e86a307fa2aa2352cabd096e2752351c34319e61a8622c845b0ad60f9a349c45d08ae0f342bbc57706750cbe22c845b0ad61a0c19783e68d07116422b86828d17027c013467d88b2116c2b5867d19f51a0e2ef84408cfb33cc1f346698132027c347466788ba1164270836887df117422d87508013299400489ab0076117422b8ac1094a0d0c35c86df07dd197e047836a8caf0614221465588b2116c08e83e88c5332c437d4009801229922b9c54907950fbe1e5855514490cd6029834e815f117422b88cf0aee0f32004c00911ae276a031c45d08ae18a2004c45d08b2116c22b81ed009202bc4bd8ac1094a19544a58a250aaa0f2c36e86df0d8632c437386b90686000c002800906d629f4547833500c6027c013812b02522ac4519857307dd02be01b845d08ae289407b83cd0dbe1ae40578ac08cab117422b8655079a1b7c35c83ed1581195607d8a24863b131402886b70fda1a2418e4633836e0ef22c0cc97043115f62c0857d0c5518c60be86830d4a0982314c8cf079615de37086ba8aeb15dc2ba862a8507172414144698b8e0b92207c13f0282038203bc149081d01d631a81d9079211a2000c077000201d2307c4f506fd182e267862a84ab07bc12a46058902122c28d430f878e0c3a2fdc4f30a3517b630f86150abd17ae227860a8bcf309c61140d381a6015206ec0530a96128406e45c1830a06245b14541866a170223ac12d08e913ee27d85408bab134c32b414d88ba0532233c3d308cd1706265849c8b7f218443782bf0fdd085668c839680c3018410a45b1888216be37e86ba8b47168c43645ad807600f45a845a5896e07fa2a0c4cd0a81168e35a88648b3f025c3c3459d895e2f7a256c4a7095a12cc6434215899a08522cdc74f096212cc61945858e1a00c432a40a9817602a2086c1b503860432104c05b04110bc617782f110a915c62aa854f19290a6614c8b8c8a4b14943e682c50f4d096612c858504ba15c212cc2590fa916164708257119915c612d88ca84b31f1412c87ca8adf0cac0da82b28a8f086c159428198ae0a045eb4529977e31341448c6a8a3b132c1ac448d98d2152c633443b887615542a58af488772bcc2a78af8885f036c1dc4427804209da211c2e905ea0bdc4284113836a044a20ec6290c3e189c30c841c884315ec686409b813602640e4441d89a20862209c1b31b090ec60a282b482c310ec0b0874286270cac0da82b085a7011c65b42d1861a0b82132c4370819072e0f881ef03e60b4a0c5c48d092614ea02cc059031601640e585d483ab33bc0ff8043021d072e2eb80598c32168402c41138386044a085c61f0c4609b418982b480b3042c02c85d7083a229a02cc1d50216016430c86230396222c46087890f1a1f0440588bd019614b469281d911620f141958327036a077c17388450b6222c418a82b104ca09b4450815f116605241bd84210c1e1ab416841cb83960b1440341cb8c320c9c173832b036a06cc0e5863303aa016430f851d0c460b1440487a30ec21d8c294852d0a56349440083c5059e11a41b2870305761aa43fd82b104ca056c13684350ffa170c402433999ca0e52189c1bd05c90b060ee80db01820f5c088428387e20dcc2174249808a050a0fcc4f10a35075608581d50bae07e210ec1ef03e60aba0eac6190b42042c1d841b98a6a0a0a085c52f02161424404852f118206e415f88988373031c2eb413785f620f2085c10b026e062e2eb880a821704dc1608509041604dc02c818d037209242df8085043a3424085415b83e60ce42c2849c826f14240638137029f15bc40341378a7214242a380c70c32147422b8635026e22cc40588b1113605240ea83130b4a11a438387030de61c4420983e1029e16843e0414f88ae187c28e80cd059e193c1b2842702b610d445b41378c32168431a85390a12151c063813708ae187c28e88010ff61e8c4018313029e167c0ec80cd08d20b3c383870306ca1bcc388864f0826109c0ad83e1086a201209bc6350a7214242a380c70c320c9c19581b303be0afc17381d508d21c14675861f0a3a224444987b7107604dc16783e106ca10d444a8419084604ec0c540c7818e159e10581b88a8f0f042a388ad078e35343de454787820f0c1e48d4d0f75))))) (q (q (q (ReplayFast.packedGroup 6 0xc8a06cc0d9069116960b682dc82c318bc0b044c999aa0d0a104c4c90411167631e85a08b172f6c13f8bb88b0f113c1ca45778a5a0eda2b9c3dd072d157e5eb828d18d5156e227840c89e712d42ad44f1896a146a1bec4f109e618aa0c7c37d031d039e04d80e686fb157402c837c8ab714cc24e84f704a103f607e87be8a3b120c3e8450790fe0f1444044ef8bfe0e7a256c5d9095a19e425dc4bb0aaa191225dcc810a9e321a24fc37506b1123615c88c688ef229c2c388c088ab0bec46c444b984e12321b7c4a5067508b611e84e306de002c1164435817a050a216c1a10491028627b80a087d7129426284e6846b185c3118564814303bc11a80a104a50f3631f8d2a879701642b243a78a5a14721bec0d904a5059627b816486970c441f640dd805603721a4c20b04a50cf621182f110990c3e25a8ca4819b0334187425987aa159212ac63f064d081e31f85a083cf096c291863500ea0f242ad41c79b2202c20abc3970c1e0e7a0aac4ab094a12bc64a4147894a167208dc1f104a90256692855e80e3008400b814280b7170458081871639014e029894100aa016c1e0837d13a6189c0e3861b0376118450e85650aaa01c410d808504a60cac1a4825880e30254038805b07820df44e98cef0906051c1ca409580b6015450e85550c4e186c1e0856506fa274c02989410086071c2d2821b13e2094c04a8521140608f444440958376186c0e3862700b6015450e8555078215944b8811109dd01c602d83c1073d014e1be89d3002600b4029805500b6287407d80710cb61b041f68a5a811b00dc19e405b953202344a0805b12e20df44e9801310420e9a02dca5b00aa12941be89d3002600ec1a186b70d82198c35d8691012a2a2402180ab011e016c4f8821b0b4a0e7202dca5b06fa274c009803b02360cb40f386430696016c5394095995a296c1be89d3002600ec02a84a51a7a0e141c18a0312e22ae41f587ab1996096c50e408d9532296c02a84a506fa274c009803b06861adc08d832d00a602545448d3d070a280c4b881e9011a190a04ac05314b60154252837d13a6004c01d83430d72191c35b868902360244196891908aa0f2c06981e70cd6081c321881909ae05540ab80cb011e025412d83f287970df44e9801303ca2aec14587e3145d0e9e14b8aba81bb03c406e437d91ae296a08ecd930e19014e230805100a60e9a08dc11d023628bc2db8aa6866f06d419542839a4a1592123c1e10a0d05d622581748007116c22b845d000623a2106c03f0d1504060f083248007083422b845b0f3a1e7c22c88f900060f0419b828306e60e5425a81b90202091a19bc45908ae116c47c837308b2115c22d88f907820d540044247879612741be8432841b116c22b8459088e23e20fac373072905de0bb85d105c1018e19b806282730cdc25a862880c70dd424e4009876e0ee430f820c8007117422d845711d21b2c00184bb08b6115c1e0879f0f3a2404224813908cd000e25d80630006002422e845908b6115c1e0879f11f223a43ce88ff0b1607d430f81b907e2091c21a81bf077107d622d84570f3a1174474845911f21e7c25d8063000600241e0868f076e06fc1aa8247079a07d41f8843309e612721e6c06300120d7c1238a5d085a250a1e5c5c90b9a12721b5c52d0d1d091e1af894314ba2aa401884af0d45018e004836b00c61524251845d08ae0f2c36f86e50e4a1c7412384771419018e251806286d700241b584a314c20f0419d86b70dce1a8455686cb07f207d21b5c36b079a0e2c1c98003093e2964525845d08b2115c1e086a513f20b2436886cd0dfe1b7c22083cb0ba634ca24fc38b1496117422c845709be0da42b986cc87a3011c06243cd87160e4c00484a30006117422c845706761a4c35b86bd0d7203a437386ff0dbe1a841e5853d079a2a1c221844102f2174c28d85fb07a21b2c0ba829f018a011c4e143cd88ba115c00484a306761ae436f83cb0a7a1af437f86b71962000c22c83c106d20b2426f86a50a3628042e9844086e3117422c86b486d70dc424f895f1496197c36686c50dbe0f34498835f06d5127e1b8800909460cec35b86c307de127c2bb833b0d721b7c35b8cb106be1ab224fc963024229a21b8c0090946117422b837106761adc35c86c30dbe0fbc1e585551422117422b800909460cec35c86df079615544ac845d08ae128c19d86b90dbe0f2c2aa869301e60d7c495437180120e1c22c845712be29641b88a4706be24c41e686dd0dc61b9c37f86a10886127c52a46ad879a197c49c43cd88ba115c1e646a588ba116422d8165066234fc1dd88e68c5313d424e43cd81e60f322bbc45d08ae1ae436f83cb0aaa2562090c0370242197a1e8c4f515060ff44ca437187de1b1c3708a0d08ba115c2aa80f707a10b2622e8459012e13b41b840af8cce18a43414003815e000c2bb82c9070e292a164c4b713760b2452e45778006297422e845714c215241e586e50e3a1b7c3928a0d0e5e11c423b40af8006297400180af001115ce36f83cb0aaa2832057c4bb015d127e0c283fd131d02be52c80af14c212dc4dd8a4b05930b24506436b87de291a164c45d08b2115c2aa83cb0dba1b94658871d06d211c416440af88ba115c2a483cb0dc61bfc341400380121a94057800306d5018e2bb806286d70f0436581f5872a) (ReplayFast.packedGroup 6 0xbc0088053080a01444ee829712fd01461498295135900be008840700a500460178409002200bc0f2805507ea024416284d90e3a1afc19d80cf137900be02880b306020044028802f04ca16dc059815900aa129421483e10695014600882b900aa0044059815900a201bc21481ce80df034c35b868904120d841ad893680a30c3c017c055016600440488293058a26f41888428802300441818293005d00460178293005e02cc0088295051a09ec4be8a3507622912017c02f00a224cc03781cd00de004c0288301852e299a037c9bd00a3014401d801300aa1294037833a80a3015425283430d8219c4017805103ca0d2c20784b907f60c0402b84248603004c01781850602208448f430180260d840c38300881f0154252802f086e10342db83e187c20d7c35c86470d6e1a2404884d90b6628d42168a7e87c3253413f892e8697004c0f2843701a610e4206405180aa12941a18051005e249c02a84a506861ae432386b70d12024426c835f1382034615d820880df1ae43238055094a024405984d90b6610244ee40518d72191c02a809101a615344ee402f80a2004c01789bd006201ba017c051016600bc03782950812299a067c29514cd01be02a8091081e0fb41a5866b0d8216cc2f2847c80a304d402883e10b6e01bc02a80730cb61b0413e841480e700b403980d1019d0f86132840f14ad014602a813500de0f8413280d300a200b403986530d1223c4226841908be34f420789fb047a283a22fc40f14991136069820308be08943fa4431886226b221cc5b7052e09f451a443182b22532187c43708be1184410830e860310dc310861b08be05e40c283010b2610c430486d712b910c64108d07073d10b61508208828701040a144259246350449f430f82ae0e7c00b830e882b24bc1f68a2a881f0154069831d863a0fb2067c051019d0fd625184a713b90fce01f8d86876304a4216439b892a1a7a194c3290fca1dd2194c2c50ec109662968258862b2eb417cc8d7185901ae0ef83a480cf01ac03342f1854e06920b5c16b03490ad60538501046d06be0d782b485df0f1c33742ed8b7610e4388870308c90bae26e846b09b50ba6265860a82670fd42bd813285bf121c27942a3890e0a8a106c4870419025624380948507121c14142dd890e103a0b5c48702d50b362438d4e8153121c05441b9890e06e2165c4870cd905a624381688583121c29942b5890e119a153c4871b110a96243887680ff121c03f4027890e009a143c487093909be21881568197126c065426782e213fa12bc52f069109062e28414847f12bc21241478966051a001c003133107c60018a5083bb000c49e41db80062a6a0ecc003152d075e00189fe8363000c4e4416d800625a20b3c0031541057e0018a80828b000c549411b80062a8a072c00314d90386243823b01ca0382065c5a704dd009617482f08047344c25e401b83ae0b740af801b02da039418a81f303de114c28b81b10f0635b422c816702361d5c06581d9004a008c05581db0efe149c1e2865d07e619940a28ced0d520ad438c85c3054a1de20edc1d70ac605b2011c16d0036114c0eb863b0a2e3384011849703b60dfc1ea839e83b7075c0b685170036114c1ed839a8237046c0b641d783ae006c060801b03ae07740b681db089a35ca0edc1db03ae006c011849705820dfa0edc1d7003605b4229857283af006c0b68d0102be166416e80e5062a07cc0f781f10eae1e143be80cb0a46096c0eb86371a762fec5f18a0b0d620b2c166864f054e1c440a285390ef1074606d868e836305b431d801b0a2e33843c0415f803605b4680877d05d20b7200dc01b03e607c40b682df01ca07bc12b877b0ece1e0c0af81d103b616645f182cd048208fc133877903620bbc3be41db83e607c40b682df05d906c622b80e5062a07cc0f7863903b61acc35881b107621c4212bc16d004a1d5c08dccff0efa126c24484970922123c3b0402581ca095c2e9401b865207cc0f8816d05be07b43be811b18022e74012801b050e050c31342dd83e607c40b682df0ef505b619481f303e2174c3c7859705d60be416e816d0ecd165e24d84890b2e18a407281ef03e21742314c59901ca07cc0f681ef03e2326c1448b9d047a2e5a313c0e503de07c45b18b5f047a2d6a2e9c3290ef917466158bf1047a30122ccc0e503e607bc0f88c01182a08f45f64463800628ea175c2eb0ef90ec62cc83b086530bbc3bc82bb0f110bbe0f981ef055e0ab430b81b506510396072876c85db1dec1778766849b16bc19d40e581ca07b40f781cb86c20882072c7770ba6072c23182ed01ca0f142e8875c83971ddc0f981ef03e219cc12686230c3e06fc0e582e50fca1dc4313876e875f09340db83ae8c4f099c02c8c1681cb03940f781f10e9a1e6a2e9c7770ce6188c0e5879105761e82153c2cd054a0a9c64c45d183de07c43a6446988d20c1229cc59905690bb63bb80e50a720bb43ad45398eee03941e483c70f2d0bb61e1875885d70bb43bd411b8ece0bac3bd40e581ca14e408d4337855e0ab430b833689ff09ac17242e185c20b7427f83308b9b00ec39a834280b7016c59145c9965a31940c28b7a8b83187c30344658c5e1192272c0311191126630e8606892b32bc46d448f858e1392243c495090e12642478763058a1392191c2e30c2a)) (q (ReplayFast.packedGroup 6 0x2daa02fc31b0116054202ec62309a1003e00785be807f1f7448483c511ed003e007803f00ba01ec2f485a10b3a040430b821d02e101762f4800f063600fc19484310682021c24a83bf054a017402f8c2503be06540e486170bba20b4265408b825a04ba007c361001d00a65d288d71839003e3a9816f001e04440858029097621b2014c35f11ae2f4c58785d907e62f32007c00f0bd200a468180e919b204440458c81178e2cc425386af056a3022045cd0301d2336446b8bd3161e129401b83430d82198c3d582b5173d003e0b785e9022200a408585db06be0d04218832919b20c7c1b2823b0b12183c0a58387082e003c6408c75178e293c5988c7f16fe129c318817d098600e40c286ab0aa6151433f868501ea03b43618661016e002c04583530e02053416781490fed003e1af88d717a6271c5878bcd16a22f44252803709860c441a186b70d821af436186630dfe02d405b8443088a03b4005800f011618bc1a9837b0b9905be3a98315022317a40b7811102160bcc28f429f8c7a0bda0cfc4f905b5044606d811082df042c2d1414b862e101c0a1815703be05bc178405389da00ec01b8b00805300a41cc839719b21014203834a8053042c1af842f005213f41cb84f7080a0d2a014c10b00520d7c0298059076d00a61af802918822c846168c35006e12941a186b90c8e0be45d68d3709721a5c622409788123112030c37d16920a545b9402980520d7c085842e80530e6466c843106be042c02983b1076e16241cb808700c213dc014840508fe166c04b83df06861adc3618cb1033e0a7c0a5442f885e168a142c28505362eda27eccd90731052e5b38b6902962d6227bc34108a2050a01cc03d0071127618d849c8307319459d8183170d127e2d4849f08cd13ce01b84f2807300d401c8b0285df121428d40538cea141c33a82ef00a513b658f803316c90d761eb81d08683006468f43038baa008e269802282170f6c103856102160e1c28885170a2a10c419485e91ab214ac296860f068206cc3258d6882170c0c11a8561040e10c4085847f1972070c15985be82170c0c2b08cd90a7a0e5c08582b71ab201641af8097080a0a541ae410b872e0c0c2b08cd90a2e1454194853d0bd218fc6ac828300b2042c1af840508a20d7418584f70536025a02fc01d00bd015628c805485bf0ca416f42a38ce60a8a187c63d061d109e16a84850906109c11c44d9810601f41948026823b00c408e432385fa0c8a22ac3bb0ba90c0e2768d590bd1067e61e8c3b0b3e2ffa0cac19f032a0c0a218c0170ea9025e5d48bab172a2eb404b8b9a87bf30cc5d3829f16c90e8e158821d05490ab626c81ef05590b36024873283530874166412f825e01ca0b9c02102e606a21aecc4917662fac1d18c32804b009422a420787be158410380850862089a103c86f040e0d7217ac21f1b02089209bc2f5026e22a21a0c341050d0bde2e2809085eb0bdc17a884688d311a418640cf8d32033a27bcbfb18462f8c60f80971841071e01b81c701190436054810c89e700ec57f44ed8a5e0182275cbad05262daa1d1c03d07d5025e2768097074620fc0a544e984d60c1a273c4a5094230c2212c23505610d2e212834b052a2e3204dc09b104d136623382b0897b0ad41cb4495807e1d5408384bc8923085c248448d892a0b14246449589b22042247c2e50b96123a059c319012202cc24a44dd8b960b92268c61d09a1136e2d98c8486030c0428d44d98576203a268c50308cd04ee415813b10b512f601f8193060510662618418896b12d428e851a892f1464289846682e3078418b8103015202ec060817100e5122624b84890a35099e05d8266864312f419044cb8e9610320b8c171061512f615582248937180424d426784ce009a084c109020a01ca24ec46701210b6630e82d90561126e0db81bf104512562e582868103010c0408ca489230994206439b8b660e6a247c5cf050d121e078800088fb162451f44678b52169c14342db89fa02420e7c595050d0286050824e81df024417281cf0b55029616d80a501dd11962f985f9012111861928327036e3582226c44d1659117e2628555081d113607b80f115d510e625b81c0886f07445b644318dae043a216c3bb0ca110961a58b50883300ec20743f389860fca19dc33b18d504c6098840c882b130c207c4a509cd0fd6252884a87e71294274411183c204421f0c29717890f56094802687630174275437d85260a5c5d9434b85260a5c5eb417f89ee05fa1a0ccdd06fd0cee14f8b7a8643073c13a431197a20614587417182e2009a034c06900ca01ca069c4a311a5017e02f807b00ba034a187c5c705fe181a033c52d07aa1a3c1dd832080230044033430380220fca174c01105d10bc600882f081cf0044073430180220df2153c0110681026e008809a84cb00442be4217802215d20f2c0110b01073e008857e839300442dc41c580220a9a0ddc0111941034e0088748819f004426840b380223342049c0110c190246008862a80e700440e44055802207bc2f785f50a2613441434053879221f2028c3310906342200fc5e10411004e00a801e8023004402a81e500260a5c02880d3012607143128a6708521b0432d8053042e01be2a3875280a710c4039894c80a3189430d81c504060acc0dd832b102500be02081808023) (q (ReplayFast.packedGroup 6 0x2db2110cc45052e2daa10ac103044a342a109cb2501e6310a07dc0f101f62cfa102ccc50f65074617680f301f62c9a0bbcd19056a05dc23e41cb82b200020e2c62304e1069e317825281371a6404d41a5850a0d420d0c5ed065218ec30185930129065e0b2821483232ed4143821304e9047608e8bd3094a2f1a08ec4a709663202040cb91170604745688081198e2d5a08ec11d172606445b9411d9706047446b8b56823b2e440408ad116e62e0c0cb8b0901e2129408e4197970602045688b91094a2dcc1f686c10d721a9c3238391171a155407d826305d60b1c2c2419183222e4208ec11d103106460e88b8281031d4c5b9805904362d740c88b61049e08f40cb80811111065e5c8855506c22e320c8cb9104362d742628b73010236045c984a10a96135440487170e3e1c6c34486a70d2233345c282b50476081415e8260831f09ec003405b8356016a04eca3f013a0e5a088c1bf036e0692022c30506160c5c2324011853e1a640cb8191065202f40228011080e06840d381c506c601140888021086904461ed869902c60ca40a08191032e01a40ea8409104e063c30b8110831f1a641b0804502c60ca40a08191032e01a40ea8221035216fa088c1cb184a063c088422d96da0aba0eac1d5045a342c11283290d3206440cb806905e508b60ea80bd0d3207540c8819703760ca40a041d5823e34420e8c031046505be0aa86d7010a089c227816f061e17a20a5c227029505be04283dd06c603040b785f90be61a641748cdf060905be04281d5044e0f740898cff089e0bdc00d85130a320e2c1b181d116da05bc15b41d587ba113c17b8085096e0754112838b05f105560428d28800f001c14e8bbc800f314c1bc8b2b0dae342c62e815518b60dec574821b18362fbc2a584c507d6135c38b871b195a1a243488007045a333411d836a86f7314c1bc8b2b0dae31741bd8c5a86f3314c01b8c5b06fa2ba41bc83ed16f21b040ac865b090e306a1becc5b18a600dc3a98d810436306c62e8bef0a960faa1bccc5319c60de462e437b80620de660d82338a96128411984710e4d0dae62a82b518050d9627184e1181d0cee060833a86ab0f4c1cf43498b5e0d0a02dc05b068d09a6185806b060d06b60d680d704d10d1e3f082c5108908de11b846880f301e4007433b801e043a19bc03909e509061208d3f06150c8e13283f680cb1da4032821886430fdc2ad41d3840e074a18dc44b0bcd0c660f7806d004d0c460aa8311191212a464343118942128c645421d8c220872179c0bd02810bbe02c8349075908a63e0822911810bb657b8b4101e23112161c0cf04310a9e1ec836a85370d8c2ea819481c7038c6c1428d83e60f52077c31901dd09c630b832084a7116417642338062103a10ec8bf116a10f442041f9851a060413c40fd81fa0d1c3de83c71159054e44687c304b6230a0a6c21d0fbd028612980a1037e32ca017c153029a00bc0fc8d49051a09e40948233062e0bdc187863d054d08ce6a4883510de0a6c43841f99a2e05320a9c02f1a92101c146414d805e35242ae8110805f054c0a68ce3005e09e20a9c1f91a0207e4119814d017a114c17983290282054c409423383f234040fc814d08a6327c1798ce304f204a419d856d0a8609c411984d9044d05060a0813f004d0a7e08f824883f30534671827903f200be01782268537163417741f9829a338c13c80f5103e101c0bd81f9018e0c8c2908d1a83f30534671827905f60c6c094822706be13641f181878b1e022e16182c5011505360fc8355029a10320c1c1870305053614684b7194a006414d80f50a3617ec1fb8379029a10ca14dc31705ee0a7c31e829a83f30d5422780f50c0a0c5c14684b7194a10e428d81f9002a00641888327064a185c0d981b5036e357412882771a2a0cdc1a943558622175c23b4353891a19dc12d867a8683220c43a82bf0fed0cf602c824f07590cee1d68110863f0fdc20640d38b66034a146c28d063e0f845a6431f85220a3c5ab431b8abe0a4414a8bbe851b0a4c146829516f90c461888b73051e30aa188c291052e2d8a17dc361044d0bc61aa8535076d061e0c385c8853712441fb414785e2051c5e584a3179102d605a8bc6810b02140074011832e004214cc29b0531061e0c3818916090a7e18b829f08920bca08ec00b02390be621b836281c303841284025867a108c012403f807e16342c742e385c60242032c06507790bde30c85c085e7185c24c40ed81da14a2177c2fb05dd0b8e067853a84e309c440f858305c50bc60a384b1094e3222177cbc511ae318216dccbf07550a7646b8c52850b1b241044281806e2c3a076c285050102de05b80ed17ae0a745a842898a1a0a22167cd7d1a5d0a6e22680f701f62b1a14ccb1d184603cc56f42898ff60aec4054195832a08942f4419587b618fc11282350329087641c82bf106d004609f81910022009a0e7c4ab083633ea0e4c593039d06562b785be82e301b40d44111993a04446154149917a05243e0416f88ce0aca0a6c1b30649052e22a8b6c82930f14458412f80320fda096c27f1745044614a8ba4821706e41db40f589260bba076c29b053102de19d8bbe8117022c40e403f807e02dc3ec83c711e502de1e183c90fa502d6642828918a1018e1aa806281171e9c1e2881a810f15245b8407b8c26) (ReplayFast.packedGroup 6 0x5162ef8d7f188504be0428d208257085402a412186c610b43b4411381d6162a084cb6b052e13ac13e8c450842305a07dc8090f461fe40f3880681df1a5409740eb852a063a073c15b055903760078362819f312c2d98c46819b0d64267822c815f01ac28740a9803a05c204ac0fb0425017602e80cd0af60b5c0f98095015e02a408440af8bee033402e8095104202bc06e82ab0b42087c2f440af8bee17fc02e85f10bfa03342ca857b03e606e416080850226188c10382b3019e0ce204ac05d0bfe17f41ee839e80bb15ec2fe80af003217fc02e839d019a17dc2f881f301ce12e402b81fd01d60254416857b05ae17dc2f881f3038a067c130822481cf17f402e80af0812012c1b085fd00ba13ba066c6db05fe204a057c5ff00ba0e742bd82d70bee17c41aa80af0db609d40d682d5004211e41bf848b01dd02be02e85ff073e0d841ce80af0402088c284405d80ba17fc2ca81a080bb01742ca857b00fe047c13a80b90bfe17dc2f881f3072a0834066849d0a820d8a066c1f3033e127c1b140af8bee17c40f980cf055602ba02ec5950af601fc090811f04ea02e417f82d5104202ac16b81f3070a017406e82cb0372033410f847503c6039a066c2e710da1eb443180cd10c9048603f857b023e09da08dc8d7176103ae0dc83750939039602a821e8007000c21540dd8bee17c404840af833e072203fcd010a1d003614683a2800b086c5d64003800a00345238003000a02bc006c00d06b607c2006c07f06b6076c001800d036101fe002807f000a0d841af80e480ff24d41ad81dc8007000c410807e815f26fc6638a74801b129401883430d821a1c1154005800a02bc006800301ba0e1454140dd800a02bc52a800d000603741c88aac81bb117422d84ab0cce0dc4658823e815f0fec03f400d83e2000c006808503b612941f786c30d6e233c693829e801b07c40ee803104e21b1c36186cf0d6e000c22e8459068611b42558369053a059a002c00d0dd21b1400283ef14b900360028655015e263a002c45d08b2116c06e83e907ce001400640dd88ba116c37486490d8a1af41a6834f08d603aa006c00d08de13241a7400384f6000a057c40900fd000e03f811b0006102c08d800301ba01fc22c845b1a8e059c057846319c6100c0d88145119e1adc37383e70ad2341a057c1d901ba046c00180af00fe116422b818908861bfc35e88cf1ace06c208dc07f023605141ff80af01ba00dc22c845703b2061422186ff0821046e05780dd0caa1bac32486cf0dfa1af419f816708b2115c32f815f070e195c0ec40dd84f607c2057c07f015e10244a740af92e603744b180af12bd03761ad816c815f075c214407f82420af40578031055e0b2406e807f02ca0e1408d8ab702562a1a08dc11b095e0d0c35e86ff02ca116422b817d0882178c2ac8a4081bb048415e80af006201fc08d80dd056a0d6c0b2811b14e205f453c40dd82ca046c4cf817d134d02be090807f01ba059408d824d12be298452c80af070a292a126c24d0592048403f816505c62adc174899f03aa274401e82c685d305940908ab700fe00ec163c12b058d0b8e0b2811b05c600ec0be894706c201fa171c2c9049a01fc17182e903aa0d8449042e980fe0d8449242e380fe059408d803d02fa0d844a3424d823612bc09080dd02ca25dc4b7824d0d050b2603f845d08ae0f5c45642c7870a2a1a0bec4af02f90ad61388cd519810abe08d84af01ba05944bb896f02fb0d24341412b9a96199a090c07f01ba059408d838f070225dc4af89670cce1b4465886490d6e33044a786a1080101fe0f8807f023605940b384a901ba05b409081b1007a04aa090c07f01ba05b40b28167023604840ee8031095204ae0958342824303740b6807f023605940b3812100063304095c6b71962199c1c4815e824303740b6808503a901fe08d816502ce12a406e816d03b207c41978683028a1bec37f8cb10d7a199c1a188cf1982057c01881b10006027c0ee81ed03aa04ac03f800e81bb059408d80dd02ce04840ec85df056a07c2090c0dd023605940b3812107f20512090c1f1006e19f206ec16502420d6c1b08a61148e297449880dd141904860be835b023600dc0b28121055e29e2090c4af024200dc67d86b70d7a1b0c37f83ef14d20e043418a7082fb0d6c01b816506c229d455e894319f6335413841658236059415e827b095e05b4090815f070e07640be81da857b07c408d845b06b60d8452e8a471262128c1cd423f8d6e03ac1a7417d88b2115c11f86c10d7a1a1c37f8443030a000c671817d03610ad622c84570b6208fa157c3e503af33541f74165823605941c8838b03ae057c0f882c919621adc66088cf0006338c0d8429f83620754001429d8716057a0b2c3910a42117422c838b077622ac0b283931a7d0a160bc8d348237046c13dc45d08ae0f4c456427188ba116c19a425180b209441d64261893a098426684fb058209b42474265810216cc5b742638d320c8a130c69905c5094e34c8300833f1a640cf423d8d32119211dc6990921071634c81c482131a6408440698d3201a2119c69905d1039e34c80e6842f1a6413242158d32085a0f2c69903c906ee34c81ba81271a6404940918d320242039c69900e5062e34c818b04c9015634c8054820b033c1124103842a040c082836301b6)))) (q (q (ReplayFast.packedGroup 6 0x8d4033800d002e008c11c826d01060332011c00f00460652006c00d0042029c070402980260f6c2888515065200a4032800f032a0a6c02584d300da21cc29782870196008407080a700cd019601480130067003c07840298496004e1ed82070a7a0d8c009806500520e2c019806b00de2d945b3841516dd01be0378293175101be037841505262eba037c293174d01ae02c8d590a1d019604e88d7179a2f4c20c8b5080530f6c2bb8363001e087c03e82070026144428b85150652019431f832b04aa0f34037809b079606cc0da826900c204cc01482ac80cb081c0458148802b089c03c801507b60e1c0338362802b089c03c822507b6144428b8515040e0ca46528363002a134c143806b014a09541e68065176a09a2052c30d026e03da035c515044a0f6c113836309a6329400a8079072e01ac1b9835880d7089c1ed807900d6338c0d58111075214546528017072e0d8c112815701061da468e8207014a01cc05781e281070ed41bb8387065214b41ed85110a2a0654269828700da145c24f80cb01ce06f40da82a90186020c14d83a501661854168824281670e1c28885150652065426982870a2e08ec07580b300920c1c13c40838a2214541038329032a134c143806d01960e1c07381b5037a030c28b8d5904ae037404140e78a221454194819509a60a1c03680e7055a15ec136840d032e0b34113830280cf0f6c1cb85110a2a081c194819509a60a1c036851708a20d641d3842d054e019c6ac81bf0107020c184802501ef0a6429240f187b60e2c03c814b0329038e2c980f4813b142407b81070436038c6418c81003603c43e084db1ace02743d140f181c6320c02e850901ee041c10d8aed096e03c46848b30820f041c28480e31906089c085c0850025041e5e3829316fd03fe3fc80ff0f4503de28480e305ea320a071c50500ba32042b080d481bf312414b8b6e81bb148425e40938126092206bc07f0b3a047c1b340b5875e093a054c5c502e9028e33d86770792053a04fc09f07a10276576815916fd026e6ac8d2b0839020e5da84dc80df0f6c31f828280cb01b431f856504b234ac066841c80b7120c24984f50215010630b806e807b00f41b080410b6a153c2a48c488083324406a805c807b322c2bc803d17c201046258c95010a07545a380370ae203dc1f5820504362fe2020c03d17c202040978bf906c2322c64a8c930076117c625403d91ae322a00dc03d040e016c3208155071602141ee801b013a048411182b68037006c103805b0912055405d80bf072602141ee8363021a019431182b30562010418c828d026101961ee808502aa0e2c1b1835d16da02141128508807b02141ee8363040e167401e405b803605ba01ec60519bd006e1ee805b0bfa006c2f785f5010a144c01e836280b7081c25a400986c6004c00484f506c6003c1c3838b0a3612dc302809b00fa020c19483bd036e05ac0e183e309b2162410f806501460eb4186805a81470cac30b81310561026e00484f50a3612dc02c806080130ca407183b9076e06fc0db80df0c46186401780a9014600241c98169045d00261dc81c3036e00241cb809b081a343c00340a9876e00bc1dc80df038606dc0df82f10b1202a430080b501360e5a05ac6011a5a188c2068d0f01ba0ac40f2821e8153180424d83d1072d001e00382950271028e25b8252813b181407a84b70b56094a04bc44703e9024e060801080f31b5c6624071807204d2022c5f50255010600a80a8807303640e9402983de0642009c0411afe003c03e835f06c2004c1fe83290812101c0a0813f002200a416d807f07c60e5c04e80a3008a025c0578187005e03d401c404580fe02bc01780f504a200e617e817a805302240a3817907c601e40ae80b5015e03f2009c04107fa003c0a1840900260d840388181080e0494093835f02c635fc01481b705ea00e41d28425102500e6038816300260ca4017810700b2044c01c823d0be617e424b826f0b120b0a01cc30b01ae0872014c3fd1afe0a341948027012600a42038409024e078c01c804500b2041a022c397077a09bc307861d01ae011201cc255005d00a603f81990336077c1cb81770b4a14c40578039005104e613f82971695001e040827d000d03ae10a813880f303ac03c8b14825b113c0d740a1860e01fc182403999c6028430280f5075a142400d803905ba04b201ccce3007210240fc412d85de0b7c40f82788143144c671807f075a142402c803900360604050820f039209e2083c0eb025a2eca03cc27f161500f611981c8807314240248041044d00d601c803d006a2cc201cc281178d00ce19b8039161a00cc5a7401d803a00540838079032606ea069c0d30f6d04d62a888088213167440940d98a12016406c828881a7223c12e8898819306ac0c18346812f338c18a405d812e0c5402e8c40812f025c5b580d3182e03241458c448193025c5b580d3062a12e402181ff0192056a069c09716d604d418a4097812e3104069831480bb05145b5815f052e0a3c6228c2300ba04220a2cae1185a0fb435c86470d7a1cb404b80490b661cfc0a28407187d034e61684a5052e2dac04281d5164200dc1a186b90c8e034c5f281658436131a0adc15b17c9057e13e8c1682b731041018225182e0a84616801f06be30d209ac1350442108402e828f1845) (ReplayFast.packedGroup 6 0xb400486c10cb61f5c0008c39052e312c1ad882101290036007800d00232ec41498b70801b30c45b88c4709ce086c5f4835f1872003434686bf00110036262803b04120d0c35c8647057614da004cc3116e200ec62384e70685001e0088009000e1424006822702160182006c00d01c60392008c0070a26146400680590012142410f8045005e17e42f98027051100262848007001a00240038509001a00bc3008ce30bf2004402c823b0be6024425b8057020a00942d54011800e0034014805d071a12dc284802f0bf217cc671840d06c208940828ca5003200541fb821707a613ec008818a802b001c1f88513002900a667186d70a12001c1e08029001a00bc300840d0bf20e5c00383c1096e0034010804b00ae32941b180190766098a014c00d0013038c02a82f4800f002400685b5000e0134162805e800f001c2848011831a0a22003c00d096a14240e0843904be00bc008810b000d004600680f505aa05fc3f580c704e5002600684b50022002421c8061001a142400880090382042c12f40118022003436b84b500c1002600684b501ea1424017800900ba0e0c1c682fb096e338c65285fb01de1032004c00d096a03d428483c1009e00fc1d08009049612dc671851b0052137c029806700d232c435b83e5052e2d92034c59f06da023c58d4067852e2da2027cc3317fe2c9c04686c10cb61a1c0fb8bb3096e338c02b808115ca07440e540098012013c278406586be0d842c4405b8c26016c5b7406381da02dc094809280bf07ec00e405b810e0172028c11b1861002e0058352809f0ca402d403f801600fa004c00b00110136005822880970ca40964047801603ea021c00b022d004600580108073002c0ea402f801600ba014c32900c5009e194849c804b0ca424b4021801603f200fc00b0a3d007600587a28037002c3e0401586520a1a005c00b002a007c08a40158202143a005c3dd010a043c1ee80850bd233a400a800b01b60d8c2ea8357068a078400d80bb017e081c2da801d0ebe1fdc3ef87f3004e025c31a805f0fea1fc41678332803b0f7404285e919d2005400580db06c617541ab81e1017602fc010801d0eca009c02f814c80430f7404285e919d2002c06d83630baa0d5c0f080bb017e1dcc013805f06810076005808507ba0d8c1a2801b040e16d431a809710de219c43480771afa0cca005c00b040e168a00ac3dd0675004e6848485003e011c0ea8821002601fc062811f01520c82009cd0b002a086c68484830dae01e40238821003e004c00e803d0cb202d40a9858d0451007600a801300b2342c10d8079008e007c19e83ad102600cc0a882a28027004c02e83610029004e00a801d1a16086c02381ed0042009405e80270026204a012c3c10dae005401081a31042007c685821b00f2011c01e8ca9007e185c2ab81a9014500861e08d0b0436342424286d700f2011c410801f061a0314169830b007a00fc33486230c32187c2b78172802b34242428d0b0dae007c023819303aa01e44108021004a0054062811f013e0b4c0448039071e017422380df0622010c2a4802916ca2b34132898707ea1f6c4838905121612fc26080f9034d00a62a4829718662b945118bff06ca0cb4214803102b207a40e786b709ca00a4026813b0fd20584412404396e20a5c625403984820c7a00ac0bd104207b400f804703aa342c0d18225032606740348027007207b400f80471a16008411281930142204c10582a504d6014400a82e4804b089401281a3017a00e41d6807104160ae4069403985fa32a430b828909960e8a012c0590b6a02ac0628347079e107c0a9843f04520b1407f40219a1212142408d0b0dae007c0238193104201fc06282d3004201fc04c80b9044a0e3c09e8d23079e086401284690552078c03940258c7a035c1894021803e01fc04f86d70b0d007e032810900ca16741ee8085021e011c03281ed1a12342c11280a10906082c10885c70662099a005c04f003600e41ee809d008603a40258159006201ec6b3831110321c3400586c10cc600840bc80c10162007a010c02100360f74021804b0072056403d80650202021469a810f0826017418d80d905c20092032c08507ba043c04283dd0182040c66d830c8043167403f803907ba010c042850900960564032801b00f635946888d3509060084093823719ce159c4094065803600e4025815907ba010c03d8d670bd500e61ee805d010a0f742848039021e091c081804f810a089c284404b87ba021400d804308760172021c2070b69008e1ed80228067109c6524029809e0464321401f9662007c58784b3006a193200fc01f004700342b0401f80ba007c0878b3d01aa2cfc01182290a16359c0f584050191008e284801f044a082c144401f8086007c40582010a15007e00f8407003e00a4011401f804600cc5988b05057e0564565812f162e2cf400f804a80672cf40198b3100ca04bc58b84c50a6e1c5c344835f166e0ae41044065967a2c3c5988035094a00cc6278b31167a1a04323869b00970d7c59b4033959600cc5878159160a0a542048b4080672b2c0ac8b05080e00a6671839e80472c3c46b8b30802f10545e6401585b20c1a009c4e902a100360068d49001a360400a400d8026092c28885150652004c007819509a60a1c1ed829b0a5e21cc03680330052)) (q (ReplayFast.packedGroup 4 0xc942308327036a0104005400180260d841af800100b2143c1928633001100060078005000e00041af8c3704362f9c0048003074201940d282bf0019004e00281cd06c2001c0088013073e0054203829700b5001e6c08004800300040084005800e00141b0801111ae008404e40058022003c1af83610046027400c8bcd006a047400f8b99000a001c00b40238046001c00040238046001c5ee402386c22f4c2a78bae804312ec61780018aaa000200bc09d11ae12b400b8bd2803f2f4c261847b06861adc34480d0803302741af8019179a2f4c02e8415000e176200cc03115a6006420485ac80330d2c00c83fd179d00660038bd70ad60d7c5ea8bd3179a027419684c306de1adc031812300862e7a005c02300150056011803c8023008c2da400d8046011a004c0230041000e011801e80031524618811b0002000c5718165000200e45928c31006e2fa462380090159000e00180010013102406740038002014401c8b25005601246238a211862139c1f686b70d7a1ae4656872d0c8e0c7423d869b05d62fa42388473098212fc61c806d0012312c0088c19051a00340448bfd0b2218b400a80f3048a000c2de8230802b0a140e34011801209fc625400d8012312c0008051009200cc1488c28801301446b3800180222dc40068ae302b2) (q (ReplayFast.packedGroup 1 0xc00880010a7e201a001c289018e000a000c0750e160002001c88b058a1fe2000c25b0a461a7438c8203044a0d8400780050436004c000805d0a1e) (ReplayFast.packedGroup 0 0x801d058a006a000c5090a1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19356 : (runProg 6 (evenMask 217) (s19356,get4 s19356 0) p19356).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h26 h28 h86 h88 h90 h100 h102 h106 h108 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19356 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z6335,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u106 Z2169 106),Z7412,(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3223⟩,⟨⟨(R u100 Z180 100),(R (R Z5307 u20 20) u112 112),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u26 Z1293 26),Z6603,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2525 113),(R (R Z7751 u98 98) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3489⟩,⟨⟨Z378,(R (R Z5859 u107 107) u112 112),Z378,Z378⟩,⟨Z1536,(R Z6887 u88 88),Z1536,Z1536⟩,(R u113 Z2745 113),Z3756⟩,⟨⟨Z686,Z6108,Z686,Z686⟩,⟨(R u102 Z1952 102),(R Z7135 u98 98),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u113 Z2955 113),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5011 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1019 u88 88) u116 116),(R Z6393 u88 88),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2304,(R Z7514 u88 88),Z2304,Z2304⟩,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1343 28),Z6647,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u49 Z2542 49),Z3545⟩,⟨⟨(R u1 Z424 1),Z5959,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u28 Z1617 28),(R Z6952 u88 88),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u63 Z2814 63),Z3808⟩,⟨⟨Z714,Z6156,Z714,Z714⟩,⟨Z1977,(R Z7199 u116 116),Z1977,Z1977⟩,(R u63 Z3035 63),(R (R Z4714 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1142,Z6527,Z1142,Z1142⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7549 u88 88) u116 116),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u102 Z288 102),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R Z6707 u116 116),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,(R u49 Z2596 49),Z3641⟩,⟨⟨(R u106 Z503 106),Z6016,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1736 u36 36) u42 42),Z7021,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2862,Z3866⟩,⟨⟨(R u79 Z750 79),Z6200,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2030,(R Z7245 u116 116),Z2030,Z2030⟩,(R u63 Z3138 63),(R (R (R Z4797 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5195 u20 20) u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z6563 u98 98),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7696 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3378⟩,⟨⟨(R u79 Z343 79),(R Z5747 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1496,(R Z6799 u88 88),Z1496,Z1496⟩,(R u49 Z2706 49),Z3691⟩,⟨⟨(R u15 Z622 15),(R Z6064 u98 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z7081,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R (R Z2908 u88 88) u116 116),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z792 79),(R Z6240 u88 88),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2083,Z7292,Z2083,Z2083⟩,Z3195,(R (R (R Z4905 u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u20 20),Z6348,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z7446 u98 98),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,Z3227⟩,⟨⟨Z194,(R (R Z5324 u22 22) u86 86),Z194,Z194⟩,⟨(R u26 Z1297 26),Z6616,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2529 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3498⟩,⟨⟨Z394,(R Z5870 u112 112),Z394,Z394⟩,⟨(R Z1550 u86 86),Z6900,(R Z1550 u86 86),(R Z1550 u86 86)⟩,Z2764,Z3761⟩,⟨⟨Z691,(R Z6116 u88 88),Z691,Z691⟩,⟨(R u102 Z1959 102),(R Z7155 u116 116),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u26 Z2972 26),(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5050 u76 76),Z35,Z35⟩,⟨Z1023,Z6408,Z1023,Z1023⟩,⟨Z2318,(R Z7520 u88 88),Z2318,Z2318⟩,(R u127 Z3261 127)⟩,⟨⟨Z244,(R (R Z5372 u22 22) u86 86),Z244,Z244⟩,⟨Z1381,(R Z6663 u116 116),Z1381,Z1381⟩,(R u49 Z2546 49),Z3589⟩,⟨⟨(R u65 Z440 65),Z5968,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1656 u88 88),(R Z6968 u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u127 Z2834 127),Z3816⟩,⟨⟨Z721,Z6164,Z721,Z721⟩,⟨Z1989,(R Z7206 u88 88),Z1989,Z1989⟩,(R u127 Z3062 127),(R (R Z4749 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5100 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1171,(R Z6536 u98 98),Z1171,Z1171⟩,⟨(R u106 Z2380 106),(R (R Z7565 u88 88) u116 116),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3324⟩,⟨⟨(R u15 Z302 15),(R Z5452 u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1447,(R Z6721 u98 98),Z1447,Z1447⟩,(R u49 Z2610 49),Z3649⟩,⟨⟨(R u15 Z519 15),Z6024,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1783,(R Z7039 u88 88),Z1783,Z1783⟩,Z2871,Z3875⟩,⟨⟨(R u79 Z757 79),Z6207,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2050,(R (R Z7254 u98 98) u116 116),Z2050,Z2050⟩,(R u127 Z3162 127),(R Z4847 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5203 u20 20) u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1241 26),Z6571,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R Z2479 u44 44),Z7716,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3395⟩,⟨⟨Z353,(R (R Z5824 u107 107) u112 112),Z353,Z353⟩,⟨(R u26 Z1501 26),Z6817,(R u26 Z1501 26),(R u26 Z1501 26)⟩,(R u49 Z2717 49),Z3699⟩,⟨⟨(R u79 Z645 79),Z6075,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1892 u38 38),(R Z7087 u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z2912,(R Z4181 u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6260,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2105 u42 42),(R Z7318 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3200,(R Z4918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4964 u76 76) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,(R Z6367 u88 88),Z951,Z951⟩,⟨Z2204,Z7472,Z2204,Z2204⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z206 1),(R (R Z5344 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u28 (R u26 Z1301 26) 28),Z6628,(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨(R u113 Z2533 113),(R Z7831 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3517⟩,⟨⟨(R Z403 u88 88),(R Z5914 u98 98),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6914 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u102 Z2782 102),Z3769⟩,⟨⟨Z702,(R Z6132 u98 98),Z702,Z702⟩,⟨(R u102 Z1966 102),(R Z7171 u116 116),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R Z2986 u42 42),(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5054 u76 76) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R Z6440 u116 116),Z1049,Z1049⟩,⟨Z2344,(R (R Z7529 u88 88) u98 98),Z2344,Z2344⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z269 u38 38),(R (R (R Z5395 u22 22) u86 86) u124 124),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1390 u92 92),Z6671,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u49 Z2550 49),Z3614⟩,⟨⟨(R u65 Z452 65),(R Z5991 u98 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6994 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2846 127),Z3829⟩,⟨⟨(R u15 Z741 15),Z6176,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2006,(R Z7213 u88 88),Z2006,Z2006⟩,Z3082,(R (R Z4780 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5137,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1179 u88 88),(R Z6543 u98 98),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7590 u98 98),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3328⟩,⟨⟨(R u15 Z318 15),(R Z5596 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1470,Z6747,Z1470,Z1470⟩,(R u113 Z2635 113),Z3666⟩,⟨⟨(R u79 Z550 79),Z6032,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),Z7046,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2876,Z3884⟩,⟨⟨(R u15 Z762 15),Z6219,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2055 u36 36),Z7274,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 Z3166 127),(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z5207 u20 20) u22 22) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),Z6587,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2514 49),(R Z7731 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨Z365,(R (R Z5833 u112 112) u124 124),Z365,Z365⟩,⟨(R u26 Z1507 26),(R Z6846 u98 98),(R u26 Z1507 26),(R u26 Z1507 26)⟩,(R u113 Z2727 113),Z3716⟩,⟨⟨(R u79 Z656 79),Z6088,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1897,(R Z7093 u88 88),Z1897,Z1897⟩,(R u49 Z2929 49),(R Z4206 u20 20)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6280,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2115 106),Z7352,(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3210,(R (R Z4924 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5000 u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z6379 u88 88),Z969,Z969⟩,⟨Z2300,(R Z7499 u88 88),Z2300,Z2300⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5349 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1305 26),Z6640,(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R u113 Z2537 113),Z3538⟩,⟨⟨(R u1 Z408 1),Z5938,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6929 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u102 Z2796 102),Z3794⟩,⟨⟨Z709,Z6143,Z709,Z709⟩,⟨(R u102 (R Z1973 u98 98) 102),Z7181,(R u102 (R Z1973 u98 98) 102),(R u102 (R Z1973 u98 98) 102)⟩,Z3018,Z4637⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5071 u20 20) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1074 u86 86),Z6500,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2351,(R Z7537 u88 88),Z2351,Z2351⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5411 u22 22) u86 86),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z6696,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,(R u113 Z2576 113),Z3633⟩,⟨⟨(R u26 Z465 26),Z5999,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7006 u116 116),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2852 127),Z3854⟩,⟨⟨(R u79 Z745 79),Z6192,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2025,Z7223,Z2025,Z2025⟩,(R u63 Z3126 63),(R (R Z4788 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5185 u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1191,(R Z6555 u98 98),Z1191,Z1191⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7630 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨(R u79 Z334 79),Z5662,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1480,(R Z6783 u98 98),Z1480,Z1480⟩,(R (R Z2671 u20 20) u36 36),Z3686⟩,⟨⟨(R u28 Z579 28),(R Z6047 u88 88),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R Z1817 u107 107),(R Z7054 u88 88),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2883,Z4018⟩,⟨⟨(R u15 Z767 15),Z6228,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z2062 100),(R Z7287 u116 116),(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z3189,(R Z4900 u112 112)⟩⟩,⟨⟨⟨Z173,(R (R Z5256 u20 20) u124 124),Z173,Z173⟩,⟨(R u28 (R u26 Z1289 26) 28),Z6595,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨(R u49 Z2518 49),(R Z7739 u98 98),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3464⟩,⟨⟨Z371,(R (R Z5853 u107 107) u112 112),Z371,Z371⟩,⟨Z1516,(R Z6881 u116 116),Z1516,Z1516⟩,(R u113 Z2738 113),Z3739⟩,⟨⟨Z671,Z6096,Z671,Z671⟩,⟨(R u102 Z1905 102),Z7106,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2946 113),(R (R Z4262 u22 22) u86 86)⟩,⟨⟨Z906,(R Z6311 u98 98),Z906,Z906⟩,⟨(R u108 (R u106 Z2163 106) 108),Z7397,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,Z3218,(R (R (R Z4937 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z4946 u22 22) u76 76) u86 86) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z6336,Z917,Z917⟩,⟨(R u106 Z2172 106),Z7422,(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3224⟩,⟨⟨(R u100 Z183 100),(R (R (R Z5308 u20 20) u112 112) u124 124),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u26 Z1294 26),Z6607,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2526 113),(R Z7752 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3491⟩,⟨⟨Z380,(R Z5863 u112 112),Z380,Z380⟩,⟨Z1542,(R Z6891 u98 98),Z1542,Z1542⟩,Z2750,Z3758⟩,⟨⟨Z688,Z6111,Z688,Z688⟩,⟨(R u102 Z1953 102),(R Z7136 u98 98),(R u102 Z1953 102),(R u102 Z1953 102)⟩,(R u113 Z2956 113),(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5047 u76 76) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z6397 u88 88),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2313,(R Z7515 u88 88),Z2313,Z2313⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z233 65),(R (R Z5362 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1350 28),Z6651,(R u28 Z1350 28),(R u28 Z1350 28)⟩,(R u49 Z2543 49),Z3546⟩,⟨⟨(R u1 Z426 1),Z5960,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1630,(R Z6955 u88 88),Z1630,Z1630⟩,(R u63 Z2815 63),Z3810⟩,⟨⟨Z717,(R Z6159 u116 116),Z717,Z717⟩,⟨Z1978,(R Z7202 u88 88),Z1978,Z1978⟩,(R u63 Z3036 63),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5085 u22 22) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1153,Z6528,Z1153,Z1153⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7550 u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3317⟩,⟨⟨(R u102 Z291 102),(R (R Z5416 u22 22) u86 86),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R Z6708 u116 116),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,(R u49 Z2597 49),Z3642⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z6019 u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7034 u116 116),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2863,Z3868⟩,⟨⟨(R u79 Z751 79),Z6203,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,Z7246,Z2038,Z2038⟩,(R u63 Z3140 63),(R (R Z4798 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5197 u20 20) u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z6564 u98 98),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2468,(R Z7709 u116 116),Z2468,Z2468⟩,Z3380⟩,⟨⟨(R u79 Z344 79),(R Z5750 u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,(R Z6804 u88 88),Z1497,Z1497⟩,(R u49 Z2707 49),Z3692⟩,⟨⟨(R u15 Z630 15),Z6067,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u116 116),(R Z7084 u88 88),(R (R u100 (R Z1867 u98 98) 100) u116 116),(R (R u100 (R Z1867 u98 98) 100) u116 116)⟩,(R Z2909 u88 88),(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z6244,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2095,(R Z7309 u88 88),Z2095,Z2095⟩,Z3196,(R Z4910 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z948,(R Z6359 u88 88),Z948,Z948⟩,⟨(R u106 Z2181 106),(R (R Z7450 u98 98) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3228⟩,⟨⟨(R u1 Z199 1),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1298 26),(R Z6619 u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2530 113),(R Z7768 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3500⟩,⟨⟨(R Z400 u88 88),(R Z5872 u124 124),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6904,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R Z2774 u38 38),Z3762⟩,⟨⟨Z694,Z6120,Z694,Z694⟩,⟨(R u102 Z1960 102),Z7156,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2976,(R (R (R Z4307 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5051 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,(R Z6412 u98 98),Z1037,Z1037⟩,⟨Z2319,(R Z7521 u88 88),Z2319,Z2319⟩,(R u127 Z3263 127)⟩,⟨⟨Z247,(R (R Z5392 u22 22) u86 86),Z247,Z247⟩,⟨Z1382,(R Z6664 u116 116),Z1382,Z1382⟩,(R u49 Z2547 49),Z3591⟩,⟨⟨(R u65 Z441 65),(R Z5975 u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6970,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u127 Z2837 127),Z3817⟩,⟨⟨Z722,Z6167,Z722,Z722⟩,⟨Z1990,(R Z7207 u88 88),Z1990,Z1990⟩,(R (R Z3068 u107 107) u124 124),(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z5125 u124 124),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1174,(R Z6539 u98 98),Z1174,Z1174⟩,⟨(R u102 Z2382 102),(R Z7566 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3325⟩,⟨⟨(R u15 Z308 15),(R Z5460 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,Z6724,Z1464,Z1464⟩,(R u113 Z2632 113),Z3661⟩,⟨⟨(R u15 Z525 15),Z6027,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1785,Z7040,Z1785,Z1785⟩,Z2872,Z3880⟩,⟨⟨Z758,Z6208,Z758,Z758⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7256 u98 98),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3163 127),(R Z4855 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5204 u20 20) u22 22) u86 86) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,Z6572,Z1273,Z1273⟩,⟨(R u49 Z2509 49),Z7717,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3397⟩,⟨⟨Z354,(R Z5828 u112 112),Z354,Z354⟩,⟨Z1503,Z6832,Z1503,Z1503⟩,(R u49 Z2718 49),Z3701⟩,⟨⟨(R u79 Z646 79),Z6079,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1893 u38 38),(R Z7088 u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u49 Z2920 49),(R Z4183 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6264,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u42 42),(R Z7319 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3201,(R (R Z4919 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4980 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z952,(R Z6368 u88 88),Z952,Z952⟩,⟨(R Z2212 u44 44),(R Z7486 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z5346 u22 22) u86 86) u107 107),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z6631,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R u113 Z2534 113),Z7832,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3521⟩,⟨⟨(R Z404 u88 88),Z5918,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6915,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u102 Z2787 102),Z3773⟩,⟨⟨Z705,Z6136,Z705,Z705⟩,⟨(R u102 Z1970 102),Z7172,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u106 Z2997 106),(R Z4505 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5056 u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1063,Z6447,Z1063,Z1063⟩,⟨Z2345,(R (R Z7530 u88 88) u98 98),Z2345,Z2345⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R (R Z5406 u22 22) u86 86) u107 107) u124 124),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1392 u92 92),Z6672,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2551 49),Z3618⟩,⟨⟨Z455,(R Z5992 u98 98),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6998 u98 98) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2847 127),Z3830⟩,⟨⟨(R u79 Z742 79),(R Z6179 u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2015,(R Z7214 u88 88),Z2015,Z2015⟩,(R u28 Z3086 28),(R Z4781 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5146 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1180 u88 88),(R Z6544 u98 98),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2394 102),(R Z7596 u98 98),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3351⟩,⟨⟨(R u15 Z320 15),(R Z5606 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1471,Z6757,Z1471,Z1471⟩,(R u113 Z2636 113),Z3668⟩,⟨⟨(R u79 Z555 79),Z6035,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1789 u36 36),(R Z7050 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2877,Z3885⟩,⟨⟨(R u15 Z763 15),Z6220,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 (R u100 Z2057 100) 102),(R Z7275 u116 116),(R u102 (R u100 Z2057 100) 102),(R u102 (R u100 Z2057 100) 102)⟩,Z3177,Z4882⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5236 u20 20),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),Z6588,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2515 49),Z7732,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨Z366,(R Z5834 u112 112),Z366,Z366⟩,⟨Z1510,(R Z6866 u116 116),Z1510,Z1510⟩,(R u113 Z2731 113),Z3719⟩,⟨⟨(R u79 Z658 79),(R Z6091 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),(R Z7094 u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u49 Z2932 49),(R (R Z4238 u20 20) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6284 u116 116),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2116 106),(R Z7355 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3212,(R (R (R Z4931 u20 20) u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5004 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R Z6380 u88 88),Z999,Z999⟩,⟨Z2301,(R Z7500 u88 88),Z2301,Z2301⟩,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1306 26),(R Z6643 u116 116),(R u26 Z1306 26),(R u26 Z1306 26)⟩,(R u113 Z2538 113),Z3540⟩,⟨⟨(R u1 Z414 1),(R Z5942 u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6932 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2801 u86 86),Z3795⟩,⟨⟨Z710,Z6144,Z710,Z710⟩,⟨(R u102 Z1974 102),(R Z7188 u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u63 Z3019 63),Z4638⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5075 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,Z6507,Z1129,Z1129⟩,⟨Z2352,(R Z7538 u88 88),Z2352,Z2352⟩,(R u127 Z3292 127)⟩,⟨⟨(R u102 Z277 102),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u28 (R u26 Z1398 26) 28),Z6700,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,(R (R Z2593 u98 98) u116 116),Z3635⟩,⟨⟨(R u26 Z471 26),Z6000,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z7018,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,Z2855,Z3858⟩,⟨⟨(R u79 Z746 79),(R Z6195 u98 98),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2027,(R Z7224 u116 116),Z2027,Z2027⟩,(R u63 Z3127 63),(R (R Z4791 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5187 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1192,(R Z6556 u98 98),Z1192,Z1192⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7631 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359⟩,⟨⟨(R u79 Z335 79),(R Z5685 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1481,(R Z6790 u116 116),Z1481,Z1481⟩,(R (R Z2672 u20 20) u36 36),Z3688⟩,⟨⟨Z618,Z6052,Z618,Z618⟩,⟨(R u108 (R u100 Z1849 100) 108),Z7057,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,Z2884,(R Z4034 u112 112)⟩,⟨⟨(R u15 Z768 15),Z6231,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R u100 Z2068 100) 102),Z7289,(R u102 (R u100 Z2068 100) 102),(R u102 (R u100 Z2068 100) 102)⟩,Z3191,(R Z4901 u124 124)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z5266 u20 20) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u28 (R u26 Z1290 26) 28),Z6596,(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨(R u49 Z2520 49),(R (R Z7745 u98 98) u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3465⟩,⟨⟨Z372,(R Z5854 u107 107),Z372,Z372⟩,⟨(R u26 Z1519 26),(R Z6882 u116 116),(R u26 Z1519 26),(R u26 Z1519 26)⟩,(R u113 Z2739 113),Z3742⟩,⟨⟨Z678,Z6099,Z678,Z678⟩,⟨(R u102 Z1906 102),Z7121,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2947 113),(R (R Z4266 u22 22) u86 86)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z6312 u98 98),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z7400 u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,Z3220,(R (R (R Z4939 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z939 u20 20),(R Z6340 u116 116),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z7443,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,Z3225⟩,⟨⟨(R u100 Z186 100),(R (R Z5316 u22 22) u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u26 Z1295 26),Z6608,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2527 113),(R Z7753 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3495⟩,⟨⟨Z383,(R Z5866 u124 124),Z383,Z383⟩,⟨(R (R Z1547 u86 86) u90 90),Z6894,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,Z2753,Z3759⟩,⟨⟨Z689,Z6112,Z689,Z689⟩,⟨(R u102 Z1954 102),Z7151,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u113 Z2958 113),(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5048 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),(R Z6399 u88 88),(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2314,(R Z7518 u88 88),Z2314,Z2314⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5370 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1355,Z6652,Z1355,Z1355⟩,(R u49 Z2544 49),Z3547⟩,⟨⟨(R u65 Z434 65),Z5963,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z6957 u88 88),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R u63 Z2820 63),Z3811⟩,⟨⟨Z719,(R Z6160 u116 116),Z719,Z719⟩,⟨Z1980,(R Z7204 u88 88),Z1980,Z1980⟩,(R u63 Z3037 63),(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1154,Z6532,Z1154,Z1154⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7551 u88 88),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3318⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5417 u22 22) u86 86) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z6712,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,(R u49 Z2598 49),Z3644⟩,⟨⟨Z512,(R Z6020 u116 116),Z512,Z512⟩,⟨Z1765,(R Z7035 u116 116),Z1765,Z1765⟩,Z2866,Z3873⟩,⟨⟨(R u79 Z753 79),Z6204,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,Z7247,Z2039,Z2039⟩,(R u127 Z3153 127),(R Z4809 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5200 u20 20) u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R Z6567 u98 98),Z1235,Z1235⟩,⟨(R Z2477 u44 44),Z7714,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3392⟩,⟨⟨(R u79 Z346 79),(R Z5752 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,(R Z6805 u88 88),Z1499,Z1499⟩,(R u49 Z2712 49),Z3694⟩,⟨⟨(R u15 Z632 15),Z6068,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1871,(R (R Z7085 u88 88) u98 98),Z1871,Z1871⟩,(R (R Z2910 u88 88) u116 116),(R Z4122 u20 20)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6252,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,(R Z7313 u88 88),Z2096,Z2096⟩,Z3197,(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z949,(R (R Z6363 u88 88) u98 98),Z949,Z949⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7451 u98 98),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3229⟩,⟨⟨(R u1 Z200 1),(R (R Z5326 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 (R u26 Z1299 26) 28),(R Z6620 u116 116),(R u28 (R u26 Z1299 26) 28),(R u28 (R u26 Z1299 26) 28)⟩,⟨(R u113 Z2531 113),Z7817,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨Z401,Z5882,Z401,Z401⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z6907 u98 98),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R (R Z2776 u22 22) u38 38),Z3763⟩,⟨⟨Z695,Z6128,Z695,Z695⟩,⟨(R u102 Z1964 102),Z7157,(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R u26 Z2978 26),(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),Z6416,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2326,(R (R Z7524 u88 88) u98 98),Z2326,Z2326⟩,(R u63 Z3266 63)⟩,⟨⟨Z249,(R (R (R Z5393 u22 22) u86 86) u112 112),Z249,Z249⟩,⟨(R Z1388 u92 92),Z6667,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2548 49),Z3595⟩,⟨⟨(R u65 Z446 65),(R Z5976 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6985,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z2840 127),Z3823⟩,⟨⟨Z723,Z6168,Z723,Z723⟩,⟨Z2001,(R Z7208 u88 88),Z2001,Z2001⟩,Z3073,(R (R (R Z4768 u20 20) u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5127,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1176 u88 88),(R Z6540 u98 98),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2384,Z7581,Z2384,Z2384⟩,Z3326⟩,⟨⟨(R u15 Z309 15),(R Z5503 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R Z6734 u88 88),Z1465,Z1465⟩,(R u113 Z2633 113),Z3663⟩,⟨⟨(R u15 Z529 15),Z6028,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1786 u36 36),Z7042,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2873,Z3881⟩,⟨⟨(R u15 Z759 15),Z6211,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z7258,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3164 127),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5205 u20 20) u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,Z6575,Z1274,Z1274⟩,⟨(R u49 Z2510 49),(R Z7727 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3399⟩,⟨⟨Z356,Z5829,Z356,Z356⟩,⟨Z1504,(R Z6841 u98 98),Z1504,Z1504⟩,(R u49 Z2719 49),Z3703⟩,⟨⟨(R u79 Z647 79),Z6080,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1894 u38 38),(R Z7091 u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u49 Z2921 49),(R (R (R Z4190 u20 20) u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z6268,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2108 u42 42),Z7321,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3203,(R Z4920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4988 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z966,(R Z6371 u88 88),Z966,Z966⟩,⟨(R Z2214 u44 44),(R Z7490 u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u1 Z212 1),(R (R Z5347 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u28 (R u26 Z1303 26) 28),Z6632,(R u28 (R u26 Z1303 26) 28),(R u28 (R u26 Z1303 26) 28)⟩,⟨(R u113 Z2535 113),(R Z7852 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R Z405 u88 88),Z5922,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6916,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u102 Z2791 102),Z3774⟩,⟨⟨Z706,Z6139,Z706,Z706⟩,⟨(R u102 (R Z1971 u98 98) 102),(R Z7174 u88 88),(R u102 (R Z1971 u98 98) 102),(R u102 (R Z1971 u98 98) 102)⟩,(R u106 Z3008 106),(R Z4507 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5057 u20 20) u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1071 u86 86),Z6448,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2347,(R Z7532 u88 88),Z2347,Z2347⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5408 u22 22) u86 86) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,(R Z6692 u116 116),Z1393,Z1393⟩,(R u113 Z2572 113),Z3620⟩,⟨⟨Z459,Z5995,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6999 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2849 127),Z3831⟩,⟨⟨(R u79 Z743 79),(R Z6180 u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2016,Z7216,Z2016,Z2016⟩,(R Z3092 u44 44),(R (R Z4784 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5147,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1181,(R Z6547 u98 98),Z1181,Z1181⟩,⟨Z2401,Z7611,Z2401,Z2401⟩,Z3352⟩,⟨⟨(R u79 Z328 79),(R Z5650 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1478,(R Z6761 u116 116),Z1478,Z1478⟩,Z2652,Z3680⟩,⟨⟨Z567,Z6036,Z567,Z567⟩,⟨(R u100 Z1797 100),Z7051,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2878,Z3886⟩,⟨⟨(R u15 Z765 15),(R Z6223 u116 116),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z2059 102),Z7276,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3183,(R Z4898 u112 112)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5243 u20 20) u112 112),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1285 u90 90),(R Z6591 u116 116),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2516 49),(R Z7734 u98 98),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3460⟩,⟨⟨Z367,(R Z5835 u124 124),Z367,Z367⟩,⟨(R u26 Z1512 26),Z6867,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u113 Z2732 113),Z3722⟩,⟨⟨(R u79 Z659 79),(R Z6092 u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1900 102),Z7100,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2940 113),(R (R Z4246 u20 20) u124 124)⟩,⟨⟨Z864,Z6288,Z864,Z864⟩,⟨(R u106 Z2119 106),(R (R Z7359 u98 98) u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3214,(R (R Z4932 u20 20) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5008 u76 76) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z6388 u88 88),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2302,(R (R Z7512 u88 88) u98 98),Z2302,Z2302⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5352 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1307 26),(R Z6644 u116 116),(R u26 Z1307 26),(R u26 Z1307 26)⟩,(R u113 Z2540 113),Z3542⟩,⟨⟨(R u1 Z415 1),Z5946,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2806,Z3799⟩,⟨⟨Z711,Z6148,Z711,Z711⟩,⟨(R u102 (R Z1975 u98 98) 102),Z7191,(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,(R u63 Z3024 63),(R (R Z4678 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5077 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1130,Z6520,Z1130,Z1130⟩,⟨Z2358,(R Z7545 u88 88),Z2358,Z2358⟩,(R u127 Z3294 127)⟩,⟨⟨(R u102 Z282 102),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u28 Z1400 28),(R Z6703 u116 116),(R u28 Z1400 28),(R u28 Z1400 28)⟩,Z2594,Z3637⟩,⟨⟨(R Z481 u42 42),Z6003,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z7019 u116 116),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z2859,Z3860⟩,⟨⟨(R u79 Z747 79),(R Z6196 u98 98),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2028,Z7226,Z2028,Z2028⟩,(R u63 Z3128 63),(R (R (R Z4795 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5190 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1202,(R (R Z6559 u98 98) u116 116),Z1202,Z1202⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7632,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3372⟩,⟨⟨(R u79 Z340 79),(R Z5700 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1494,Z6791,Z1494,Z1494⟩,(R (R Z2673 u20 20) u36 36),Z3689⟩,⟨⟨(R u15 Z619 15),Z6060,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1851 100),Z7067,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z2906 u116 116),Z4038⟩,⟨⟨(R u79 Z786 79),Z6232,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u100 Z2069 100) 102),(R Z7290 u116 116),(R u102 (R u100 Z2069 100) 102),(R u102 (R u100 Z2069 100) 102)⟩,Z3192,Z4902⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5288 u20 20) u112 112),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u28 (R u26 Z1291 26) 28),Z6599,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R u49 Z2522 49),(R Z7746 u98 98),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3467⟩,⟨⟨Z375,(R (R Z5857 u107 107) u112 112),Z375,Z375⟩,⟨Z1529,Z6883,Z1529,Z1529⟩,(R u113 Z2743 113),Z3745⟩,⟨⟨Z680,Z6100,Z680,Z680⟩,⟨Z1911,Z7127,Z1911,Z1911⟩,(R u113 Z2952 113),(R (R Z4270 u22 22) u86 86)⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z6316,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z7409 u88 88),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3221,(R (R (R Z4940 u22 22) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z6344,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z7445 u98 98),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,Z3226⟩,⟨⟨(R Z188 u76 76),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u26 Z1296 26),Z6615,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2528 113),(R (R Z7766 u98 98) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3496⟩,⟨⟨Z390,(R (R Z5869 u112 112) u124 124),Z390,Z390⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6898 u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,Z2755,Z3760⟩,⟨⟨Z690,(R Z6113 u88 88),Z690,Z690⟩,⟨(R u102 Z1958 102),Z7154,(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2965,(R (R (R Z4305 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5049 u76 76) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1022 u88 88) u92 92) u116 116),(R Z6400 u88 88),(R (R (R Z1022 u88 88) u92 92) u116 116),(R (R (R Z1022 u88 88) u92 92) u116 116)⟩,⟨Z2315,(R (R Z7519 u88 88) u116 116),Z2315,Z2315⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1356,Z6660,Z1356,Z1356⟩,(R u49 Z2545 49),Z3551⟩,⟨⟨(R u65 Z437 65),Z5964,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6958 u88 88),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R u63 Z2826 63),Z3813⟩,⟨⟨Z720,Z6163,Z720,Z720⟩,⟨Z1983,(R (R Z7205 u88 88) u98 98),Z1983,Z1983⟩,(R u127 Z3057 127),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5087 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1168,(R Z6535 u98 98),Z1168,Z1168⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7564 u88 88) u116 116),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3320⟩,⟨⟨Z300,(R Z5441 u124 124),Z300,Z300⟩,⟨(R u28 Z1413 28),Z6720,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u49 Z2606 49),Z3645⟩,⟨⟨(R u15 Z518 15),Z6023,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1782,Z7036,Z1782,Z1782⟩,Z2870,Z3874⟩,⟨⟨(R u79 Z755 79),Z6205,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2040,(R Z7250 u98 98),Z2040,Z2040⟩,(R u127 Z3154 127),(R Z4836 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5202 u20 20) u22 22) u86 86) u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1236 26),(R Z6568 u98 98),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2478,(R Z7715 u116 116),Z2478,Z2478⟩,Z3393⟩,⟨⟨Z349,(R Z5823 u107 107),Z349,Z349⟩,⟨Z1500,(R Z6815 u116 116),Z1500,Z1500⟩,(R u49 Z2713 49),Z3697⟩,⟨⟨(R u15 Z634 15),Z6071,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1885,(R Z7086 u88 88),Z1885,Z1885⟩,(R (R Z2911 u88 88) u116 116),(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6256 u98 98),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2104 u42 42),(R (R Z7317 u88 88) u116 116),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3199,(R (R Z4917 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4953 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R (R Z6364 u88 88) u98 98),Z950,Z950⟩,⟨Z2203,Z7467,Z2203,Z2203⟩,(R u63 Z3232 63)⟩,⟨⟨(R u1 Z201 1),(R (R Z5341 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 (R u26 Z1300 26) 28),Z6627,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨(R u113 Z2532 113),(R Z7830 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3506⟩,⟨⟨(R Z402 u88 88),Z5890,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6910,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z2778 u22 22) u38 38),Z3765⟩,⟨⟨Z697,(R Z6131 u98 98),Z697,Z697⟩,⟨(R u102 Z1965 102),(R Z7170 u116 116),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u26 Z2983 26),(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5053 u76 76) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),Z6436,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2342,(R (R (R Z7528 u88 88) u98 98) u116 116),Z2342,Z2342⟩,(R u63 Z3267 63)⟩,⟨⟨Z258,(R (R Z5394 u22 22) u86 86),Z258,Z258⟩,⟨(R Z1389 u92 92),Z6668,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u49 Z2549 49),Z3613⟩,⟨⟨(R u65 Z449 65),Z5980,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6989 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2841 127),Z3826⟩,⟨⟨(R u15 Z732 15),Z6172,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2002,(R (R Z7212 u88 88) u116 116),Z2002,Z2002⟩,(R u28 Z3080 28),(R Z4776 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5136 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1177 u88 88),(R Z6541 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7587,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3327⟩,⟨⟨(R u15 Z315 15),(R Z5506 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1469,(R Z6745 u116 116),Z1469,Z1469⟩,(R u113 Z2634 113),Z3665⟩,⟨⟨(R u15 Z531 15),Z6031,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1787 u36 36),(R Z7043 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2875,Z3883⟩,⟨⟨(R u15 Z760 15),Z6212,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z7272,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,(R u127 Z3165 127),Z4880⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5206 u20 20) u22 22) u86 86) u124 124),Z141,Z141⟩,⟨Z1277,Z6580,Z1277,Z1277⟩,⟨(R u49 Z2511 49),(R Z7730 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3417⟩,⟨⟨Z364,(R Z5830 u124 124),Z364,Z364⟩,⟨(R u26 Z1506 26),(R (R Z6845 u98 98) u116 116),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2724,Z3706⟩,⟨⟨(R u79 Z648 79),Z6087,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1896 u38 38),(R (R Z7092 u88 88) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u49 Z2926 49),(R Z4202 u20 20)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6272,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,Z7331,Z2109,Z2109⟩,Z3208,(R (R (R (R Z4921 u20 20) u22 22) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4989 u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R Z6376 u88 88),Z967,Z967⟩,⟨Z2295,(R Z7494 u88 88),Z2295,Z2295⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 (R u26 Z1304 26) 28),Z6639,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,(R u113 Z2536 113),Z3536⟩,⟨⟨Z406,Z5930,Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6925,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u102 Z2793 102),Z3793⟩,⟨⟨Z708,Z6140,Z708,Z708⟩,⟨(R u102 (R Z1972 u98 98) 102),Z7177,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,(R (R Z3013 u90 90) u124 124),(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5060 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R Z6496 u98 98),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2348,(R (R Z7536 u88 88) u116 116),Z2348,Z2348⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z6695,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,(R u113 Z2574 113),Z3632⟩,⟨⟨(R u26 Z462 26),Z5996,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7002,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2850 127),Z3847⟩,⟨⟨(R u79 Z744 79),Z6184,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z7220,Z2024,Z2024⟩,(R u63 Z3125 63),(R (R Z4786 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5170 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1190,(R Z6548 u98 98),Z1190,Z1190⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7617,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3355⟩,⟨⟨(R u79 Z331 79),(R Z5661 u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1479,Z6762,Z1479,Z1479⟩,(R (R Z2670 u20 20) u36 36),Z3684⟩,⟨⟨Z576,Z6040,Z576,Z576⟩,⟨(R u100 Z1798 100),Z7052,(R u100 Z1798 100),(R u100 Z1798 100)⟩,Z2880,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z6224 u116 116),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z2060 102),Z7277,(R u102 Z2060 102),(R u102 Z2060 102)⟩,Z3185,(R (R Z4899 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5245 u20 20) u124 124),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1286 u90 90),(R Z6592 u116 116),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2517 49),(R (R Z7738 u98 98) u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3463⟩,⟨⟨Z369,Z5836,Z369,Z369⟩,⟨(R u26 Z1513 26),Z6868,(R u26 Z1513 26),(R u26 Z1513 26)⟩,(R u113 Z2733 113),Z3724⟩,⟨⟨(R u79 Z660 79),Z6095,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1901 102),(R Z7104 u116 116),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2943 113),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z6292,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2135 u107 107),(R Z7360 u98 98),(R Z2135 u107 107),(R Z2135 u107 107)⟩,Z3216,(R (R (R Z4933 u20 20) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5010 u76 76) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R Z6391 u88 88) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116),(R (R (R Z1018 u88 88) u92 92) u116 116)⟩,⟨Z2303,(R Z7513 u88 88),Z2303,Z2303⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z227 65),(R (R Z5360 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1308 26),Z6645,(R u26 Z1308 26),(R u26 Z1308 26)⟩,Z2541,Z3543⟩,⟨⟨(R u1 Z421 1),Z5956,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1606,(R (R Z6949 u88 88) u98 98),Z1606,Z1606⟩,(R u63 Z2811 63),Z3800⟩,⟨⟨Z712,Z6155,Z712,Z712⟩,⟨(R u102 (R Z1976 u98 98) 102),Z7195,(R u102 (R Z1976 u98 98) 102),(R u102 (R Z1976 u98 98) 102)⟩,(R u63 Z3025 63),(R (R Z4680 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5083 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1141,(R Z6524 u116 116),Z1141,Z1141⟩,⟨Z2364,(R Z7548 u88 88),Z2364,Z2364⟩,(R u127 Z3299 127)⟩,⟨⟨(R u102 Z286 102),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u28 Z1404 28),(R Z6704 u116 116),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u49 Z2595 49),Z3639⟩,⟨⟨(R u106 Z492 106),Z6008,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7020,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2860,Z3861⟩,⟨⟨(R u79 Z748 79),Z6199,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z7241,Z2029,Z2029⟩,(R u63 Z3136 63),(R (R Z4796 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5193 u20 20) u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z6560 u98 98) u116 116),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7694 u98 98) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3373⟩,⟨⟨(R u79 Z341 79),(R Z5705 u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1495,(R Z6795 u88 88),Z1495,Z1495⟩,Z2700,Z3690⟩,⟨⟨(R u15 Z621 15),(R Z6063 u98 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7071,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z2907 u88 88) u116 116),(R (R Z4054 u20 20) u76 76)⟩,⟨⟨(R u79 Z787 79),Z6236,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z2072 102),(R Z7291 u116 116),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3194,(R (R Z4904 u20 20) u76 76)⟩⟩,⟨⟨⟨Z179,(R Z5289 u20 20),Z179,Z179⟩,⟨(R u28 (R u26 Z1292 26) 28),Z6600,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨(R u49 Z2524 49),(R Z7750 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩,⟨⟨Z377,(R (R (R Z5858 u107 107) u112 112) u124 124),Z377,Z377⟩,⟨Z1530,Z6884,Z1530,Z1530⟩,(R u113 Z2744 113),Z3746⟩,⟨⟨Z684,Z6104,Z684,Z684⟩,⟨Z1923,(R Z7130 u98 98),Z1923,Z1923⟩,(R u113 Z2953 113),(R (R Z4282 u22 22) u86 86)⟩,⟨⟨(R Z913 u86 86),Z6323,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u106 Z2168 106),(R Z7410 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3222,(R (R (R Z4941 u22 22) u76 76) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19356 ok19356)
